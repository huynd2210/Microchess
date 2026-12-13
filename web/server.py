"""Zero-dependency HTTP server for the 4x5 Microchess Exact-Outcome Web UI.

Backed by the persistent C++20 `oracle` / `oracle.exe` engine (zero runtime search:
reads 100%-proven W/D/L, M<n>, and strictly-monotonic D<n>/D∞ directly from
TB6 + DTD6 + MCEXC2 + exact_ai_wins.bin).

Local usage:
    python web/server.py --port 8080

Render / Docker usage:
    PORT=10000 TB_DIR=/data/tb ORACLE_LOW_RAM=1 python3 web/server.py
"""
from __future__ import annotations

import argparse
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import os
from pathlib import Path
import subprocess
import sys
import threading
from urllib.parse import urlparse

WEB_DIR = Path(__file__).resolve().parent
ROOT_DIR = WEB_DIR.parent
STATIC_DIR = WEB_DIR / "static"
EXACT_DIR = Path(os.environ.get("EXACT_DIR", str(ROOT_DIR / "exact_proofs")))
TB_DIR = Path(os.environ.get("TB_DIR", str(ROOT_DIR / "tb")))
TB_PATH = TB_DIR / "microchess_tb6.bin"
DTD_PATH = TB_DIR / "microchess_dtd6.bin"
LOW_RAM = os.environ.get("ORACLE_LOW_RAM", "0").lower() in ("1", "true", "yes")


def _find_oracle_binary() -> Path:
    candidates = [WEB_DIR / "oracle.exe", WEB_DIR / "oracle"] if os.name == "nt" else [WEB_DIR / "oracle", WEB_DIR / "oracle.exe"]
    for c in candidates:
        if c.is_file():
            return c
    raise FileNotFoundError(f"Missing C++ oracle binary in {WEB_DIR} (compile web/oracle.cpp first)")


MIME_TYPES = {
    ".html": "text/html; charset=utf-8",
    ".css": "text/css; charset=utf-8",
    ".js": "application/javascript; charset=utf-8",
    ".json": "application/json; charset=utf-8",
    ".svg": "image/svg+xml",
}


class OracleClient:
    """Thread-safe persistent connection to oracle over stdin/stdout JSON-lines."""

    def __init__(self, low_ram: bool = False) -> None:
        self._lock = threading.Lock()
        self._low_ram = low_ram
        self._proc: subprocess.Popen[str] | None = None
        self._start()

    def _start(self) -> None:
        exe = _find_oracle_binary()
        if not TB_PATH.is_file() or not DTD_PATH.is_file():
            raise FileNotFoundError(
                f"Missing tablebases in {TB_DIR} (expected {TB_PATH.name} and {DTD_PATH.name}). "
                f"See README.md / tb/README.md for generation or TB_BASE_URL download."
            )
        cmd = [str(exe)]
        if self._low_ram:
            cmd.append("--low-ram")
        cmd.extend([str(EXACT_DIR), str(TB_PATH), str(DTD_PATH)])
        self._proc = subprocess.Popen(
            cmd,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=sys.stderr,
            text=True,
            encoding="utf-8",
            bufsize=1,
        )

    def query(self, cmd: str, ai_side: str, include_eval: bool, budget_ms: int, moves: list[str]) -> dict:
        mv_part = " | ".join(moves)
        line = f"{cmd} {ai_side} {1 if include_eval else 0} {int(budget_ms)}"
        if mv_part:
            line += " " + mv_part
        with self._lock:
            if self._proc is None or self._proc.poll() is not None:
                self._start()
            assert self._proc is not None and self._proc.stdin is not None and self._proc.stdout is not None
            self._proc.stdin.write(line + "\n")
            self._proc.stdin.flush()
            resp = self._proc.stdout.readline()
            if not resp:
                rc = self._proc.poll()
                raise RuntimeError(f"Oracle process exited unexpectedly (code={rc})")
            return json.loads(resp)

    def close(self) -> None:
        with self._lock:
            if self._proc is not None and self._proc.poll() is None:
                try:
                    assert self._proc.stdin is not None
                    self._proc.stdin.write("QUIT\n")
                    self._proc.stdin.flush()
                    self._proc.wait(timeout=2)
                except Exception:
                    self._proc.kill()
                self._proc = None


ORACLE: OracleClient | None = None


class Handler(BaseHTTPRequestHandler):
    def address_string(self) -> str:
        return self.client_address[0]

    def log_message(self, fmt: str, *args: object) -> None:
        sys.stderr.write(f"[microchess-web] {self.client_address[0]} - {fmt % args}\n")

    def _send_json(self, code: int, payload: object) -> None:
        raw = json.dumps(payload).encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(raw)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(raw)

    def _read_json(self) -> dict:
        length = int(self.headers.get("Content-Length", "0"))
        body = self.rfile.read(length) if length > 0 else b"{}"
        return json.loads(body.decode("utf-8"))

    def do_GET(self) -> None:
        parsed = urlparse(self.path)
        if parsed.path == "/healthz":
            self._send_json(200, {"status": "ok", "low_ram": LOW_RAM})
            return
        rel = parsed.path.lstrip("/") or "index.html"
        target = (STATIC_DIR / rel).resolve()
        if not str(target).startswith(str(STATIC_DIR.resolve())) or not target.is_file():
            self.send_error(404, "Not found")
            return
        data = target.read_bytes()
        mime = MIME_TYPES.get(target.suffix.lower(), "application/octet-stream")
        self.send_response(200)
        self.send_header("Content-Type", mime)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(data)

    def do_POST(self) -> None:
        global ORACLE
        assert ORACLE is not None
        parsed = urlparse(self.path)
        try:
            body = self._read_json()
            ai_side = body.get("ai_side", "black")
            if ai_side not in ("white", "black"):
                self._send_json(400, {"error": "ai_side must be 'white' or 'black'"})
                return
            moves = body.get("moves", [])
            if not isinstance(moves, list) or not all(isinstance(m, str) for m in moves):
                self._send_json(400, {"error": "moves must be a list of strings"})
                return
            include_eval = bool(body.get("include_eval", False))
            budget_ms = max(50, min(10000, int(body.get("budget_ms", 80))))

            if parsed.path == "/api/analyze":
                result = ORACLE.query("ANALYZE", ai_side, include_eval, budget_ms, moves)
                code = 400 if "error" in result else 200
                self._send_json(code, result)
                return

            if parsed.path == "/api/ai-move":
                result = ORACLE.query("AIMOVE", ai_side, include_eval, budget_ms, moves)
                code = 400 if "error" in result else 200
                self._send_json(code, result)
                return

            self._send_json(404, {"error": "Unknown API endpoint"})
        except Exception as exc:
            self._send_json(500, {"error": f"Server error: {exc}"})


def main() -> None:
    global ORACLE, LOW_RAM
    env_port = os.environ.get("PORT")
    default_host = "0.0.0.0" if env_port else "127.0.0.1"
    default_port = int(env_port) if env_port else 8080

    parser = argparse.ArgumentParser(description="4x5 Microchess Exact-Outcome Web UI")
    parser.add_argument("--host", default=default_host, help=f"Bind host (default: {default_host})")
    parser.add_argument("--port", type=int, default=default_port, help=f"Bind port (default: {default_port})")
    parser.add_argument("--low-ram", action="store_true", default=LOW_RAM, help="Use direct pread I/O (~25 MB RAM)")
    args = parser.parse_args()
    LOW_RAM = args.low_ram

    ORACLE = OracleClient(low_ram=LOW_RAM)
    server = ThreadingHTTPServer((args.host, args.port), Handler)
    print(f"Microchess Exact-Outcome Web UI listening on http://{args.host}:{args.port} (low_ram={LOW_RAM})", flush=True)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nShutting down.", flush=True)
    finally:
        server.server_close()
        ORACLE.close()


if __name__ == "__main__":
    main()
