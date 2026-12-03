#!/usr/bin/env bash
set -euo pipefail

TB_DIR="${TB_DIR:-/app/tb}"
mkdir -p "$TB_DIR"

fetch_file() {
  local fname="$1"
  local dst="$TB_DIR/$fname"
  if [[ -f "$dst" ]]; then
    echo "[start] Found $dst ($(du -h "$dst" | cut -f1))"
    return 0
  fi
  if [[ -z "${TB_BASE_URL:-}" ]]; then
    echo "[start] ERROR: Missing $dst and TB_BASE_URL is not set." >&2
    echo "[start] Upload microchess_tb6.bin and microchess_dtd6.bin (or .gz) to R2/S3/HF/GitHub Releases and set TB_BASE_URL." >&2
    exit 1
  fi
  local base="${TB_BASE_URL%/}"
  echo "[start] Downloading $fname from $base..."
  if curl -fL --retry 3 -o "$dst.gz" "$base/$fname.gz" 2>/dev/null; then
    echo "[start] Decompressing $fname.gz..."
    gunzip -f "$dst.gz"
  else
    rm -f "$dst.gz"
    curl -fL --retry 3 -o "$dst" "$base/$fname"
  fi
  echo "[start] Ready: $dst ($(du -h "$dst" | cut -f1))"
}

fetch_file "microchess_tb6.bin"
fetch_file "microchess_dtd6.bin"

exec python3 /app/web/server.py --host 0.0.0.0 --port "${PORT:-8080}"
