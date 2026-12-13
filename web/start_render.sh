#!/usr/bin/env bash
set -euo pipefail

TB_DIR="${TB_DIR:-/app/tb}"
TB_BASE_URL="${TB_BASE_URL:-https://huggingface.co/datasets/NyanDoggo/Microchess-Tablebase/resolve/main}"
mkdir -p "$TB_DIR"

is_real_tb() {
  local f="$1"
  [[ -f "$f" ]] || return 1
  local sz
  sz=$(wc -c < "$f")
  # Real TB files are > 100 MB; a Git LFS pointer file is ~130 bytes
  [[ "$sz" -gt 1048576 ]]
}

fetch_file() {
  local fname="$1"
  local dst="$TB_DIR/$fname"
  if is_real_tb "$dst"; then
    echo "[start] Found $dst ($(du -h "$dst" | cut -f1))"
    return 0
  fi
  if [[ -z "${TB_BASE_URL:-}" ]]; then
    echo "[start] ERROR: $dst is missing or still an un-pulled Git LFS pointer, and TB_BASE_URL is not set." >&2
    echo "[start] Ensure Git LFS is pulled during build, or set TB_BASE_URL to host $fname(.gz)." >&2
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
