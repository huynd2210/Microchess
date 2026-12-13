#!/usr/bin/env bash
set -euo pipefail

TB_DIR="${TB_DIR:-/app/tb}"
TB_BASE_URL="${TB_BASE_URL:-https://github.com/huynd2210/Microchess/releases/download/tb6-v1}"
TB_FALLBACK_URL="${TB_FALLBACK_URL:-https://huggingface.co/datasets/NyanDoggo/Microchess-Tablebase/resolve/main}"
mkdir -p "$TB_DIR"

is_real_tb() {
  local f="$1"
  [[ -f "$f" ]] || return 1
  local sz
  sz=$(wc -c < "$f")
  # Real TB files are > 100 MB; a Git LFS pointer file is ~130 bytes
  [[ "$sz" -gt 1048576 ]]
}

try_download_from() {
  local base="${1%/}"
  local fname="$2"
  local dst="$3"
  [[ -n "$base" ]] || return 1

  echo "[start] Downloading $fname from $base..."
  if curl -fL --retry 2 --connect-timeout 15 -o "$dst.gz" "$base/$fname.gz"; then
    echo "[start] Decompressing $fname.gz..."
    if gunzip -f "$dst.gz" && is_real_tb "$dst"; then
      return 0
    fi
  fi
  rm -f "$dst.gz" "$dst"

  if curl -fL --retry 2 --connect-timeout 15 -o "$dst" "$base/$fname" && is_real_tb "$dst"; then
    return 0
  fi
  rm -f "$dst"
  return 1
}

fetch_file() {
  local fname="$1"
  local dst="$TB_DIR/$fname"
  if is_real_tb "$dst"; then
    echo "[start] Found $dst ($(du -h "$dst" | cut -f1))"
    return 0
  fi

  if try_download_from "${TB_BASE_URL:-}" "$fname" "$dst"; then
    echo "[start] Ready (primary): $dst ($(du -h "$dst" | cut -f1))"
    return 0
  fi

  echo "[start] Primary source failed for $fname; trying fallback..." >&2
  if try_download_from "${TB_FALLBACK_URL:-}" "$fname" "$dst"; then
    echo "[start] Ready (fallback): $dst ($(du -h "$dst" | cut -f1))"
    return 0
  fi

  echo "[start] ERROR: Failed to download $fname from both TB_BASE_URL and TB_FALLBACK_URL." >&2
  exit 1
}

fetch_file "microchess_tb6.bin"
fetch_file "microchess_dtd6.bin"

exec python3 /app/web/server.py --host 0.0.0.0 --port "${PORT:-8080}"
