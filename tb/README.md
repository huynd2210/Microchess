# Tablebase Directory (`tb/`)

This folder holds the two deterministically-generated, 100% exhaustively Bellman-verified ≤6-piece tablebases:

- `microchess_tb6.bin` (**898.95 MiB**): exact WDL + exact DTM (`M<n>`) for all **578,863,952** legal canonical `2..6`-piece positions (`castle == 0`).
- `microchess_dtd6.bin` (**521.43 MiB**): rank-indexed exact minimax Distance-to-Terminal-Draw `(dtd_ai, dtd_hu)` (`D<n>` / `D∞`) for all **185,008,986** `TB_DRAW` states.

Both files are hosted (gzip-compressed, `445 MiB` total) on Hugging Face:
- **Dataset**: [https://huggingface.co/datasets/NyanDoggo/Microchess-Tablebase](https://huggingface.co/datasets/NyanDoggo/Microchess-Tablebase)
- `microchess_tb6.bin.gz` (`233.57 MiB` → `898.95 MiB` uncompressed)
- `microchess_dtd6.bin.gz` (`211.53 MiB` → `521.43 MiB` uncompressed)

## Download Prebuilt Tablebases

```bash
curl -fL -o tb/microchess_tb6.bin.gz  https://huggingface.co/datasets/NyanDoggo/Microchess-Tablebase/resolve/main/microchess_tb6.bin.gz  && gunzip -f tb/microchess_tb6.bin.gz
curl -fL -o tb/microchess_dtd6.bin.gz https://huggingface.co/datasets/NyanDoggo/Microchess-Tablebase/resolve/main/microchess_dtd6.bin.gz && gunzip -f tb/microchess_dtd6.bin.gz
```

## Regenerate Locally (~10 min on 8 cores)

```powershell
# From the repository root:
.\solver\tb_gen.exe  --max-men 6 --threads 8 --out tb\microchess_tb6.bin
.\solver\dtd_gen.exe --tb tb\microchess_tb6.bin --out tb\microchess_dtd6.bin --max-men 6 --threads 8
```

## Hosting for Render (`TB_BASE_URL`)

Upload `microchess_tb6.bin` and `microchess_dtd6.bin` (or gzip-compressed `.gz` versions) to Cloudflare R2, S3, Hugging Face Hub, or GitHub Releases, then set `TB_BASE_URL` in Render. `web/start_render.sh` downloads them once onto `/data/tb` (2 GB Render disk).
