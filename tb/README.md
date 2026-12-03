# Tablebase Directory (`tb/`)

This folder holds the two deterministically-generated, 100% exhaustively Bellman-verified ≤6-piece tablebases:

- `microchess_tb6.bin` (**898.95 MiB**): exact WDL + exact DTM (`M<n>`) for all **578,863,952** legal canonical `2..6`-piece positions (`castle == 0`).
- `microchess_dtd6.bin` (**521.43 MiB**): rank-indexed exact minimax Distance-to-Terminal-Draw `(dtd_ai, dtd_hu)` (`D<n>` / `D∞`) for all **185,008,986** `TB_DRAW` states.

Because both files exceed GitHub's 100 MB per-file limit, `tb/*.bin` is gitignored.

## Regenerate Locally (~10 min on 8 cores)

```powershell
# From the repository root:
.\solver\tb_gen.exe  --max-men 6 --threads 8 --out tb\microchess_tb6.bin
.\solver\dtd_gen.exe --tb tb\microchess_tb6.bin --out tb\microchess_dtd6.bin --max-men 6 --threads 8
```

## Hosting for Render (`TB_BASE_URL`)

Upload `microchess_tb6.bin` and `microchess_dtd6.bin` (or gzip-compressed `.gz` versions) to Cloudflare R2, S3, Hugging Face Hub, or GitHub Releases, then set `TB_BASE_URL` in Render. `web/start_render.sh` downloads them once onto `/data/tb` (2 GB Render disk).
