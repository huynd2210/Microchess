# 6-Piece Tablebases (`tb/`)

Prebuilt tablebases for every legal 2-to-6 piece position in 4×5 Microchess. Because GitHub does not allow regular commits over 100 MB, the files are hosted on **GitHub Releases** and mirrored on **Hugging Face**.

| File | Compressed | Uncompressed | What it stores |
| --- | --- | --- | --- |
| `microchess_tb6.bin.gz` | 235.6 MB | 899 MB | Exact Win / Draw / Loss and shortest mate (`M<n>`) |
| `microchess_dtd6.bin.gz` | 204.6 MB | 521 MB | Exact draw distances (`D<n>` / `D∞`) for drawn positions |

## Download

- **GitHub Releases (Primary):** [tb6-v1](https://github.com/huynd2210/Microchess/releases/tag/tb6-v1)
- **Hugging Face (Mirror):** [NyanDoggo/Microchess-Tablebase](https://huggingface.co/datasets/NyanDoggo/Microchess-Tablebase)

```bash
curl -fL -o tb/microchess_tb6.bin.gz  https://github.com/huynd2210/Microchess/releases/download/tb6-v1/microchess_tb6.bin.gz  && gunzip -f tb/microchess_tb6.bin.gz
curl -fL -o tb/microchess_dtd6.bin.gz https://github.com/huynd2210/Microchess/releases/download/tb6-v1/microchess_dtd6.bin.gz && gunzip -f tb/microchess_dtd6.bin.gz
```

## Rebuild Locally (~10 min on 8 cores)

```powershell
.\solver\tb_gen.exe  --max-men 6 --threads 8 --out tb\microchess_tb6.bin
.\solver\dtd_gen.exe --tb tb\microchess_tb6.bin --out tb\microchess_dtd6.bin --max-men 6 --threads 8
```
