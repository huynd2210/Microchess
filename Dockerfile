# Multi-stage Docker build for Render (C++20 exact oracle + zero-dependency Python 3.12 server)
FROM gcc:13-bookworm AS builder
WORKDIR /build
COPY solver/game.hpp solver/tb_lookup.hpp ./solver/
COPY web/oracle.cpp ./web/
RUN g++ -O3 -std=c++20 -static-libstdc++ -static-libgcc -Wall -Wextra -o /build/oracle /build/web/oracle.cpp

FROM python:3.12-slim-bookworm
RUN apt-get update && apt-get install -y --no-install-recommends curl gzip && rm -rf /var/lib/apt/lists/*
WORKDIR /app

COPY --from=builder /build/oracle /app/web/oracle
COPY web/server.py web/start_render.sh /app/web/
COPY web/static /app/web/static
COPY exact_proofs /app/exact_proofs
COPY tb /app/tb
RUN chmod +x /app/web/oracle /app/web/start_render.sh && chmod 777 /app/tb

ENV PORT=8080
ENV TB_DIR=/app/tb
ENV ORACLE_LOW_RAM=1

EXPOSE 8080
CMD ["/app/web/start_render.sh"]
