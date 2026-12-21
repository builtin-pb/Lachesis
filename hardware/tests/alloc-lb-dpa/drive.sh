#!/usr/bin/env bash
# alloc_lb_dpa (T1710) driver, on one board-held GPU. Per build and backlog Q: REAL (mode 0) twice and
# CAL (mode 1: no allocation, the odd's store delayed SPIN cycles), with flood F clusters (default none)
# and page mode PAGES (default off); REPS REAL rows per backlog (default 2).
set -u
OUT="${OUT:?set OUT}"; mkdir -p "$OUT"
N="${N:-100000}"
for TAG in ${TAGS:-13.3 12.9}; do
  BIN="${BINDIR:-.}/lb-$TAG.bin"; LOG="$OUT/run-$TAG.txt"
  echo "=== ptxas $TAG: $(/usr/local/cuda-$TAG/bin/ptxas --version | tail -1); $(sha256sum "$BIN" | cut -c1-16) ===" | tee "$LOG"
  nvidia-smi --query-gpu=index,name,memory.used,utilization.gpu,driver_version --format=csv,noheader | tee -a "$LOG"
  for FL in ${FLOODS:-0}; do for Q in ${QS:-0 16 32 64}; do
    for REP in $(seq 1 "${REPS:-2}"); do
      echo "--- REAL flood $FL backlog $Q pages ${PAGES:-0} rep $REP ---" | tee -a "$LOG"
      timeout 300 "$BIN" 0 0 "$N" "$FL" "$Q" "${PAGES:-0}" 2>&1 | tee -a "$LOG"; echo "rc=${PIPESTATUS[0]}" | tee -a "$LOG"
    done
    for S in ${SPINS:-0 256 512 768 1024 1536 2048 3072}; do
      echo "--- CAL spin $S flood $FL backlog $Q pages ${PAGES:-0} ---" | tee -a "$LOG"
      timeout 300 "$BIN" 1 "$S" "$N" "$FL" "$Q" "${PAGES:-0}" 2>&1 | tee -a "$LOG"; echo "rc=${PIPESTATUS[0]}" | tee -a "$LOG"
    done
  done; done
  nvidia-smi --query-gpu=index,memory.used,utilization.gpu --format=csv,noheader | tee -a "$LOG"
  echo "=== done $TAG ===" | tee -a "$LOG"
done
