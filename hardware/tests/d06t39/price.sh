#!/usr/bin/env bash
# D06T39 price: assemble d06's unedited Triton 3.9.0 PTX and each recorded edit alone.
# SOURCE defaults to go.sh's production-3.9.0.ptx; PTXAS_LIST uses "version:/path/to/ptxas" entries.
set -euo pipefail

cd "$(dirname "$0")"
H=$PWD
REPO=$(cd "$H/../../.." && pwd)
SOURCE=${SOURCE:-$H/out/production-3.9.0.ptx}
RECORDED=${RECORDED:-$REPO/kernels/in-scope/d06-triton-ln-bwd-lock.ptx}
INDEX=${INDEX:-$REPO/kernels/in-scope/index.json}
OUT=${OUT:-$H/out-price}
ARCH=${ARCH:-sm_90a}
PTXAS_LIST=${PTXAS_LIST:-$(for p in /usr/local/cuda-*/bin/ptxas; do
  [ -x "$p" ] || continue
  v=${p#/usr/local/cuda-}
  printf '%s:%s ' "${v%%/*}" "$p"
done)}

die() {
  echo "D06T39 price: $*" >&2
  exit 1
}

[ -f "$SOURCE" ] || die "set SOURCE to the unedited Triton 3.9.0 PTX: $SOURCE"
[ -f "$RECORDED" ] || die "recorded PTX not found: $RECORDED"
[ -f "$INDEX" ] || die "kernel index not found: $INDEX"
[ -n "$PTXAS_LIST" ] || die "set PTXAS_LIST to version:/path/to/ptxas entries"
required_versions=(12.9 13.0 13.1 13.2 13.3 13.4)
missing_versions=()
for required in "${required_versions[@]}"; do
  found=0
  for item in $PTXAS_LIST; do
    [ "${item%%:*}" = "$required" ] && found=1
  done
  [ "$found" -eq 1 ] || missing_versions+=("$required")
done
[ "${#missing_versions[@]}" -eq 0 ] || die "missing required ptxas versions: ${missing_versions[*]}"
mkdir -p "$OUT/variants"

python3 -I -B - "$SOURCE" "$RECORDED" "$INDEX" "$OUT/variants" "$REPO" <<'PY'
import json
import re
import sys
from pathlib import Path

source, recorded, index, out, repo = map(Path, sys.argv[1:])
data = json.loads(index.read_text())
kernel = next(row for row in data['kernels'] if row['id'] == 'd06-triton-ln-bwd-lock')
edits = kernel['edits']
e1 = next(row for row in edits if row['edit'] == 'fix' and row.get('name') == 'E1-lane0st-1, E1-lane0st-2')
bra_sites = next(row['sites'] for row in edits if row['edit'] == 'bra-uni')
rn_sites = next(row['sites'] for row in edits if row.get('reason', '').startswith('E-mark-rn:'))

sys.path.insert(0, str(repo / 'tools'))
import kernels

raw = source.read_text()
if '.target sm_90a' not in raw or '.entry _layer_norm_bwd_dx_fused' not in raw:
    raise SystemExit('SOURCE is not d06 Triton 3.9.0 sm_90a PTX')
if 'elect.sync _|ki_p' in raw or re.search(r'\b(?:add|sub|mul)\.rn\.', raw):
    raise SystemExit('SOURCE already contains a recorded edit; use the unedited production-3.9.0.ptx')


def patches(text, rows):
    for patch in rows:
        count = text.count(patch['old'])
        if count != 1:
            raise SystemExit(f"patch text found {count} times: {patch['old'][:100]!r}")
        text = text.replace(patch['old'], patch['new'])
    return text


def bra(text):
    text, count = re.subn(r'\bbra\.uni\b', 'bra', text)
    if count != bra_sites:
        raise SystemExit(f'bra-uni expected {bra_sites} sites, found {count}')
    return text


def rounded(text):
    text, count = kernels.mark_rn(text)
    if count != rn_sites:
        raise SystemExit(f'E-mark-rn expected {rn_sites} sites, found {count}')
    return text


variants = {'none': raw}
variants['bra-uni'] = bra(raw)
variants['E1-lane0st'] = patches(raw, e1['patches'])
variants['E-mark-rn'] = rounded(raw)
variants['all'] = rounded(patches(bra(raw), e1['patches']))
for name, text in variants.items():
    (out / f'{name}.ptx').write_text(text)
print('variants:', ', '.join(f'{name}={path.stat().st_size}' for name, path in sorted((name, out / f'{name}.ptx') for name in variants)))
PY

status=0
for item in $PTXAS_LIST; do
  version=${item%%:*}
  ptxas=${item#*:}
  case "$version" in
    12.9|13.0|13.1|13.2|13.3|13.4) ;;
    *) echo "skip ptxas $version (outside 12.9–13.4)"; continue ;;
  esac
  [ -x "$ptxas" ] || die "ptxas is not executable: $ptxas"
  cuobjdump=${CUOBJDUMP:-$(dirname "$ptxas")/cuobjdump}
  [ -x "$cuobjdump" ] || die "cuobjdump is not executable: $cuobjdump"
  dir="$OUT/$version-$ARCH"
  mkdir -p "$dir"
  for variant in none bra-uni E1-lane0st E-mark-rn all; do
    if "$ptxas" -O3 -arch="$ARCH" "$OUT/variants/$variant.ptx" -o "$dir/$variant.cubin" > "$dir/$variant.ptxas.log" 2>&1; then
      "$cuobjdump" -sass "$dir/$variant.cubin" > "$dir/$variant.sass"
    else
      echo "ptxas $version refused $variant; see $dir/$variant.ptxas.log" >&2
      status=1
      break
    fi
  done
  [ "$status" -eq 0 ] || continue
  python3 -I -B - "$dir" <<'PY'
import difflib
import re
import sys
from pathlib import Path

directory = Path(sys.argv[1])


def sass(path):
    lines = path.read_text(errors='replace').splitlines()
    rows = []
    for index, line in enumerate(lines[:-1]):
        match = re.match(r'^\s*/\*[0-9a-fA-F]+\*/\s+(.*?)\s+/\*\s*(0x[0-9a-fA-F]+)\s*\*/\s*$', line)
        if not match:
            continue
        control = re.match(r'^\s*/\*\s*(0x[0-9a-fA-F]+)\s*\*/\s*$', lines[index + 1])
        if control:
            rows.append((match.group(1), match.group(2), control.group(1)))
    return rows


none = sass(directory / 'none.sass')
if not none:
    raise SystemExit('cuobjdump produced no parseable baseline SASS rows')
for variant in ('bra-uni', 'E1-lane0st', 'E-mark-rn', 'all'):
    current = sass(directory / f'{variant}.sass')
    if not current:
        raise SystemExit(f'cuobjdump produced no parseable SASS rows for {variant}')
    left = [f'{instruction} /* {code} */' for instruction, code, _ in none if not re.search(r'\bNOP(?:\.[A-Z0-9]+)?\b', instruction)]
    right = [f'{instruction} /* {code} */' for instruction, code, _ in current if not re.search(r'\bNOP(?:\.[A-Z0-9]+)?\b', instruction)]
    controls_left = [control for _, _, control in none]
    controls_right = [control for _, _, control in current]
    (directory / f'none-vs-{variant}.non-nop.diff').write_text(''.join(difflib.unified_diff(left, right, fromfile='none', tofile=variant)))
    (directory / f'none-vs-{variant}.control.diff').write_text(''.join(difflib.unified_diff(controls_left, controls_right, fromfile='none-control', tofile=f'{variant}-control')))
    print(directory.name, variant, 'non-NOP', len(left), '->', len(right), 'control', len(controls_left), '->', len(controls_right))
PY
done

exit "$status"
