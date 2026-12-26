#!/bin/bash
# D06T39: re-capture d06 with Triton 3.9.0, offline and without a GPU.
set -euo pipefail

cd "$(dirname "$0")"
H=$PWD
REPO=$(cd "$H/../../.." && pwd)
TWINS=$REPO/hardware/tests/minitwins
SOURCE=${SOURCE:-$TWINS/py/src/triton-c01b6774-05-layer-norm.py}
RECORDED=${RECORDED:-$REPO/kernels/in-scope/d06-triton-ln-bwd-lock.ptx}
CORPUS_VENV=${CORPUS_VENV:?set CORPUS_VENV to the corpus Python venv (Triton 3.8.0)}
CONTROL_PY=${CONTROL_PY:-$CORPUS_VENV/bin/python}
VENV39=${VENV39:-${CORPUS_VENV}.triton-3.9.0}
PY39=${ours_PY:-$VENV39/bin/python}
BOOTSTRAP_PY=${BOOTSTRAP_PY:-python3}
OUT=${OUT:-$H/out}
B=$OUT/build

mkdir -p "$B"
exec > >(tee -a "$OUT/go.log") 2>&1

die() {
  echo "D06T39: $*" >&2
  exit 1
}

[ -x "$CONTROL_PY" ] || die "Triton 3.8 Python not found: $CONTROL_PY"
[ -f "$SOURCE" ] || die "tutorial source not found: $SOURCE"
[ -f "$RECORDED" ] || die "recorded PTX not found: $RECORDED"
[ -f "$TWINS/py/triton_twins.py" ] || die "twin builder not found"

triton_version() {
  "$1" -I -B -c 'import triton; print(triton.__version__)'
}

control_version=$(triton_version "$CONTROL_PY") || die "cannot import Triton from $CONTROL_PY"
[ "$control_version" = 3.8.0 ] || die "control Python has Triton $control_version, expected 3.8.0"

if [ ! -x "$PY39" ]; then
  [ -n "${ours_PY:-}" ] && die "ours_PY is not executable: $PY39"
  echo "== create Triton 3.9.0 venv at $VENV39"
  "$BOOTSTRAP_PY" -m venv "$VENV39"
fi

echo "== install/check Triton 3.9.0 in $VENV39"
if ! version39=$(triton_version "$PY39" 2>/dev/null) || [ "$version39" != 3.9.0 ]; then
  "$PY39" -m pip install --disable-pip-version-check --no-input --upgrade "triton==3.9.0"
fi
version39=$(triton_version "$PY39") || die "cannot import Triton from $PY39"
[ "$version39" = 3.9.0 ] || die "3.9 Python has Triton $version39, expected 3.9.0"

cat > "$B/compile_d06.py" <<'PY'
#!/usr/bin/env python3
import ast
import hashlib
import json
import sys
from pathlib import Path

import triton
import triton.language as tl
from triton.backends.compiler import GPUTarget
from triton.compiler import ASTSource


SOURCE = Path(sys.argv[1]).resolve()
OUTPUT = Path(sys.argv[2])
METADATA = Path(sys.argv[3])
VERSION = sys.argv[4]
FUNCTION = '_layer_norm_bwd_dx_fused'
SIGNATURE = {
    'DX': '*fp16',
    'DY': '*fp16',
    'DW': '*fp16',
    'DB': '*fp16',
    'X': '*fp16',
    'W': '*fp16',
    'Mean': '*fp32',
    'Rstd': '*fp32',
    'Lock': '*i32',
    'stride': 'i32',
    'N': 'i32',
}
CONSTANTS = {'GROUP_SIZE_M': 64, 'BLOCK_SIZE_N': 1024}
OPTIONS = {'num_warps': 8}


def jit_function(path):
    tree = ast.parse(path.read_text(), filename=str(path))
    for node in tree.body:
        if not isinstance(node, ast.FunctionDef) or node.name != FUNCTION:
            continue
        for decorator in node.decorator_list:
            target = decorator.func if isinstance(decorator, ast.Call) else decorator
            if (isinstance(target, ast.Attribute) and isinstance(target.value, ast.Name)
                    and target.value.id == 'triton' and target.attr == 'jit'):
                node.decorator_list = [target]
                return ast.fix_missing_locations(ast.Module(body=[node], type_ignores=[]))
    raise SystemExit(f'{FUNCTION} with @triton.jit was not found in {path}')


scope = {'__name__': 'd06_capture', '__file__': str(SOURCE), 'triton': triton, 'tl': tl}
exec(compile(jit_function(SOURCE), str(SOURCE), 'exec'), scope)
fn = scope[FUNCTION]
if set(fn.arg_names) != set(SIGNATURE) | set(CONSTANTS):
    raise SystemExit('signature/constexpr partition differs: ' + repr(fn.arg_names))

compiled = triton.compile(
    ASTSource(fn, signature=SIGNATURE, constexprs=CONSTANTS),
    target=GPUTarget('cuda', 90, 32),
    options=OPTIONS,
)
ptx = compiled.asm['ptx']
if '.target sm_90a' not in ptx:
    raise SystemExit('compiled PTX has no sm_90a target')
if '.entry _layer_norm_bwd_dx_fused' not in ptx:
    raise SystemExit('compiled PTX has no expected entry')
if '.reqntid 256' not in ptx:
    raise SystemExit('compiled PTX has no expected 256-thread block')

OUTPUT.write_text(ptx)
metadata = compiled.metadata._asdict()
record = {
    'compiler': VERSION,
    'triton': triton.__version__,
    'target': 'cuda:90:32',
    'source': str(SOURCE),
    'source_sha256': hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
    'entry': FUNCTION,
    'signature': SIGNATURE,
    'constexprs': CONSTANTS,
    'options': OPTIONS,
    'metadata': metadata,
}
METADATA.write_text(json.dumps(record, indent=1, default=str) + '\n')
print(f'{VERSION}: {OUTPUT.name}: {ptx.count(chr(10))} lines; sha256={hashlib.sha256(ptx.encode()).hexdigest()}')
PY
chmod +x "$B/compile_d06.py"

compile_one() {
  local name=$1
  local py=$2
  local cache=$B/cache-$name
  mkdir -p "$cache"
  TRITON_CACHE_DIR="$cache" "$py" -I -B "$B/compile_d06.py" "$SOURCE" \
    "$OUT/production-$name.ptx" "$OUT/production-$name.json" "$name"
}

echo "== compile production with Triton 3.8.0"
compile_one 3.8.0 "$CONTROL_PY"
echo "== compile production with Triton 3.9.0"
compile_one 3.9.0 "$PY39"

echo "== compile d06 mini twin with Triton 3.9.0"
TWIN_CC=90 TRITON_CACHE_DIR="$B/cache-mini" "$PY39" -I -B \
  "$TWINS/py/triton_twins.py" "$TWINS/py" "$OUT" d06-triton-ln-bwd-lock

cat > "$B/analyze_d06.py" <<'PY'
#!/usr/bin/env python3
import difflib
import json
import re
import sys
from pathlib import Path


RECORDED = Path(sys.argv[1])
CONTROL = Path(sys.argv[2])
NEW = Path(sys.argv[3])
SOURCE = Path(sys.argv[4])
OUT = Path(sys.argv[5])


def write_diff(path, left_name, left, right_name, right):
    lines = list(difflib.unified_diff(
        left.splitlines(keepends=True), right.splitlines(keepends=True),
        fromfile=left_name, tofile=right_name,
    ))
    Path(path).write_text(''.join(lines))
    return len(lines)


def strip_recorded_edits(ptx):
    edits = {'bra-uni': 0, 'elect-sync': 0, 'rn': 0}
    ptx, edits['bra-uni'] = re.subn(r'\bbra\.uni\b', 'bra', ptx, count=1)
    ptx, edits['elect-sync'] = re.subn(
        r'\{ \.reg \.pred ki_p; elect\.sync _\|ki_p, -1; '
        r'@ki_p (st\.shared(?:::cta)?\.b32 \[[^\n]+\], [^;]+;) \}', r'\1', ptx)
    ptx, edits['rn'] = re.subn(r'\b(add|sub|mul)\.rn(?=\.)', r'\1', ptx)
    if edits['elect-sync'] != 2:
        raise SystemExit(f'expected two recorded elect.sync edits, found {edits["elect-sync"]}')
    if edits['rn'] != 52:
        raise SystemExit(f'expected 52 recorded .rn edits, found {edits["rn"]}')
    return ptx, edits


def canonicalize_branches(ptx):
    return re.sub(r'\bbra\.uni\b', 'bra', ptx)


def instructions(ptx):
    """The PTX without comments, `.file` lines and debug sections, which the corpus capture did not keep."""
    lines = []
    for line in ptx.split('\t.section\t.debug')[0].splitlines():
        line = re.sub(r'//.*$', '', line).rstrip()
        if line and not line.lstrip().startswith('.file'):
            lines.append(line + '\n')
    return ''.join(lines)


def source_instruction(lines, source_line, pattern):
    loc = re.compile(rf'\.loc\s+\d+\s+{source_line}\b')
    found = {}
    for index, line in enumerate(lines):
        if loc.search(line):
            for candidate_index, candidate in enumerate(lines[index:index + 8], index):
                if re.search(pattern, candidate):
                    found[candidate_index] = candidate
                    break
    if len(found) != 1:
        raise SystemExit(f'source line {source_line} expected one matching instruction, found {len(found)}')
    return next(iter(found))


def source_line(pattern):
    for number, line in enumerate(SOURCE.read_text().splitlines(), 1):
        if re.search(pattern, line):
            return number
    raise SystemExit(f'source does not contain {pattern}')


def count_order(ptx):
    lines = ptx.splitlines(keepends=True)
    load_index = source_instruction(lines, source_line(r'\bcount\s*=\s*tl\.load\s*\(\s*Count\b'), r'\bld\.global\.b32\b')
    exchange_index = source_instruction(lines, source_line(r'\btl\.atomic_xchg\s*\(\s*Count\b'), r'\batom\.global\.[^;]*\.exch\.b32\b')
    if load_index >= exchange_index:
        raise SystemExit('Count load does not precede Count exchange')
    barriers = [
        index for index in range(load_index + 1, exchange_index)
        if re.search(r'^\s*bar\.sync\s+0\s*;', lines[index])
    ]
    return load_index + 1, exchange_index + 1, barriers


def remove_count_barrier(ptx):
    lines = ptx.splitlines(keepends=True)
    _, _, barriers = count_order(ptx)
    if not barriers:
        raise SystemExit('Triton 3.9.0 PTX has no barrier between Count load and exchange')
    del lines[barriers[-1]]
    return ''.join(lines)


recorded = RECORDED.read_text()
control = CONTROL.read_text()
new = NEW.read_text()
normalized_recorded, edit_counts = strip_recorded_edits(recorded)
canonical_control = canonicalize_branches(control)
unexpected_recorded = write_diff(
    OUT / '3.8-vs-recorded-unexpected.diff', 'recorded-normalized.ptx', instructions(normalized_recorded),
    'production-3.8.0-canonical.ptx', instructions(canonical_control),
)
raw_new = write_diff(
    OUT / '3.9-vs-3.8.diff', 'production-3.8.0.ptx', control,
    'production-3.9.0.ptx', new,
)
new_without_barrier = remove_count_barrier(new)
other_new = write_diff(
    OUT / '3.9-vs-3.8-without-count-barrier.diff', 'production-3.8.0.ptx', control,
    'production-3.9.0-without-count-barrier.ptx', new_without_barrier,
)

control_load, control_exchange, control_barriers = count_order(control)
new_load, new_exchange, new_barriers = count_order(new)
bra_uni = len(re.findall(r'(?m)^\s*(?:@[^ ]+\s+)?bra\.uni\b', new))
report = {
    'recorded_edit_normalization': edit_counts,
    'control_matches_recorded_after_normalization': unexpected_recorded == 0,
    'unexpected_control_diff_lines': unexpected_recorded,
    'raw_3.9_vs_3.8_diff_lines': raw_new,
    'other_3.9_vs_3.8_diff_lines_after_removing_count_barrier': other_new,
    'count': {
        'control_load_line': control_load,
        'control_exchange_line': control_exchange,
        'control_barrier_lines_between': [line + 1 for line in control_barriers],
        'triton_3.9_load_line': new_load,
        'triton_3.9_exchange_line': new_exchange,
        'triton_3.9_barrier_lines_between': [line + 1 for line in new_barriers],
    },
    'bra_uni_sites_3.9': bra_uni,
    'bra_uni_needed': bra_uni > 0,
}
(OUT / 'analysis.json').write_text(json.dumps(report, indent=2) + '\n')
(OUT / 'production-3.9.0-without-count-barrier.ptx').write_text(new_without_barrier)

if control_barriers:
    raise SystemExit('Triton 3.8.0 control unexpectedly has a Count barrier')
if not new_barriers:
    raise SystemExit('Triton 3.9.0 PTX has no Count barrier')
if unexpected_recorded:
    raise SystemExit('Triton 3.8.0 differs from recorded PTX beyond the recorded edits; see 3.8-vs-recorded-unexpected.diff')

status = 'still needed' if bra_uni > 0 else 'not needed'
summary = [
    '# D06T39 summary',
    '',
    f'- Triton 3.8.0 matches the recorded PTX after normalizing bra-uni, two elect.sync stores, and 52 E-mark-rn spellings, ignoring comments, `.file` lines and debug sections.',
    f'- Triton 3.9.0 has {len(new_barriers)} `bar.sync 0` instruction(s) between the Count load and exchange; the 3.8.0 control has none.',
    f'- `bra-uni` is {status} on Triton 3.9.0 PTX ({bra_uni} `bra.uni` instruction(s) found).',
    f'- The raw 3.9-vs-3.8 diff has {raw_new} diff lines; after removing only the Count barrier, {other_new} remain.',
    '- See `3.8-vs-recorded-unexpected.diff`, `3.9-vs-3.8.diff`, `3.9-vs-3.8-without-count-barrier.diff`, and `analysis.json` for complete reports.',
    '',
]
(OUT / 'summary.md').write_text('\n'.join(summary))
print('\n'.join(summary))
PY
chmod +x "$B/analyze_d06.py"

echo "== compare production PTX"
python3 -I -B "$B/analyze_d06.py" "$RECORDED" "$OUT/production-3.8.0.ptx" "$OUT/production-3.9.0.ptx" "$SOURCE" "$OUT"

echo "== hash PTX outputs"
(cd "$OUT" && sha256sum -- *.ptx > sha256.txt && sha256sum -c sha256.txt)
echo "== done $(date); PTX, reports, summary, and manifest are in $OUT"
