"""Check the message rows' machine code, from `nvdisasm -g -hex`.

Per row: the instructions from the payload store to the flag store (W) and from the flag load to the payload load (R), with the
scoreboards each sets (w, r) and waits on. A row is bad if one of the four accesses is missing, repeated or out of order, if a
side message-probes.py's ALL gives neither a fence nor a release or acquire flag access has a fence or cache control, or a
fence side none (`fence.acquire.sys` is a bare `CCTL.IVALL`).
`held` says whether an instruction after the flag load, to the payload load, waits on the flag load's scoreboard: if so, the
compiled code orders the two loads.
"""
import importlib.util
import re
import sys
from pathlib import Path

spec = importlib.util.spec_from_file_location("probes", Path(__file__).with_name("message-probes.py"))
probes = importlib.util.module_from_spec(spec)
spec.loader.exec_module(probes)

ORDERING = r"MEMBAR[.\w]*|CCTL[.\w]*|FENCE[.\w]*|(?:CGA)?ERRBAR|DEPBAR[.\w]*"
SHOWN = re.compile(r"\b(LDG|STG|LDS|STS|LD|ST|ATOM\w*|RED\w*|NOP|BRA|BSYNC|BAR|WARPSYNC|SYNCS)\b|" + ORDERING)

text = open(sys.argv[1]).read().splitlines()
rows, name, line = {}, None, None
for i, s in enumerate(text):
    if m := re.match(r"\.text\.(\S+):", s):
        name = m.group(1)
        rows[name] = []
    if m := re.search(r'//## File "[^"]+", line (\d+)', s):
        line = int(m.group(1))
    if name is None:
        continue
    if m := re.match(r"\s*(\.L_x_\d+):", s):
        rows[name].append((None, m.group(1), 7, 7, 0))
    if m := re.match(r"\s*/\*[0-9a-f]{4,}\*/\s+(.*?);?\s*/\* 0x[0-9a-f]+ \*/", s):
        control = int(re.search(r"0x([0-9a-f]+)", text[i + 1]).group(1), 16)
        rows[name].append((line, m.group(1).strip(" ;"), control >> 46 & 7, control >> 49 & 7, control >> 52 & 63))


def spaces(name):
    """The address spaces of the payload, flag store and flag load: S shared, G global, empty for generic."""
    flags = row(name)
    if flags in probes.SYS:  # the corpus's spellings: a release or acquire flag access global, a relaxed one generic
        _, release, acquire, _, _ = probes.SYS[flags]
        return "G", "G" * (release == "release"), "G" * (acquire == "acquire")
    payload, flag = place_spaces(name)
    return payload, flag, flag


def place_spaces(name):
    """The payload's and flag's address spaces, by the row's place."""
    if "shared_cta_globalflag" in name:
        return "", "G"
    if "shared_cta" in name:
        return "S", "S"
    if "sharedflag" in name:
        return "G", "" if "nodep" in name else "S"
    return "G", "G"


def show(window):
    shown = []
    for line, op, writes, reads, waits in window:
        if line is None:
            shown.append(op)
        elif SHOWN.search(op) or waits:
            bars = [f"w{writes}"] * (writes != 7) + [f"r{reads}"] * (reads != 7) + [f"wait{waits:06b}"] * (waits != 0)
            shown.append(re.sub(r"^((?:@!?U?P\w+\s+)?\S+).*", r"\1", op) + "{" + " ".join(bars) + "}")
    return "; ".join(shown)


def row(name):
    """The row's entry name in message-probes.py's ALL."""
    return max((f for f in probes.ALL if name.endswith("_" + f)), key=len)


def sides(name):
    """Per side, the step between its two accesses and its flag access's semantics, from the row's entry in ALL."""
    wstep, release, acquire, rstep, _ = probes.ALL[row(name)]
    return (wstep, release), (rstep, acquire)


bad = 0
rows = {name: code for name, code in rows.items() if name.startswith("mp_")}
for name, code in rows.items():
    payload, fstore, fload = spaces(name)
    # message-probes.py gives the four accesses these .loc lines.
    at = [[k for k, x in enumerate(code) if x[0] == loc and re.search(rf"(^|\s){op}\b", x[1])]
          for loc, op in ((201, "ST" + payload), (202, "ST" + fstore), (211, "LD" + fload), (212, "LD" + payload))]
    if any(len(x) != 1 for x in at) or at[0] >= at[1] or at[2] >= at[3]:
        bad += 1
        print("BAD", name, at)
        continue
    write, read = show(code[at[0][0]:at[1][0] + 1]), show(code[at[2][0]:at[3][0] + 1])
    ordering = sorted(set(re.findall(ORDERING, write + read)))
    for (kind, semantics), side in zip(sides(name), (write, read)):
        fence = kind not in ("", "spin")
        ordered = re.search(ORDERING, side)
        if not fence and semantics == "relaxed" and ordered or fence and not ordered:
            bad += 1
            print("BAD:", kind or semantics, "side with", sorted(set(re.findall(ORDERING, side))) or "no fence", name)
    sb = code[at[2][0]][2]
    held = sb != 7 and any(x[4] >> sb & 1 for x in code[at[2][0] + 1:at[3][0] + 1])
    print(name, "| W:", write, "| R:", read, "| ordering:", ",".join(ordering) or "none", "| held:", "yes" if held else "no")
print("rows", len(rows), "bad", bad)
sys.exit(bad != 0)
