#!/usr/bin/env python3
"""A cuobjdump -sass listing, as compiled.

audit.py LISTING NAME_REGEX prints each matching function's memory, fence, branch and Tensor Memory instructions with
their scoreboard fields (wait mask, the scoreboard the result sets, the one the operands release).
audit.py --ring LISTING says, for each row of ring.cu, whether each thread's flag store waits for its flag load: the
instructions from the load to the store, and "waits" if one of them, or the store, waits on the load's scoreboard.
audit.py --grant LISTING gives, for each row of grant.cu, the order of the tester's find-and-set loop and its flag store.
"""
import re
import sys

KEEP = re.compile(r"\b(LDG|STG|LDS|STS|MEMBAR|FENCE|CCTL|ERRBAR|CGAERRBAR|NOP|UTC\w*|TTUCCTL|ELECT|UELECT|WARPSYNC|ATOM\w*|"
                  r"NANOSLEEP|BRA|CS2R|SYNCS|BPT|LDTM|STTM)\b")


def instructions(body):
    lines = body.split("\n")
    for i, line in enumerate(lines):
        m = re.search(r"/\*([0-9a-f]{4,5})\*/\s+(.*?);\s*/\* 0x[0-9a-f]{16} \*/", line)
        if m:
            word = int(re.search(r"/\* (0x[0-9a-f]{16}) \*/", lines[i + 1]).group(1), 16)
            wait, sets, frees = word >> 52 & 63, word >> 46 & 7, word >> 49 & 7
            yield m.group(1), m.group(2).strip(), wait, sets, frees


def ring(listing):
    rows = {}
    for part in open(listing).read().split("Function : ")[1:]:
        key = re.match(r"_Z4ringILi(\d)ELi(\d)ELi(\d)ELi(\d)E", part)
        code = list(instructions(part))
        # The rendezvous poll is a one-word loop; a measured load is the last strong load before a strong store.
        found = []
        for i, (_, text, *_rest) in enumerate(code):
            if not re.search(r"\bSTG\.E\.STRONG", text):
                continue
            j = max((k for k in range(i) if re.search(r"\bLDG\.E\.STRONG", code[k][1])), default=None)
            if j is None or any("BRA" in c[1] for c in code[j:i]):
                continue  # the flood's store
            board = code[j][3]
            waits = any(c[2] >> board & 1 for c in code[j + 1:i + 1])
            ops = [c[1].split()[0] + ("(waits all)" if c[2] == 63 else "") for c in code[j:i + 1]
                   if KEEP.search(c[1]) and not (c[1] == "NOP" and not c[2]) and "CS2R" not in c[1]]
            found.append(("waits" if waits else "free ") + " " + "; ".join(ops))
        rows[key.groups()] = found
    for (geo, f, m, flood), found in sorted(rows.items()):
        print(f"geo={'clu' if geo == '0' else 'cta'} fences={('none', 'acq', 'rel', 'acq+rel')[int(f)]:<7} "
              f"middle={('none', 'ld.shared', 'st.shared', 'st.global')[int(m)]:<9} flood={flood}")
        for x in found:
            print("   ", x)


def grant(listing):
    names = ("q", "n", "q31", "early", "nowait")
    out = []
    for part in open(listing).read().split("Function : ")[1:]:
        key = re.match(r"_Z5grantILi(\d)ELi(\d)E", part)
        if not key:
            continue  # the driver's trap routine
        row, shared = map(int, key.groups())
        code = [c[1] for c in instructions(part)]
        sets = [i for i, c in enumerate(code) if "UTCATOMSWS.FIND_AND_SET" in c]
        first, last = sets[-2], sets[-1]  # the tester's request and its retry; the holder's come first
        if shared:  # A's flag is the last predicated STS near the loop
            flag = [i for i, c in enumerate(code) if re.match(r"@!?P\d STS ", c) and first - 45 < i < last + 60]
        else:
            flag = [i for i, c in enumerate(code) if "STG.E.STRONG.SM" in c]
        exits = [i for i in range(last, last + 10) if re.search(r"BRA", code[i])]
        where = "after the retry loop's exit branch" if flag and flag[-1] > exits[0] else "before the request"
        warpsync = any("WARPSYNC.ALL" in c for c in code[exits[0]:flag[-1]])
        text = " ".join(c.split()[0] if not c.startswith("@") else " ".join(c.split()[:2]) for c in code[exits[0]:flag[-1] + 1])
        out.append(f"{names[row]:<7} flag={'shared' if shared else 'global'}  {code[flag[-1]].split(',')[0]}: {where}"
                   + (f", WARPSYNC.ALL between: {warpsync}; {text}" if flag[-1] > exits[0] else ""))
    print("\n".join(sorted(out)))


def main():
    if sys.argv[1] in ("--ring", "--grant"):
        return (ring if sys.argv[1] == "--ring" else grant)(sys.argv[2])
    listing, pattern = sys.argv[1:3]
    for part in open(listing).read().split("Function : ")[1:]:
        name = part.split("\n")[0]
        if not re.search(pattern, name):
            continue
        print("##", name)
        for pc, text, wait, sets, frees in instructions(part):
            if KEEP.search(text) and text != "NOP" or text.endswith("NOP") and wait:
                print(f"  {pc} {text:<62} wait={wait:02x} sets={sets if sets < 7 else '-'} frees={frees if frees < 7 else '-'}")


main()
