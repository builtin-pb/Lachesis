# audit.py SASS [KERNEL...]: from a kernel's first tile copy, or wait for one, to the acquire before the next: what ptxas makes of the wait, the edits and the fences,
# with each instruction's scoreboards (w: set when its result is there, r: when its operands are read) and those it waits for.
import re, sys
SKIP = re.compile(r"^(@!?U?P\d )?(MOV|UMOV|IADD|UIADD|LEA|ULEA|SHF|USHF|LOP|ULOP|IMAD|UIMAD|SEL|USEL|ISETP|UISETP|PLOP|UPLOP|NOP|LDC|ULDC|LDCU|S2|R2UR|VIADD|UP2UR|R2P|P2R|PRMT|CS2|BRA|BSYNC|BSSY|NANO|YIELD|VOTE|ELECT|FMNMX|VIMNMX|IMNMX)")
code = {}
for part in re.split(r"\n\s*Function : ", open(sys.argv[1]).read())[1:]:
    name, body = part.split("\n", 1)
    code[name.strip()] = [(int(a, 16), " ".join(i.split()), int(hi, 16)) for a, i, hi in re.findall(r"/\*([0-9a-f]{4,})\*/\s+(.*?)\s*;\s*/\* 0x[0-9a-f]+ \*/\s*/\* (0x[0-9a-f]+) \*/", body)]
for name in sys.argv[2:] or code:
    ins = code[name]
    copy = next(n for n, i in enumerate(ins) if re.search(r"UTMA(LDG|STG)", i[1]) or ("UTMACMDFLUSH" in i[1] and any("DEPBAR.LE" in j[1] for j in ins[n:n + 5])))
    print("==", name)
    last = next((n for n in range(copy + 1, len(ins)) if "UTMACCTL.IV" in ins[n][1] or re.search(r"\bEXIT\b", ins[n][1])), len(ins))
    for at, i, hi in ins[copy:last + 1]:
        if SKIP.match(i): continue
        w, r, wait = hi >> 46 & 7, hi >> 49 & 7, hi >> 52 & 63
        print(f"  {at:05x} {i:<64}", *(["w%d" % w] if w < 7 else []), *(["r%d" % r] if r < 7 else []), *(["waits " + ",".join(str(b) for b in range(6) if wait >> b & 1)] if wait else []))
