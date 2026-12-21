import re,sys
# sassex.py SASS: the instructions around each try_wait (SYNCS.PHASECHK) that has an LDS within four instructions of it, through the next STAS
ins=[re.sub(r"\s*/\* 0x[0-9a-f]+ \*/\s*$","",l).strip() for l in open(sys.argv[1]) if re.search(r"/\*[0-9a-f]{4}\*/",l)]
for i,l in enumerate(ins):
    if "PHASECHK" in l and any(re.search(r"\bLDS\b",x) for x in ins[max(0,i-4):i+5]):
        j=i+1
        while j<len(ins) and "STAS" not in ins[j]: j+=1
        print("\n".join(re.sub(r"\s+"," ",x) for x in ins[max(0,i-4):j+1])); print("...")
