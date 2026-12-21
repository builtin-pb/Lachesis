import json,re,os,sys,collections
# hoist.py GENDIR RUNDIR: stasync mp programs and twins by the destination's wait (relaxed or acquire, restricted acquire
# or not) and whether their SASS loads (LDS) between the cluster barrier's wait and the first try_wait: instances, and
# instances whose load of the st.async's word returned the old value
G,R=sys.argv[1:3]
C=collections.defaultdict(lambda:[0,0,0])
for fn in sorted(os.listdir(f"{G}/progs")):
    if not fn.endswith(".json"): continue
    n=fn[:-5]; sc=json.load(open(f"{G}/progs/{fn}"))
    if not sc["desc"].startswith("mp") or not os.path.exists(f"{R}/{n}.hist"): continue
    dst=sc["threads"][0]["body"]
    if not any("try_wait" in l for l in dst[:-6]): wait="none"
    else:
        w=next(l for l in dst if "try_wait" in l); wait="relaxed" if ".relaxed" in w else "acquire"
    racq="racq" if any("sync_restrict::shared::cluster" in l for l in dst) else "-"
    ins=[l for l in open(f"{R}/{n}.sass").read().split("\n") if re.search(r"/\*[0-9a-f]{4}\*/",l)]
    hoist=False
    for i,l in enumerate(ins):
        if "PHASECHK" in l:
            j=i-1
            while j>=0 and "UCGABAR_WAIT" not in ins[j] and "PHASECHK" not in ins[j]:
                if re.search(r"\bLDS\b",ins[j]): hoist=True
                j-=1
            break
    old=sc["locvals"]["o0"][0] if sc["locvals"]["o0"][0]!=sc["finals"][0]["want"] else sc["locvals"]["o0"][1]
    h=[l.split() for l in open(f"{R}/{n}.hist") if l.strip()]
    k=(wait,racq,"LDS before the wait" if hoist else "LDS after the wait")
    C[k][0]+=1; C[k][1]+=sum(int(x[0]) for x in h); C[k][2]+=sum(int(x[0]) for x in h if int(x[1])==old)
print("wait\tfence\tSASS\tfiles\tinstances\told value read")
for k in sorted(C): print("\t".join(k)+"\t"+"\t".join(map(str,C[k])))
