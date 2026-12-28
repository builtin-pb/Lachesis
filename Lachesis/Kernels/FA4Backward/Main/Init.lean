import Kernels.FA4Backward.Main.Seed

/-! # One elected lane initializes all 26 words

Both ranks expect local fills. Only rank zero also counts an arrival
from its peer. Offsets are relative to this CTA's shared base. -/

namespace Lachesis.Backward.Main.Init
open Front Setup Script Lachesis.Flow

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

variable {S : Launches} {D : Setup S} {t : S.Thread}

def ready (D : Setup S) (t : S.Thread) : Regs :=
  [(98,base t+24),(97,base t+328),(96,base t+16),(95,base t+312),
   (94,base t+320),(93,base t+8),(92,base t+304),(91,base t+56),
   (90,base t+48),(89,base t+40),(88,base t+32),(87,base t+104),
   (86,base t+96),(85,base t+152),(84,base t+144),(83,base t+128),
   (82,base t+112),(81,base t+88),(80,base t+80),(79,base t+72),
   (78,base t+64),(77,base t+296),(76,base t+352),(75,base t+344)] ++ startRegs D t

def votes (t : S.Thread) : MbCount := ⟨2-block t%2, by constructor <;> omega⟩

def seeds (t : S.Thread) : List Act :=
  [fixed (seed t 0 (votes t)),fixed (seed t 8 ⟨1,by decide⟩),
   fixed (seed t 16 (votes t)),fixed (seed t 24 ⟨1,by decide⟩),
   fixed (seed t 32 ⟨1,by decide⟩),fixed (seed t 40 ⟨8,by decide⟩),
   fixed (seed t 48 ⟨1,by decide⟩),fixed (seed t 56 ⟨8,by decide⟩),
   fixed (seed t 64 ⟨1,by decide⟩),fixed (seed t 72 ⟨16,by decide⟩),
   fixed (seed t 80 ⟨1,by decide⟩),fixed (seed t 88 ⟨16,by decide⟩),
   fixed (seed t 96 ⟨16,by decide⟩),fixed (seed t 104 ⟨2,by decide⟩),
   fixed (seed t 112 ⟨1,by decide⟩),fixed (seed t 120 ⟨1,by decide⟩),
   fixed (seed t 144 ⟨1,by decide⟩),fixed (seed t 152 ⟨8,by decide⟩),
   fixed (seed t 296 ⟨32,by decide⟩),fixed (seed t 304 (votes t)),
   fixed (seed t 312 ⟨1,by decide⟩),fixed (seed t 320 (votes t)),
   fixed (seed t 328 ⟨1,by decide⟩),fixed (seed t 336 ⟨1,by decide⟩),
   fixed (seed t 344 ⟨2,by decide⟩),fixed (seed t 352 ⟨2,by decide⟩)]

def init (D : Setup S) (t : S.Thread) :=
  gate (warp t = 0) (picked D t 99 (seeds t))

theorem prepare (h : Active D t) :
    Span t 73 128 0 0 (startRegs D t) (ready D t)
      (if warp t = 0 then 1 else 0) (init D t) := by
  intro n m log f done cont
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=344) (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=352) (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=296) (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=64) (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=72) (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=80) (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=88) (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=112) (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=128) (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=144) (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=152) (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=96) (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=104) (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=32) (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=40) (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=48) (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=56) (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=304) (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=8) (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=320) (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=312) (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=16) (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=328) (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=24) (by decide)) ?_

  refine Go.alu h.text rfl rfl rfl rfl rfl (h.warp_ne (p:=0) (by decide)) ?_
  unfold init
  refine Span.run (n:=n) (Span.skip (j:=128) (x:=1) (c:=ready D t)
    h (warp t = 0) rfl rfl (y:=ind (warp t ≠ 0)) rfl (by simp [ind]) (by decide)
    (by trivial) ?_) cont
  intro n m log f done cont
  refine Span.run (n:=n) (Span.pick (j:=128) h rfl rfl rfl rfl (by decide) (by trivial) ?_) ?_
  · intro n m log f done cont
    unfold seeds
    refine plant (p:=0) (j:=0) h rfl rfl (votes t) rfl rfl rfl (by decide) rfl ?_
    refine plant (p:=0) (j:=8) h rfl rfl ⟨1,by decide⟩ rfl rfl rfl (by decide) rfl ?_
    refine plant (p:=0) (j:=16) h rfl rfl (votes t) rfl rfl rfl (by decide) rfl ?_
    refine plant (p:=0) (j:=24) h rfl rfl ⟨1,by decide⟩ rfl rfl rfl (by decide) rfl ?_
    refine plant (p:=0) (j:=32) h rfl rfl ⟨1,by decide⟩ rfl rfl rfl (by decide) rfl ?_
    refine plant (p:=0) (j:=40) h rfl rfl ⟨8,by decide⟩ rfl rfl rfl (by decide) rfl ?_
    refine plant (p:=0) (j:=48) h rfl rfl ⟨1,by decide⟩ rfl rfl rfl (by decide) rfl ?_
    refine plant (p:=0) (j:=56) h rfl rfl ⟨8,by decide⟩ rfl rfl rfl (by decide) rfl ?_
    refine plant (p:=0) (j:=64) h rfl rfl ⟨1,by decide⟩ rfl rfl rfl (by decide) rfl ?_
    refine plant (p:=0) (j:=72) h rfl rfl ⟨16,by decide⟩ rfl rfl rfl (by decide) rfl ?_
    refine plant (p:=0) (j:=80) h rfl rfl ⟨1,by decide⟩ rfl rfl rfl (by decide) rfl ?_
    refine plant (p:=0) (j:=88) h rfl rfl ⟨16,by decide⟩ rfl rfl rfl (by decide) rfl ?_
    refine plant (p:=0) (j:=96) h rfl rfl ⟨16,by decide⟩ rfl rfl rfl (by decide) rfl ?_
    refine plant (p:=0) (j:=104) h rfl rfl ⟨2,by decide⟩ rfl rfl rfl (by decide) rfl ?_
    refine plant (p:=0) (j:=112) h rfl rfl ⟨1,by decide⟩ rfl rfl rfl (by decide) rfl ?_
    refine plant (p:=0) (j:=120) h rfl rfl ⟨1,by decide⟩ rfl rfl rfl (by decide) rfl ?_
    refine plant (p:=0) (j:=144) h rfl rfl ⟨1,by decide⟩ rfl rfl rfl (by decide) rfl ?_
    refine plant (p:=0) (j:=152) h rfl rfl ⟨8,by decide⟩ rfl rfl rfl (by decide) rfl ?_
    refine plant (p:=0) (j:=296) h rfl rfl ⟨32,by decide⟩ rfl rfl rfl (by decide) rfl ?_
    refine plant (p:=0) (j:=304) h rfl rfl (votes t) rfl rfl rfl (by decide) rfl ?_
    refine plant (p:=0) (j:=312) h rfl rfl ⟨1,by decide⟩ rfl rfl rfl (by decide) rfl ?_
    refine plant (p:=0) (j:=320) h rfl rfl (votes t) rfl rfl rfl (by decide) rfl ?_
    refine plant (p:=0) (j:=328) h rfl rfl ⟨1,by decide⟩ rfl rfl rfl (by decide) rfl ?_
    refine plant (p:=0) (j:=336) h rfl rfl ⟨1,by decide⟩ rfl rfl rfl (by decide) rfl ?_
    refine plant (p:=0) (j:=344) h rfl rfl ⟨2,by decide⟩ rfl rfl rfl (by decide) rfl ?_
    refine plant (p:=0) (j:=352) h rfl rfl ⟨2,by decide⟩ rfl rfl rfl (by decide) rfl ?_
    exact cont _
  intro l
  exact Go.sel (by trivial) (cont l)

def meeting (t : S.Thread) :=
  [fixed initFence,
   together t 129 false (send t 0 .relaxed),
   together t 130 false (recv t 0)]

theorem publish_all (h : Active D t) : Span t 128 131 0 2 (ready D t) (ready D t) 2 (meeting t) := by
  intro n m log f done cont
  unfold meeting
  refine publish h rfl rfl ?_
  refine clusterArrive (k:=0) h rfl rfl ?_
  intro _
  refine clusterWait (k:=0) h rfl rfl ?_
  intro _
  exact cont _

end Lachesis.Backward.Main.Init
