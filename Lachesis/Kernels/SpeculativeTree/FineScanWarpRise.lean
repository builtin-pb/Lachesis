import Kernels.SpeculativeTree.FineScanRise

/-! # Warp zero scans the 32 published totals -/

namespace Lachesis.SpeculativeTree.Fine
open Front Flow
open FinalShared (dynName read write)
open Chunk (weights base)

variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  (H : History S programs n calls) (ht : t.1.val%3 = 2)
  {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
  {j c y : Nat}

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def at527 (x : Batch) (t : S.Thread) (c y : Nat) : Regs :=
  let u := t.2.2.val
  let l := u%32
  [(476,up (warps x t.2.1.val c) 5 l),(455,7184+4*u),
   (443,ind ((l+1)%4 = 2)),(444,ind ((l+1)%8 = 4)),
   (445,ind ((l+1)%16 = 8)),(446,ind ((l+1)%32 = 16)),(447,ind (l = 31)),
   (448,ind ((l+1)%32 = 0)),(449,ind ((l+1)%16 = 0)),
   (450,ind ((l+1)%8 = 0)),(451,ind ((l+1)%4 = 0)),(452,ind (l%2 = 0)),
   (441,down (laneInput x t c) 5 l)] ++ parts x t c y

include H ht in
theorem warpsUp (ok : WarpReads (S:=S) (calls (t.1.val/3)) t c allow)
    (lead : t.2.2.val < 32)
    (P : T.Walk j j 498 21 (at496 (calls (t.1.val/3)) t c y) []) :
    let x := calls (t.1.val/3)
    let f := warps x t.2.1.val c
    let u := t.2.2.val
    ∃ d, T.Walk j (j+29) 527 26 (at527 x t c y)
      ([(j+13,read (S:=S) t dynName (4*u) (.num (f u)))] ++ series t (j+14) 21 512 3 (up f) d) := by
  let x := calls (t.1.val/3)
  let u := t.2.2.val
  let l := u%32
  let b := t.2.1.val
  have h := H.final_text (t:=t) ht
  have hu : u < 1024 := ((H.thread_lt t).2.2 ht).2
  have hl : l < 32 := Nat.mod_lt _ (by decide)
  let f := warps x b c
  have hf : ∀ i, f i ≤ 0x7f800000 := warps_le x b c
  have P := P.alu (ns:=[(l+1)%4,2]) h rfl rfl rfl rfl rfl (setEq (by omega) (by decide))
  have P := P.alu (ns:=[(l+1)%8,4]) h rfl rfl rfl rfl rfl (setEq (by omega) (by decide))
  have P := P.alu (ns:=[(l+1)%16,8]) h rfl rfl rfl rfl rfl (setEq (by omega) (by decide))
  have P := P.alu (ns:=[(l+1)%32,16]) h rfl rfl rfl rfl rfl (setEq (by omega) (by decide))
  have P := P.alu (ns:=[l,31]) h rfl rfl rfl rfl rfl (setEq (by omega) (by decide))
  have P := P.alu (ns:=[(l+1)%32,0]) h rfl rfl rfl rfl rfl (setEq (by omega) (by decide))
  have P := P.alu (ns:=[(l+1)%16,0]) h rfl rfl rfl rfl rfl (setEq (by omega) (by decide))
  have P := P.alu (ns:=[(l+1)%8,0]) h rfl rfl rfl rfl rfl (setEq (by omega) (by decide))
  have P := P.alu (ns:=[(l+1)%4,0]) h rfl rfl rfl rfl rfl (setEq (by omega) (by decide))
  have P := P.alu (ns:=[l%2,0]) h rfl rfl rfl rfl rfl (setEq (by omega) (by decide))
  have P := P.alu (ns:=[u,2]) h rfl rfl rfl rfl rfl (CoarseStage.shift hu)
  have P := P.alu (ns:=[7184]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.alu (ns:=[7184,4*u]) (w:=7184+4*u) h rfl rfl rfl rfl rfl (by rw [a_add]; omega)
  have P := FinalShared.load (t:=t) (a:=7184+4*u) (name:=dynName) (o:=4*u) P h rfl rfl
    (CoarseStage.disp32 (p:=7184+4*u) rfl (by omega) (by omega))
    (FinalShared.dynamic H ht (o:=4*u) (k:=4) (u:=1) (by decide) (by omega) (by omega) rfl)
    (lt_of_le_of_lt (hf u) (by decide)) (ok.load lead)
  have eq : f u = up f 0 l := by rw [up]; exact congrArg f (Nat.mod_eq_of_lt lead).symm
  obtain ⟨d0,P⟩ := riseStep (k:=0) P h rfl rfl hf (congrArg some eq) (ok.rise lead 0 (by decide))
  have P := Chunk.add_step P h rfl rfl (by rw [←eq]; rfl) (up_le hf 0 l) (up_le hf 0 (upSrc 0 l))
  have P := P.alu (ns:=[up f 0 l,fp .add (up f 0 l) (up f 0 (upSrc 0 l)),ind (l%2 = 0)])
    h rfl rfl (by rw [←eq]; rfl) rfl rfl (selFirst hf hl)
  obtain ⟨d1,P⟩ := riseStep (k:=1) P h rfl rfl hf rfl (ok.rise lead 1 (by decide))
  have P := Chunk.add_step P h rfl rfl rfl (up_le hf 1 l) (up_le hf 1 (upSrc 1 l))
  have P := P.alu (ns:=[fp .add (up f 1 l) (up f 1 (upSrc 1 l)),up f 1 l,ind ((l+1)%4 = 0)])
    h rfl rfl rfl rfl rfl (selUp (k:=1) hf hl (by decide))
  obtain ⟨d2,P⟩ := riseStep (k:=2) P h rfl rfl hf rfl (ok.rise lead 2 (by decide))
  have P := Chunk.add_step P h rfl rfl rfl (up_le hf 2 l) (up_le hf 2 (upSrc 2 l))
  have P := P.alu (ns:=[fp .add (up f 2 l) (up f 2 (upSrc 2 l)),up f 2 l,ind ((l+1)%8 = 0)])
    h rfl rfl rfl rfl rfl (selUp (k:=2) hf hl (by decide))
  obtain ⟨d3,P⟩ := riseStep (k:=3) P h rfl rfl hf rfl (ok.rise lead 3 (by decide))
  have P := Chunk.add_step P h rfl rfl rfl (up_le hf 3 l) (up_le hf 3 (upSrc 3 l))
  have P := P.alu (ns:=[fp .add (up f 3 l) (up f 3 (upSrc 3 l)),up f 3 l,ind ((l+1)%16 = 0)])
    h rfl rfl rfl rfl rfl (selUp (k:=3) hf hl (by decide))
  obtain ⟨d4,P⟩ := riseStep (k:=4) P h rfl rfl hf rfl (ok.rise lead 4 (by decide))
  have P := Chunk.add_step P h rfl rfl rfl (up_le hf 4 l) (up_le hf 4 (upSrc 4 l))
  have P := P.alu (ns:=[fp .add (up f 4 l) (up f 4 (upSrc 4 l)),up f 4 l,ind ((l+1)%32 = 0)])
    h rfl rfl rfl rfl rfl (selUp (k:=4) hf hl (by decide))
  refine ⟨five d0 d1 d2 d3 d4,?_⟩
  exact P.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Lachesis.SpeculativeTree.Fine
