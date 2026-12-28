import Kernels.SpeculativeTree.FineScanOps

/-! # Five levels of addition within each warp -/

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


def five (a b c d e : Told) : Nat → Told
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

def at467 (x : Batch) (t : S.Thread) (c y : Nat) : Regs :=
  let l := t.2.2.val%32
  [(408,up (laneInput x t c) 5 l),(381,l%2),(382,ind (l%2 = 0)),
   (387,(l+1)%4),(388,ind ((l+1)%4 = 0)),
   (393,(l+1)%8),(394,ind ((l+1)%8 = 0)),
   (399,(l+1)%16),(400,ind ((l+1)%16 = 0)),
   (405,(l+1)%32),(406,ind ((l+1)%32 = 0))] ++ parts x t c y

include H ht in
theorem lanesUp (ok : LaneReads (S:=S) (calls (t.1.val/3)) t c allow)
    (P : T.Walk j j 439 9 (at439 (calls (t.1.val/3)) t c y) []) :
    let x := calls (t.1.val/3)
    ∃ d, T.Walk j (j+28) 467 14 (at467 x t c y)
      (series t (j+3) 9 442 5 (up (laneInput x t c)) d) := by
  let x := calls (t.1.val/3)
  let u := t.2.2.val
  let l := u%32
  let b := t.2.1.val
  have h := H.final_text (t:=t) ht
  have hu : u < 1024 := ((H.thread_lt t).2.2 ht).2
  have hl : l < 32 := Nat.mod_lt _ (by decide)
  let f := laneInput x t c
  have hf : ∀ i, f i ≤ 0x7f800000 := lanes_le x b c (u/32)
  let z := base c u
  have hr (i : Nat) : weights x b i ≤ 0x7f800000 := Chunk.residual_le ..
  have P := Chunk.add_step P h rfl rfl rfl (Chunk.balanced_le hr 1 z) (hr (z+2))
  rw [partThree x b c u] at P
  have P := Chunk.add_step P h rfl rfl rfl (part_le x b c u 3) (hr (z+3))
  rw [partFour x b c u,partLane x t c] at P
  have P := P.alu (ns:=[u,1]) (w:=u+1) h rfl rfl rfl rfl rfl (by rw [a_add]; omega)
  obtain ⟨d0,P⟩ := riseStep (k:=0) P h rfl rfl hf rfl (ok.rise 0 (by decide))
  have P := P.alu (ns:=[u,1]) (w:=l%2) h rfl rfl rfl rfl rfl
    (by rw [a_low (y:=1) (k:=1) rfl (by decide)]; unfold l; omega)
  have P := P.alu (ns:=[l%2,0]) h rfl rfl rfl rfl rfl
    (setEq (by omega) (by decide))
  have P := Chunk.add_step P h rfl rfl rfl (up_le hf 0 l) (up_le hf 0 (upSrc 0 l))
  have P := P.alu (ns:=[up f 0 l,fp .add (up f 0 l) (up f 0 (upSrc 0 l)),ind (l%2 = 0)])
    h rfl rfl rfl rfl rfl (selFirst hf hl)
  obtain ⟨d1,P⟩ := riseStep (k:=1) P h rfl rfl hf rfl (ok.rise 1 (by decide))
  have P := P.alu (ns:=[u+1,3]) (w:=(l+1)%4) h rfl rfl rfl rfl rfl
    (by rw [a_low (y:=3) (k:=2) rfl (by decide)]; unfold l; omega)
  have P := P.alu (ns:=[(l+1)%4,0]) h rfl rfl rfl rfl rfl
    (setEq (by omega) (by decide))
  have P := Chunk.add_step P h rfl rfl rfl (up_le hf 1 l) (up_le hf 1 (upSrc 1 l))
  have P := P.alu (ns:=[fp .add (up f 1 l) (up f 1 (upSrc 1 l)),up f 1 l,ind ((l+1)%4 = 0)])
    h rfl rfl rfl rfl rfl (selUp (k:=1) hf hl (by decide))
  obtain ⟨d2,P⟩ := riseStep (k:=2) P h rfl rfl hf rfl (ok.rise 2 (by decide))
  have P := P.alu (ns:=[u+1,7]) (w:=(l+1)%8) h rfl rfl rfl rfl rfl
    (by rw [a_low (y:=7) (k:=3) rfl (by decide)]; unfold l; omega)
  have P := P.alu (ns:=[(l+1)%8,0]) h rfl rfl rfl rfl rfl
    (setEq (by omega) (by decide))
  have P := Chunk.add_step P h rfl rfl rfl (up_le hf 2 l) (up_le hf 2 (upSrc 2 l))
  have P := P.alu (ns:=[fp .add (up f 2 l) (up f 2 (upSrc 2 l)),up f 2 l,ind ((l+1)%8 = 0)])
    h rfl rfl rfl rfl rfl (selUp (k:=2) hf hl (by decide))
  obtain ⟨d3,P⟩ := riseStep (k:=3) P h rfl rfl hf rfl (ok.rise 3 (by decide))
  have P := P.alu (ns:=[u+1,15]) (w:=(l+1)%16) h rfl rfl rfl rfl rfl
    (by rw [a_low (y:=15) (k:=4) rfl (by decide)]; unfold l; omega)
  have P := P.alu (ns:=[(l+1)%16,0]) h rfl rfl rfl rfl rfl
    (setEq (by omega) (by decide))
  have P := Chunk.add_step P h rfl rfl rfl (up_le hf 3 l) (up_le hf 3 (upSrc 3 l))
  have P := P.alu (ns:=[fp .add (up f 3 l) (up f 3 (upSrc 3 l)),up f 3 l,ind ((l+1)%16 = 0)])
    h rfl rfl rfl rfl rfl (selUp (k:=3) hf hl (by decide))
  obtain ⟨d4,P⟩ := riseStep (k:=4) P h rfl rfl hf rfl (ok.rise 4 (by decide))
  have P := P.alu (ns:=[u+1,31]) (w:=(l+1)%32) h rfl rfl rfl rfl rfl
    (by rw [a_low (y:=31) (k:=5) rfl (by decide)]; unfold l; omega)
  have P := P.alu (ns:=[(l+1)%32,0]) h rfl rfl rfl rfl rfl
    (setEq (by omega) (by decide))
  have P := Chunk.add_step P h rfl rfl rfl (up_le hf 4 l) (up_le hf 4 (upSrc 4 l))
  have P := P.alu (ns:=[fp .add (up f 4 l) (up f 4 (upSrc 4 l)),up f 4 l,ind ((l+1)%32 = 0)])
    h rfl rfl rfl rfl rfl (selUp (k:=4) hf hl (by decide))
  refine ⟨five d0 d1 d2 d3 d4,?_⟩
  exact P.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    congrArg some (partLane x t c).symm,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Lachesis.SpeculativeTree.Fine
