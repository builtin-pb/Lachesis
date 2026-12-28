import Kernels.SpeculativeTree.FineScanRise

/-! # Exclusive lane offsets and publication of the root -/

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

include H ht in
theorem scanLanes (ok : LaneReads (S:=S) (calls (t.1.val/3)) t c allow)
    (P : T.Walk j j 439 9 (at439 (calls (t.1.val/3)) t c y) []) :
    let x := calls (t.1.val/3)
    ∃ d : LaneScan, T.Walk j (j+57) 496 21 (at496 x t c y) (d.events x t c j) := by
  let x := calls (t.1.val/3)
  let u := t.2.2.val
  let l := u%32
  let b := t.2.1.val
  have h := H.final_text (t:=t) ht
  have hu : u < 1024 := ((H.thread_lt t).2.2 ht).2
  have hl : l < 32 := Nat.mod_lt _ (by decide)
  let f := laneInput x t c
  have hf : ∀ i, f i ≤ 0x7f800000 := lanes_le x b c (u/32)
  let w := u/32
  have hw : w < 32 := by unfold w; omega
  obtain ⟨rise,P⟩ := lanesUp H ht ok P
  obtain ⟨root,P⟩ := shfl (v:=up f 5 l) (w:=up f 5 31) (ok:=true)
    (delta:=4294967295) (bound:=31) P h rfl rfl rfl rfl rfl rfl
    (lt_of_le_of_lt (up_le hf _ _) (by decide)) ok.idx (by rw [idx31 _ hl]; exact ⟨rfl,rfl⟩)
  have P := P.alu (ns:=[u,31]) h rfl rfl rfl rfl rfl (a_low (y:=31) (k:=5) rfl (by decide))
  have P := P.alu (ns:=[l,31]) h rfl rfl rfl rfl rfl (setEq (by omega) (by decide))
  have P := P.alu (ns:=[0,up f 5 l,ind (l = 31)]) h rfl rfl rfl rfl rfl (selRoot f l)
  obtain ⟨d0,P⟩ := fallStep (k:=0) P h rfl rfl hf rfl (ok.fall 0 (by decide))
  have P := Chunk.add_step P h rfl rfl rfl (down_le hf 0 l) (down_le hf 0 (dnSrc 0 l))
  have P := P.alu (ns:=[fp .add (down f 0 l) (down f 0 (dnSrc 0 l)),down f 0 l,ind ((l+1)%32 = 0)])
    h rfl rfl rfl rfl rfl (selPair f 0 l)
  have P := P.alu (ns:=[(l+1)%32,16]) h rfl rfl rfl rfl rfl
    (setEq (by omega) (by decide))
  have P := P.alu (ns:=[down f 0 (dnSrc 0 l),pair f 0 l,ind ((l+1)%32 = 16)])
    h rfl rfl rfl rfl rfl (selDown (f:=f) (k:=0) hl (by decide))
  obtain ⟨d1,P⟩ := fallStep (k:=1) P h rfl rfl hf rfl (ok.fall 1 (by decide))
  have P := Chunk.add_step P h rfl rfl rfl (down_le hf 1 l) (down_le hf 1 (dnSrc 1 l))
  have P := P.alu (ns:=[fp .add (down f 1 l) (down f 1 (dnSrc 1 l)),down f 1 l,ind ((l+1)%16 = 0)])
    h rfl rfl rfl rfl rfl (selPair f 1 l)
  have P := P.alu (ns:=[(l+1)%16,8]) h rfl rfl rfl rfl rfl
    (setEq (by omega) (by decide))
  have P := P.alu (ns:=[down f 1 (dnSrc 1 l),pair f 1 l,ind ((l+1)%16 = 8)])
    h rfl rfl rfl rfl rfl (selDown (f:=f) (k:=1) hl (by decide))
  obtain ⟨d2,P⟩ := fallStep (k:=2) P h rfl rfl hf rfl (ok.fall 2 (by decide))
  have P := Chunk.add_step P h rfl rfl rfl (down_le hf 2 l) (down_le hf 2 (dnSrc 2 l))
  have P := P.alu (ns:=[fp .add (down f 2 l) (down f 2 (dnSrc 2 l)),down f 2 l,ind ((l+1)%8 = 0)])
    h rfl rfl rfl rfl rfl (selPair f 2 l)
  have P := P.alu (ns:=[(l+1)%8,4]) h rfl rfl rfl rfl rfl
    (setEq (by omega) (by decide))
  have P := P.alu (ns:=[down f 2 (dnSrc 2 l),pair f 2 l,ind ((l+1)%8 = 4)])
    h rfl rfl rfl rfl rfl (selDown (f:=f) (k:=2) hl (by decide))
  obtain ⟨d3,P⟩ := fallStep (k:=3) P h rfl rfl hf rfl (ok.fall 3 (by decide))
  have P := Chunk.add_step P h rfl rfl rfl (down_le hf 3 l) (down_le hf 3 (dnSrc 3 l))
  have P := P.alu (ns:=[fp .add (down f 3 l) (down f 3 (dnSrc 3 l)),down f 3 l,ind ((l+1)%4 = 0)])
    h rfl rfl rfl rfl rfl (selPair f 3 l)
  have P := P.alu (ns:=[(l+1)%4,2]) h rfl rfl rfl rfl rfl
    (setEq (by omega) (by decide))
  have P := P.alu (ns:=[down f 3 (dnSrc 3 l),pair f 3 l,ind ((l+1)%4 = 2)])
    h rfl rfl rfl rfl rfl (selDown (f:=f) (k:=3) hl (by decide))
  obtain ⟨d4,P⟩ := fallStep (k:=4) P h rfl rfl hf rfl (ok.fall 4 (by decide))
  have P := Chunk.add_step P h rfl rfl rfl (down_le hf 4 l) (down_le hf 4 (dnSrc 4 l))
  have P := P.alu (ns:=[down f 4 (dnSrc 4 l),fp .add (down f 4 l) (down f 4 (dnSrc 4 l)),ind (l%2 = 0)])
    h rfl rfl rfl rfl rfl (selLast (f:=f) hl)
  have P := FinalShared.store (t:=t) (a:=7184+4*w) (name:=dynName) (o:=4*w) P h rfl rfl
    (CoarseStage.disp32 (p:=7184+4*w) rfl (by omega) (by omega))
    (FinalShared.dynamic H ht (o:=4*w) (k:=4) (u:=1) (by decide) (by omega) (by omega) rfl)
    (lt_of_le_of_lt (warps_le x b c w) (by decide)) (congrArg some (lanes_root x b c w))
  obtain ⟨sync,P⟩ := barrier P h rfl rfl ok.sync
  refine ⟨⟨rise,root,five d0 d1 d2 d3 d4,sync⟩,?_⟩
  exact P.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,trivial⟩

end Lachesis.SpeculativeTree.Fine
