import Kernels.SpeculativeTree.FineScanWarpRise

/-! # The first warp publishes the offsets for all 32 warps -/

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

def at548 (x : Batch) (t : S.Thread) (c y : Nat) : Regs :=
  (441,down (laneInput x t c) 5 (t.2.2.val%32)) :: parts x t c y

include H ht

theorem firstWarp (ok : WarpReads (S:=S) (calls (t.1.val/3)) t c allow)
    (lead : t.2.2.val < 32)
    (P : T.Walk j j 498 21 (at496 (calls (t.1.val/3)) t c y) []) :
    let x := calls (t.1.val/3)
    let f := warps x t.2.1.val c
    let u := t.2.2.val
    ∃ rise fall, T.Walk j (j+50) 548 31 (at548 x t c y)
      ([(j+13,read (S:=S) t dynName (4*u) (.num (f u)))] ++
        series t (j+14) 21 512 3 (up f) rise ++
        series t (j+30) 26 528 4 (down f) fall ++
        [(j+49,write (S:=S) t dynName (4*u) (down f 5 u))]) := by
  let x := calls (t.1.val/3)
  let u := t.2.2.val
  let l := u%32
  let b := t.2.1.val
  have h := H.final_text (t:=t) ht
  have hu : u < 1024 := ((H.thread_lt t).2.2 ht).2
  have hl : l < 32 := Nat.mod_lt _ (by decide)
  let f := warps x b c
  have hf : ∀ i, f i ≤ 0x7f800000 := warps_le x b c
  obtain ⟨rise,P⟩ := warpsUp H ht ok lead P
  have P := P.alu (ns:=[0,up f 5 l,ind (l = 31)]) h rfl rfl rfl rfl rfl (selRoot f l)
  obtain ⟨d0,P⟩ := fallStep (k:=0) P h rfl rfl hf rfl (ok.fall lead 0 (by decide))
  have P := Chunk.add_step P h rfl rfl rfl (down_le hf 0 l) (down_le hf 0 (dnSrc 0 l))
  have P := P.alu (ns:=[fp .add (down f 0 l) (down f 0 (dnSrc 0 l)),down f 0 l,ind ((l+1)%32 = 0)])
    h rfl rfl rfl rfl rfl (selPair f 0 l)
  have P := P.alu (ns:=[down f 0 (dnSrc 0 l),pair f 0 l,ind ((l+1)%32 = 16)])
    h rfl rfl rfl rfl rfl (selDown (f:=f) (k:=0) hl (by decide))
  obtain ⟨d1,P⟩ := fallStep (k:=1) P h rfl rfl hf rfl (ok.fall lead 1 (by decide))
  have P := Chunk.add_step P h rfl rfl rfl (down_le hf 1 l) (down_le hf 1 (dnSrc 1 l))
  have P := P.alu (ns:=[fp .add (down f 1 l) (down f 1 (dnSrc 1 l)),down f 1 l,ind ((l+1)%16 = 0)])
    h rfl rfl rfl rfl rfl (selPair f 1 l)
  have P := P.alu (ns:=[down f 1 (dnSrc 1 l),pair f 1 l,ind ((l+1)%16 = 8)])
    h rfl rfl rfl rfl rfl (selDown (f:=f) (k:=1) hl (by decide))
  obtain ⟨d2,P⟩ := fallStep (k:=2) P h rfl rfl hf rfl (ok.fall lead 2 (by decide))
  have P := Chunk.add_step P h rfl rfl rfl (down_le hf 2 l) (down_le hf 2 (dnSrc 2 l))
  have P := P.alu (ns:=[fp .add (down f 2 l) (down f 2 (dnSrc 2 l)),down f 2 l,ind ((l+1)%8 = 0)])
    h rfl rfl rfl rfl rfl (selPair f 2 l)
  have P := P.alu (ns:=[down f 2 (dnSrc 2 l),pair f 2 l,ind ((l+1)%8 = 4)])
    h rfl rfl rfl rfl rfl (selDown (f:=f) (k:=2) hl (by decide))
  obtain ⟨d3,P⟩ := fallStep (k:=3) P h rfl rfl hf rfl (ok.fall lead 3 (by decide))
  have P := Chunk.add_step P h rfl rfl rfl (down_le hf 3 l) (down_le hf 3 (dnSrc 3 l))
  have P := P.alu (ns:=[fp .add (down f 3 l) (down f 3 (dnSrc 3 l)),down f 3 l,ind ((l+1)%4 = 0)])
    h rfl rfl rfl rfl rfl (selPair f 3 l)
  have P := P.alu (ns:=[down f 3 (dnSrc 3 l),pair f 3 l,ind ((l+1)%4 = 2)])
    h rfl rfl rfl rfl rfl (selDown (f:=f) (k:=3) hl (by decide))
  obtain ⟨d4,P⟩ := fallStep (k:=4) P h rfl rfl hf rfl (ok.fall lead 4 (by decide))
  have P := Chunk.add_step P h rfl rfl rfl (down_le hf 4 l) (down_le hf 4 (dnSrc 4 l))
  have P := P.alu (ns:=[down f 4 (dnSrc 4 l),fp .add (down f 4 l) (down f 4 (dnSrc 4 l)),ind (l%2 = 0)])
    h rfl rfl rfl rfl rfl (selLast (f:=f) hl)
  have P := FinalShared.store (t:=t) (a:=7184+4*u) (name:=dynName) (o:=4*u) P h rfl rfl
    (CoarseStage.disp32 (p:=7184+4*u) rfl (by omega) (by omega))
    (FinalShared.dynamic H ht (o:=4*u) (k:=4) (u:=1) (by decide) (by omega) (by omega) rfl)
    (lt_of_le_of_lt (down_le hf 5 u) (by decide))
    (congrArg some (congrArg (down f 5) (Nat.mod_eq_of_lt lead)))
  refine ⟨rise,five d0 d1 d2 d3 d4,?_⟩
  exact P.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem scanWarps (ok : WarpReads (S:=S) (calls (t.1.val/3)) t c allow)
    (P : T.Walk j j 496 21 (at496 (calls (t.1.val/3)) t c y) []) :
    let x := calls (t.1.val/3)
    ∃ d : WarpScan, T.Walk j (j+warpSteps t) 550 (warpMeets t) (at550 x t c y)
      (d.events x t c j) := by
  let x := calls (t.1.val/3)
  let u := t.2.2.val
  have hu : u < 1024 := ((H.thread_lt t).2.2 ht).2
  have h := H.final_text (t:=t) ht
  have test : (AluOp.setp .ne 32 false).apply [u,0] = ind (u ≠ 0) := by
    rw [a_ne,Nat.mod_eq_of_lt (show u < 2^32 by omega)]
    rfl
  have P := P.alu (ns:=[u,31]) (w:=ind (31 < u)) h rfl rfl rfl rfl rfl
    (by rw [a_gtu,Nat.mod_eq_of_lt (show u < 2^32 by omega),Nat.mod_eq_of_lt (show 31 < 2^32 by decide)])
  have P := P.branch (w:=ind (31 < u)) h rfl rfl rfl
  have sync := ok.sync
  by_cases lead : t.2.2.val < 32
  · rw [ind_zero (by unfold u; omega),ite_eq_left rfl] at P
    have P := P.keep (at496 x t c y) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,trivial⟩
    obtain ⟨rise,fall,Q⟩ := firstWarp H ht ok lead P.resume
    have P := (P.join Q).alu (ns:=[u,0]) h rfl rfl rfl rfl rfl test
    simp only [warpMeets,lead,↓reduceIte] at sync
    obtain ⟨bar,P⟩ := barrier P h rfl rfl sync
    refine ⟨⟨rise,fall,bar⟩,?_⟩
    simp only [WarpScan.events,warpSteps,warpMeets,lead,↓reduceIte]
    exact P
  · rw [ind_one (by unfold u; omega),ite_eq_right (by decide : (1:Nat) ≠ 0)] at P
    have P := P.keep (at548 x t c y) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    have P := P.alu (ns:=[u,0]) h rfl rfl rfl rfl rfl test
    simp only [warpMeets,lead,↓reduceIte] at sync
    obtain ⟨bar,P⟩ := barrier P h rfl rfl sync
    refine ⟨⟨fun _ => Told.all,fun _ => Told.all,bar⟩,?_⟩
    simp only [WarpScan.events,warpSteps,warpMeets,lead,↓reduceIte]
    exact P

end Lachesis.SpeculativeTree.Fine
