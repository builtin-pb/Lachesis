import Kernels.SpeculativeTree.FineScanTrace
import Kernels.SpeculativeTree.FineScanMath
import Kernels.SpeculativeTree.CoarseStageAddr

/-! # Steps shared by the two trees, and the final addition of their results -/

namespace Lachesis.SpeculativeTree.Fine
open Front Flow
open FinalShared (dynName read write)
open Chunk (weights base)

variable {S : Launches} {t : S.Thread} {allow : Record → Prop}
  {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
  {i j pc m : Nat} {b : Regs} {rs : List (Nat × Record)}
  {dst flag k : Nat} {a : Src Reg} {f : Nat → Nat}

theorem riseStep (P : T.Walk i j pc m b rs)
    (h : OfText (S.prog.env t) finalText.line 681 0) (hp : Nat.blt pc 681 = true)
    (hc : finalText.line pc = (none,.shfl .up dst flag a (.imm (2^k)) (.imm 0) (.imm full)))
    (hf : ∀ i, f i ≤ 0x7f800000)
    (hv : opd 0 b a = some (up f k (t.2.2.val%32)))
    (ok : OffersAt (S:=S) t m pc (up f k) allow) :
    let l := t.2.2.val%32
    ∃ d, T.Walk i (j+1) (pc+1) (m+1)
      ((flag,if (shflSrc .up l (2^k) 0).2 then 1 else 0)::(dst,up f k (upSrc k l))::b)
      (rs ++ [(j,Dispatch.ballot (S:=S) t m pc (up f k l) d)]) :=
  shfl P h hp hc hv rfl rfl rfl (lt_of_le_of_lt (up_le hf _ _) (by decide)) ok ⟨rfl,rfl⟩

theorem fallStep (P : T.Walk i j pc m b rs)
    (h : OfText (S.prog.env t) finalText.line 681 0) (hp : Nat.blt pc 681 = true)
    (hc : finalText.line pc = (none,.shfl .bfly dst flag a (.imm (2^(4-k))) (.imm 31) (.imm full)))
    (hf : ∀ i, f i ≤ 0x7f800000)
    (hv : opd 0 b a = some (down f k (t.2.2.val%32)))
    (ok : OffersAt (S:=S) t m pc (down f k) allow) :
    let l := t.2.2.val%32
    ∃ d, T.Walk i (j+1) (pc+1) (m+1)
      ((flag,if (shflSrc .bfly l (2^(4-k)) 31).2 then 1 else 0)::(dst,down f k (dnSrc k l))::b)
      (rs ++ [(j,Dispatch.ballot (S:=S) t m pc (down f k l) d)]) :=
  shfl P h hp hc hv rfl rfl rfl (lt_of_le_of_lt (down_le hf _ _) (by decide)) ok ⟨rfl,rfl⟩

theorem partThree (x : Batch) (b c u : Nat) :
    fp .add (balanced (weights x b) 1 (base c u)) (weights x b (base c u + 2)) =
      part x b c u 3 := by
  unfold part
  rw [sequential_succ,sequential_succ,sequential_succ]
  rw [show sequential (fun i => weights x b (base c u+i)) 0 = 0 from rfl]
  have hz (z : Nat) : weights x b z ≤ 0x7f800000 := Chunk.residual_le ..
  rw [Chunk.sum_zero (hz _)]
  rfl

theorem partFour (x : Batch) (b c u : Nat) :
    fp .add (part x b c u 3) (weights x b (base c u+3)) = part x b c u 4 :=
  (sequential_succ (fun i => weights x b (base c u+i)) 3).symm

theorem partLane (x : Batch) (t : S.Thread) (c : Nat) :
    part x t.2.1.val c t.2.2.val 4 = up (laneInput x t c) 0 (t.2.2.val%32) := by
  unfold laneInput lanes four
  rw [up,show 32*(t.2.2.val/32)+t.2.2.val%32 = t.2.2.val by omega]

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem scanFinish {n : Nat} {calls : Nat → Batch} {c y : Nat}
    (H : History S programs n calls) (ht : t.1.val%3 = 2)
    (ok : CarryReads (S:=S) (calls (t.1.val/3)) t c allow)
    (P : T.Walk j j 550 (warpMeets t) (at550 (calls (t.1.val/3)) t c y) []) :
    let x := calls (t.1.val/3)
    T.Walk j (j+2) 552 (warpMeets t) (at552 x t c y) (carryEvents x t c j) := by
  let x := calls (t.1.val/3)
  let u := t.2.2.val
  let w := u/32
  let b := t.2.1.val
  have hu : u < 1024 := ((H.thread_lt t).2.2 ht).2
  have hw : w < 32 := by unfold w; omega
  have h := H.final_text (t:=t) ht
  have hl := down_le (lanes_le x b c w) 5 (u%32)
  have hr := down_le (warps_le x b c) 5 w
  have P := FinalShared.load (t:=t) (a:=7184+4*w) (name:=dynName) (o:=4*w) P h rfl rfl
    (CoarseStage.disp32 (p:=7184+4*w) rfl (by omega) (by omega))
    (FinalShared.dynamic H ht (o:=4*w) (k:=4) (u:=1) (by decide) (by omega) (by omega) rfl)
    (lt_of_le_of_lt hr (by decide)) ok
  have P := Chunk.add_step P h rfl rfl rfl hl hr
  exact P.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Lachesis.SpeculativeTree.Fine
