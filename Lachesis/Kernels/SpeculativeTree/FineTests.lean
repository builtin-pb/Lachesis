import Kernels.SpeculativeTree.FineScanTrace

/-! # PC 552–568. Four comparisons using the scan of the selected chunk. -/

namespace Lachesis.SpeculativeTree.Fine
open Front Flow Lachesis.Float
open Chunk (base weights)
open CoarseStage (scaled pref)
variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  (H : History S programs n calls)
  {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
  {j c y : Nat} {x : Batch}

def at595 (x : Batch) (t : S.Thread) (c y : Nat) : Regs :=
  [(374,pref x t.2.1.val (c+1)),(309,7184+4*(t.2.2.val/32)),(261,y)] ++ indices x t c

def at568 (x : Batch) (t : S.Thread) (c y : Nat) : Regs :=
  let z := base c t.2.2.val
  let f := fun i => ind (hit x t.2.1.val c (z+i))
  [(511,f 0),(514,f 1),(517,f 2),(520,f 3),(502,ind (t.2.2.val ≠ 0))] ++ at595 x t c y

include H
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

theorem comparisons (ht : t.1.val%3 = 2)
    (hy : f32.ex false y = f32.ex false (scaled x t.2.1.val))
    (p : T.Walk j j 552 (warpMeets t) (at552 x t c y) []) :
    T.Walk j (j+16) 568 (warpMeets t) (at568 x t c y) [] := by
  let b := t.2.1.val
  let u := t.2.2.val
  let z := base c u
  have hu : u < 1024 := ((H.thread_lt t).2.2 ht).2
  have h := H.final_text (t:=t) ht
  have one : part x b c u 1 = weights x b z := Chunk.sum_zero (Chunk.residual_le ..)
  have two : part x b c u 2 = balanced (weights x b) 1 z := by
    unfold part
    rw [sequential_succ]
    change fp .add (part x b c u 1) _ = _
    rw [one]
    rfl
  have hv := carry_le x b c u
  have hp := Chunk.sequential_le (Chunk.chunkSum_le x b) c
  have hi (i : Nat) (h4 : i < 4) : inclusive (weights x b) (base c u+i) ≤ 0x7f800000 := by
    rw [←finish x b c u i hu h4]
    exact (Chunk.sum_word hv (part_le x b c u _)).1
  have q := p
  have q := Chunk.add_step q h rfl rfl (by rw [one];rfl) hv (part_le x b c u 1)
  rw [finish x b c u 0 hu (by decide)] at q
  have q := Chunk.add_step q h rfl rfl (by rw [two];rfl) hv (part_le x b c u 2)
  rw [finish x b c u 1 hu (by decide)] at q
  have q := Chunk.add_step q h rfl rfl rfl hv (part_le x b c u 3)
  rw [finish x b c u 2 hu (by decide)] at q
  have q := Chunk.add_step q h rfl rfl rfl hv (part_le x b c u 4)
  rw [finish x b c u 3 hu (by decide)] at q
  have q := Chunk.add_step q h rfl rfl rfl hp (hi 0 (by decide))
  have q := q.alu (ns:=[fp .add (pref x b c) (inclusive (weights x b) (z+0)),y])
    h rfl rfl rfl rfl rfl (test hy _)
  have q := q.alu (ns:=[ind (below (scaled x b)
      (fp .add (pref x b c) (inclusive (weights x b) (z+0)))),ind (below 0 (weights x b (z+0)))])
    (w:=ind (hit x b c (z+0))) h rfl rfl rfl rfl rfl hit_bit
  have q := Chunk.add_step q h rfl rfl rfl hp (hi 1 (by decide))
  have q := q.alu (ns:=[fp .add (pref x b c) (inclusive (weights x b) (z+1)),y])
    h rfl rfl rfl rfl rfl (test hy _)
  have q := q.alu (ns:=[ind (below (scaled x b)
      (fp .add (pref x b c) (inclusive (weights x b) (z+1)))),ind (below 0 (weights x b (z+1)))])
    (w:=ind (hit x b c (z+1))) h rfl rfl rfl rfl rfl hit_bit
  have q := Chunk.add_step q h rfl rfl rfl hp (hi 2 (by decide))
  have q := q.alu (ns:=[fp .add (pref x b c) (inclusive (weights x b) (z+2)),y])
    h rfl rfl rfl rfl rfl (test hy _)
  have q := q.alu (ns:=[ind (below (scaled x b)
      (fp .add (pref x b c) (inclusive (weights x b) (z+2)))),ind (below 0 (weights x b (z+2)))])
    (w:=ind (hit x b c (z+2))) h rfl rfl rfl rfl rfl hit_bit
  have q := Chunk.add_step q h rfl rfl rfl hp (hi 3 (by decide))
  have q := q.alu (ns:=[fp .add (pref x b c) (inclusive (weights x b) (z+3)),y])
    h rfl rfl rfl rfl rfl (test hy _)
  have q := q.alu (ns:=[ind (below (scaled x b)
      (fp .add (pref x b c) (inclusive (weights x b) (z+3)))),ind (below 0 (weights x b (z+3)))])
    (w:=ind (hit x b c (z+3))) h rfl rfl rfl rfl rfl hit_bit
  exact q.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Lachesis.SpeculativeTree.Fine
