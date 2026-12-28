import Kernels.FA4SplitContext.CorrRegisters

/-! # Vectors two to five and their addresses -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile
variable {S : Launches} {t : S.Thread} {p f a : Launched} {c : FA4SplitContext.Call}
  {m n u keys q pre y : Nat} {tail : List (Entry (Option Nat × Loc))} {b : Regs} {F : Final}
  (H : History c S p f a) (ht : t.1.val = 1)
  (stage : u=0 ∨ u=1) (low : Below (cut u) b)
  (ok : 0 < keys ∧ keys ≤ 65536) (div : F.recip y)
include H ht stage low ok div

set_option maxRecDepth 24576 in
set_option maxHeartbeats 2200000 in
theorem middle_vec (j : Nat) (piece : j=1 ∨ j=2)
    (next : Walk (S.prog.env t) n (onDeck u (j+1)) (m+1)
      (work t.2.2.val u (j+1) y ++ carry u t.2.2.val keys q pre b) tail) :
    Walk (S.prog.env t) (n+28) (onDeck u j) m
      (work t.2.2.val u j y ++ carry u t.2.2.val keys q pre b)
      (transfer (S.prog.env t) t.2.1.val t.2.2.val u j F ++ tail) := by
  have code := Tile.text H ht
  let k := u
  have hu : k < 2 := by unfold k; omega
  have small : j < 16 := by omega
  have size := cell_bound hu small
  have addr := addr_fits (tid:=t.2.2.val) (a:=cellStart k j) (by omega)
  have mem := tensorCells ht size
  have live := carry_low (tid:=t.2.2.val) (keys:=keys) (q:=q) (pre:=pre) stage low
  simp only [transfer,List.cons_append,List.nil_append]
  obtain ⟨_,_,two,three,four,five,_⟩ := scatter hu (limits H ht).2
  have high : (AluOp.add 32).apply [atVec k t.2.2.val 0,bump t.2.2.val (2*j)] =
      atVec k t.2.2.val (2*j) := by rcases piece with rfl|rfl; exact two; exact four
  have nextWord : (AluOp.add 32).apply [atVec k t.2.2.val (2*j),bump t.2.2.val 1] =
      atVec k t.2.2.val (2*j+1) := by rcases piece with rfl|rfl; exact three; exact five
  have permitted : j=1 ∨ j=2 ∨ (4 ≤ j ∧ j<15) := by rcases piece with h|h; exact .inl h; exact .inr (.inl h)
  rcases stage with rfl|rfl <;> rcases piece with rfl|rfl
  all_goals
    let i := (⟨_,small⟩ : Fin 16).val
    iterate 5 refine Go.alu code rfl rfl rfl rfl rfl rfl ?_
    refine Go.past code rfl rfl rfl rfl ?_
    refine Go.alu code rfl rfl rfl rfl rfl (cell_addr (tid:=t.2.2.val) hu small) ?_
    refine tcLd code (F.accum i) rfl rfl rfl addr mem (F.small i small) ?_
    iterate 4 refine Go.alu code rfl rfl rfl rfl rfl rfl ?_
    refine Go.any code rfl rfl rfl rfl (mulTotal _) fun z0 p0 => ?_
    refine Go.any code rfl rfl rfl rfl (mulTotal _) fun z1 p1 => ?_
    refine Go.any code rfl rfl rfl rfl (mulTotal _) fun z2 p2 => ?_
    refine Go.any code rfl rfl rfl rfl (mulTotal _) fun z3 p3 => ?_
    refine Go.alu code rfl rfl rfl rfl rfl (present_key ok) ?_
    iterate 3 refine Go.alu code rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu code rfl rfl rfl rfl rfl high ?_
    iterate 2 refine Go.unpack code rfl rfl rfl ?_
    refine emit (pc:=writePC k i 0) (r:=dstKey k i 0) (xs:=srcKeys k i 0)
      H ht hu div i 0 (by omega) (by rfl) (vec_op (j:=i) (d:=0) hu permitted (by decide)) (by rfl) (by dsimp only [k,i]; try rfl) p0 p1 (by rfl) ?_
    refine Go.alu code rfl rfl rfl rfl rfl nextWord ?_
    iterate 2 refine Go.unpack code rfl rfl rfl ?_
    refine emit (pc:=writePC k i 1) (r:=dstKey k i 1) (xs:=srcKeys k i 1)
      H ht hu div i 1 (by omega) (by rfl) (vec_op (j:=i) (d:=1) hu permitted (by decide)) (by rfl) (by dsimp only [k,i]; try rfl) p2 p3 (by rfl) ?_
    refine trimMany (36+(work t.2.2.val k i y).length) live rfl rfl ?_ next
    repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.middle_vec
