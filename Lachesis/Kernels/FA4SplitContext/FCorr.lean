import Kernels.FA4SplitContext.FStep
import Kernels.FA4SplitContext.FBoot
import Kernels.FA4SplitContext.CorrEntry
import Kernels.FA4SplitContext.CorrZone

/-! # First entry to correction

Any route reaching the output stores first passes PC 3321. Before
that point the registers for the global buffers keep their entry
values, regardless of any shuffle or memory replies after dispatch.
-/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow Combine.Control
open Dispatch (Location Record)
variable {S : Launches} {t : S.Thread} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {s z : State} {r : Record} {i n : Nat}

private def beforeCorr (pc : Nat) := Nat.blt pc 3321 || Nat.ble 5307 pc
private def keep : List Nat := [0,1,2,17,18,19,20,22,23,24,25,27,28,29,33,34,37]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6500000 in
private theorem safeEdges : (List.range 5311).all (fun pc =>
    !(body pc && beforeCorr pc) ||
    (Corr.away keep (lineAt pc).2 &&
     (targets pc 5311 (lineAt pc).2).all (fun q => beforeCorr q || Nat.beq q 3321))) = true := by
  decide +kernel

theorem entersCorr (ht : t.1.val = 1) (path : Corr.Route H t i s n z)
    (seed : s.pc = 31) (b : Knows s (baseRegs c t.2.2.val t.2.1.val (t.2.2.val/32)))
    (lo : 3321 ≤ z.pc) (hi : z.pc < 5307)
    (corr : ∀ m, Corr.Proof H t m 3321 (Corr.start c t.2.2.val t.2.1.val)) :
    Corr.Fits c (S.prog.env t) z := by
  have valid : body s.pc = true := by rw [seed]; rfl
  have before : beforeCorr s.pc = true := by rw [seed]; rfl
  have key : (Corr.start c t.2.2.val t.2.1.val).map Prod.fst = keep := rfl
  have init : Knows s (Corr.start c t.2.2.val t.2.1.val) := by
    intro d v hx
    exact b ((show Keeps (baseRegs c t.2.2.val t.2.1.val (t.2.2.val/32))
        (Corr.start c t.2.2.val t.2.1.val) from by
          repeat' first | exact True.intro | refine And.intro rfl ?_).lookup hx)
  clear b seed
  induction path with
  | done =>
    rw [beforeCorr,Bool.or_eq_true] at before
    rcases before with h|h
    · exact (lo.not_gt (Nat.blt_eq.mp h)).elim
    exact (hi.not_ge (Nat.ble_eq.mp h)).elim
  | @step i s m z y r h vis rest ih =>
    obtain ⟨lt,_,target,frame⟩ := decoded_step H ht h
    have cert := List.all_eq_true.mp safeEdges s.pc (List.mem_range.mpr lt)
    simp only [valid,before,Bool.and_true,Bool.not_true,Bool.false_or,Bool.and_eq_true] at cert
    have saved := Corr.preserved key init frame cert.1
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp cert.2 _ target) with before'|enter
    · exact ih lo hi (inside H ht h valid) before' saved
    exact corr m (Nat.eq_of_beq_eq_true enter) saved le_rfl rest

end Lachesis.FA4SplitContext.Tile
