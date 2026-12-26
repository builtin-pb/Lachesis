import Kernels.TopK.K3

/-! # The ending after the rounds: its trees in the normal forms -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}

/-- The send of a block's two counts, on its way to the cluster's barrier: `X` goes on, told the counts. -/
def snN (w q ro rm : Nat) (X : Nat → Nat → Tree) : Tree := .act (.ld (.sp .shared) 4 1 (w + 1408)) fun a => .act (.ld (.sp .shared) 4 1 (w + 1536)) fun a1 =>
  br ((AluOp.setp Cmp.gt 32 false).apply [q, 7]) (.act (.mapa (w + 1024) q) fun a2 => .act (.st .cluster 4 (dis 32 ((AluOp.add 32).apply [a2.getD 0 0, (AluOp.shl 32).apply [ro, 2]]) 0) [(AluOp.or 32).apply [(AluOp.shl 32).apply [(AluOp.min 32 false).apply [a1.getD 0 0, rm], 16], a.getD 0 0]]) fun _ =>
    X (a.getD 0 0) ((AluOp.min 32 false).apply [a1.getD 0 0, rm])) (X (a.getD 0 0) ((AluOp.min 32 false).apply [a1.getD 0 0, rm]))

section
variable {t : Thread k}
set_option maxRecDepth 100000 in
theorem chX {F s rm na ne lo hi tot cn i : Nat} : ∀ {m ptr g c : Nat}, T15858 (t := t) F m s rm na ne lo hi tot cn i ptr g c = chT (v41 k t) s (T15870 (t := t) F s rm na ne lo hi tot cn i) m ptr g c
  | 0, _, _, _ => rfl
  | m + 1, ptr, g, c => by rw [chT_eq, ← chX]; rfl
set_option maxRecDepth 100000 in
theorem midX {F s rm na ne lo hi tot cn i : Nat} (hc : cn < 3072) : T15870 (t := t) F s rm na ne lo hi tot cn i = T15916 (t := t) F s rm ne hi tot := by
  unfold T15870; rw [a_ltu, br_yes (by omega)]
set_option maxRecDepth 100000 in
theorem tiX {F s lim : Nat} : ∀ {m q ptr g : Nat}, T15924 (t := t) F m s q ptr lim g = tiT (v41 k t) s lim .done m q ptr g
  | 0, _, _, _ => rfl
  | m + 1, q, ptr, g => by rw [tiT_eq, ← tiX]; rfl
set_option maxRecDepth 100000 in
theorem tyX {F s rm ne hi tot : Nat} : T15916 (t := t) F s rm ne hi tot = tyN F (v41 k t) s rm (v2 k t) ((AluOp.add 32).apply [v10822 k t, 528]) ne hi tot .done := by
  unfold T15916 tyN; rw [tiX]; rfl
set_option maxRecDepth 100000 in
theorem emX {F s rm na ne : Nat} : (T15835 (t := t) F s rm na ne).next [] = .act (.ld (.sp .shared) 4 1 (win k t + 1056)) fun a => .act (.ld (.sp .shared) 4 1 (win k t + 1060)) fun a1 =>
    emN F (v41 k t) s na (v2 k t) ((AluOp.add 32).apply [v10822 k t, 148096]) ((AluOp.and 32).apply [a.getD 0 0, 65535]) (fun i => T15870 (t := t) F s rm na ne ((AluOp.and 32).apply [a.getD 0 0, 65535]) ((AluOp.shr 32 false).apply [a.getD 0 0, 16]) (a1.getD 0 0) ((AluOp.add 32).apply [na, v2152 k t]) i)
      (tyN F (v41 k t) s rm (v2 k t) ((AluOp.add 32).apply [v10822 k t, 528]) ne ((AluOp.shr 32 false).apply [a.getD 0 0, 16]) (a1.getD 0 0) .done) := by
  refine congrArg (Tree.act _) (funext fun a => congrArg (Tree.act _) (funext fun a1 => ?_))
  unfold emN
  refine congrArg₂ (br _) (congrArg₂ (br _) ?_ rfl) tyX
  exact chX
set_option maxRecDepth 100000 in
theorem pfX {F s rm na ne : Nat} : ((T15759 (t := t) F s rm na ne).next []).next [] = br ((AluOp.setp Cmp.ne 32 false).apply [v2 k t, 0]) (pfN (win k t) (v0 k t) (T15835 (t := t) F s rm na ne)) (T15835 (t := t) F s rm na ne) := rfl
set_option maxRecDepth 100000 in
theorem snX {F s rm : Nat} : (T15746 (t := t) F s rm).next [] = snN (win k t) (v2 k t) (v0 k t) rm fun na ne => T15759 (t := t) F s rm na ne := rfl
theorem arrX {F s rm na ne : Nat} : ∃ K K', T15759 (t := t) F s rm na ne = .act (.arr 8935) K ∧ K [] = .act (.await (8935 + 1)) K' := ⟨_, _, rfl, rfl⟩
theorem barX {F s rm na ne : Nat} : ∃ K, T15835 (t := t) F s rm na ne = .act (.bar 9010) K := ⟨_, rfl⟩
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.emX
#print axioms Lachesis.TopK.pfX
