import Kernels.FA4SplitContext.FBranch

/-! # The only way into the correction text is the warp-group test -/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow
variable {S : Launches} {t : S.Thread} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {s z : State} {i n : Nat}

private def correctionPC (pc : Nat) := Nat.ble 3321 pc && Nat.blt pc 5307

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4400000 in
private theorem previous : (List.range 5309).all (fun pc =>
    correctionPC pc || Nat.beq pc 3320 ||
      (Combine.Control.targets pc 5311 (lineAt pc).2).all (fun q => !correctionPC q)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem role : (List.range 16).all (fun w =>
    Nat.beq (w/4) 2 || (Visit.edges w 3320 (lineAt 3320)).all (fun q => !correctionPC q)) = true := by
  decide +kernel

theorem atCorrection (ht : t.1.val = 1)
    (path : Corr.Route H t i s n z) (start : s.pc = 31)
    (kn : Knows s (baseRegs c t.2.2.val t.2.1.val (t.2.2.val/32)))
    (lo : 3321 ≤ z.pc) (hi : z.pc < 5307) : t.2.2.val/128 = 2 := by
  have reg := Visit.seed start kn
  have ok : body s.pc := by rw [start]; rfl
  have arrival : correctionPC s.pc → t.2.2.val/128 = 2 := by rw [start]; intro h; contradiction
  have goal : correctionPC z.pc := Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr lo,Nat.blt_eq.mpr hi⟩
  clear start kn lo hi
  induction path with
  | done => exact arrival goal
  | @step _ s _ _ y _ h _ _ ih =>
    have lt := (decoded_step H ht h).1
    have bound : s.pc < 5309 := by
      simp only [body,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq,Bool.and_eq_true,Bool.or_eq_true] at ok
      omega
    have lim := (Tile.limits H ht).2
    refine ih (Live.propagate H ht Visit.closed (Visit.births (by omega)) ok reg h)
      (inside H ht h ok) ?_ goal
    intro enter
    have edge := List.all_eq_true.mp previous s.pc (List.mem_range.mpr bound)
    simp only [Bool.or_eq_true,Nat.beq_eq] at edge
    rcases edge with (same|gate)|never
    · exact arrival same
    · have hop := Visit.follow H ht reg h
      rw [gate] at hop
      have test := List.all_eq_true.mp role (t.2.2.val/32) (List.mem_range.mpr (by omega))
      rcases Bool.or_eq_true_iff.mp test with yes|no
      · have := Nat.eq_of_beq_eq_true yes
        omega
      have miss := List.all_eq_true.mp no _ hop
      rw [enter] at miss
      contradiction
    have miss := List.all_eq_true.mp never _ (decoded_step H ht h).2.2.1
    rw [enter] at miss
    contradiction

end Lachesis.FA4SplitContext.Tile

#print axioms Lachesis.FA4SplitContext.Tile.atCorrection
