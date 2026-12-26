import Kernels.TopkMask.RadixWinner

/-! # Repeated instructions within a digit

The local histogram may revisit the same instruction many times.
Every other interval has distinct labels, even if neighbors are
missing, zero counts are suppressed, or a candidate never stores. -/

namespace Lachesis.TopkMask.Radix.PassData
open Front
set_option Elab.async false

variable {S : Launches} {t : S.Thread} {i phase d b a k j pc : Nat} {z y : Record}

private theorem stage (x : PassData) (ha : a < 8) :
    ((x.segment t i phase d (6+2*a)).map Prod.fst).Nodup ∧
    ((x.segment t i phase d (7+2*a)).map Prod.fst).Nodup := by
  have reads : x.segment t i phase d (6+2*a) =
      Scan.loads t a (x.scan a).self (x.scan a).other := by interval_cases a <;> rfl
  have writes : x.segment t i phase d (7+2*a) =
      Scan.save t a (Scan.value t a (x.scan a).self (x.scan a).other) := by
    interval_cases a <;> rfl
  rw [reads,writes]
  dsimp only [Scan.loads, Scan.save]
  split_ifs <;> simp

private theorem labels (x : PassData) (hb : b < 25) (hi : b ≠ 1) (hv : b ≠ 23) :
    ((x.segment t i phase d b).map Prod.fst).Nodup := by
  by_cases start : b < 6
  · interval_cases b
    · rw [segment,initial]
      split <;> simp
    · contradiction
    · rw [segment]
      dsimp only [Exchange.sent,Exchange.cleared]
      split_ifs <;> simp
    · rw [segment,Signal.actions]
      split <;> simp
    · rw [segment]; simp
    · rw [segment,Exchange.seed]
      split <;> simp
  by_cases last : 22 ≤ b
  · interval_cases b
    · rw [segment,Election.defaults]
      split <;> simp
    · contradiction
    · rw [segment]
      dsimp only [Election.tally]
      split <;> simp
  have h := x.stage (t := t) (i := i) (phase := phase) (d := d) (show (b-6)/2 < 8 by omega)
  rcases (show b = 6+2*((b-6)/2) ∨ b = 7+2*((b-6)/2) by omega) with he|he
  · rw [he]; exact h.1
  · rw [he]; exact h.2

theorem writer_unique (x : PassData) (h : (x.segment t i phase d b)[k]? = some (pc,z))
    (h' : (x.segment t i phase d b)[j]? = some (pc,y)) (hb : b < 25) (hi : b ≠ 1) :
    k = j ∧ z = y := by
  by_cases hv : b = 23
  · subst b; exact x.vote_unique h h'
  let pcs := (x.segment t i phase d b).map Prod.fst
  have nd : pcs.Nodup := x.labels hb hi hv
  have left : pcs[k]? = some pc := by unfold pcs; rw [List.getElem?_map,h]; rfl
  have right : pcs[j]? = some pc := by unfold pcs; rw [List.getElem?_map,h']; rfl
  obtain ⟨_,lk⟩ := List.getElem?_eq_some_iff.mp left
  obtain ⟨_,lj⟩ := List.getElem?_eq_some_iff.mp right
  have eq := nd.getElem_inj_iff.mp (lk.trans lj.symm)
  subst j
  exact ⟨rfl,(Prod.mk.inj (Option.some.inj (h.symm.trans h'))).2⟩

end Lachesis.TopkMask.Radix.PassData
#print axioms Lachesis.TopkMask.Radix.PassData.writer_unique
