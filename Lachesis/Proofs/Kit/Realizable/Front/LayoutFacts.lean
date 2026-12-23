import Proofs.Kit.Realizable.Front.LayoutLookup
import Proofs.Kit.Realizable.Front.LayoutDecode

/-!
# Decoding places the declared variables

Each variable is placed after those before it (`Vars.place`), so what lookup needs of a layout (`Placed`) holds of every
prefix of it.
-/

namespace Lachesis.Realizable.Layout

open Front

/-- What placing keeps: names are distinct, a shared address lies past the reserved bytes at a multiple of its
variable's alignment, and any other begins a slot. -/
structure Fine (vs : List Var) : Prop where
  names : vs.Pairwise fun v u => v.name ≠ u.name
  shared : ∀ v ∈ vs, v.space = .shared → sharedBase ≤ v.base ∧ v.align ∣ v.base
  slots : ∀ v ∈ vs, v.space ≠ .shared → slotSize ∣ v.base

private theorem up {a u : Nat} (h : 0 < u) : a ≤ (a + u - 1) / u * u := by
  have := Nat.div_add_mod' (a + u - 1) u
  have := Nat.mod_lt (a + u - 1) h
  omega

private theorem last {vs : List Var} {p : Var → Bool} {f : Var → Nat} {n : Nat} {P : Nat → Prop} (h0 : P n)
    (h : ∀ v ∈ vs, p v → P (f v)) : P ((vs.filter p).getLast?.elim n f) := by
  cases e : (vs.filter p).getLast? with
  | none => exact h0
  | some v =>
    have hv := List.mem_filter.mp (List.mem_of_getLast? e)
    exact h v hv.1 hv.2

private theorem passed {α : Type} {p : Prop} [Decidable p] {x y : Except String α} {r : α}
    (h : (if p then x else y) = .ok r) (hx : x ≠ .ok r) : ¬p ∧ y = .ok r := by
  split at h
  · exact (hx h).elim
  · exact ⟨by assumption, h⟩

private theorem step {vs : List Var} {d : Decl} {i : Front.Item} {v : Var} (e : Vars.place vs d i = .ok v) (h : Fine vs) :
    Fine (vs ++ [v]) := by
  unfold Vars.place at e
  split at e
  swap
  · cases e
  rename_i space _
  have e := skip_if e (fun z => by cases z)
  obtain ⟨fresh, e⟩ := passed e (fun z => by cases z)
  obtain ⟨pow, e⟩ := passed e (fun z => by cases z)
  have e := skip_if e (fun z => by cases z)
  have e := skip_if e (fun z => by cases z)
  have e := skip_if e (fun z => by cases z)
  obtain rfl := Except.ok.inj e
  clear e
  have fresh : ∀ v ∈ vs, v.name ≠ i.id := by simpa using fresh
  set unit := (Nat.lcm _ _).lcm _
  have pos : 0 < unit := by
    rw [← show unit.nextPowerOfTwo = unit by simpa using pow]
    exact Nat.pos_of_isPowerOfTwo (Nat.isPowerOfTwo_nextPowerOfTwo _)
  have hal : d.align.getD (d.ty.width / 8 * d.vec) ∣ unit := (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)
  have slot : slotSize ∣ 2 ^ 32 := ⟨2 ^ 14, rfl⟩
  refine ⟨List.pairwise_append.mpr ⟨h.names, List.pairwise_singleton _ _, by simpa using fresh⟩, ?_, ?_⟩ <;>
    intro v hv hs <;> rcases List.mem_append.mp hv with hv | hv
  · exact h.shared v hv hs
  · obtain rfl := List.mem_singleton.mp hv
    obtain rfl : space = .shared := hs
    exact ⟨(last (P := (sharedBase ≤ ·)) le_rfl fun v hv hp => ((h.shared v hv (by simpa using hp)).1.trans
      (Nat.le_add_right _ _))).trans (up pos), hal.trans (Nat.dvd_mul_left _ _)⟩
  · exact h.slots v hv hs
  · obtain rfl := List.mem_singleton.mp hv
    cases space <;> first
      | exact (hs rfl).elim
      | exact last (P := (slotSize ∣ ·)) slot fun v hv hp => (h.slots v hv (by rintro z; simp [z] at hp)).add (dvd_refl _)
      | exact last (P := (slotSize ∣ ·)) (dvd_refl slotSize) fun v hv hp =>
          (h.slots v hv (by rintro z; simp [z] at hp)).add (dvd_refl _)

/-- What a successful layout gives, from its declarations and the names its instructions use. -/
theorem fine {ds named V} (e : Vars.of ds named = .ok V) : Fine V.vars := by
  unfold Vars.of at e
  have e := skip_if e (fun z => by cases z)
  obtain ⟨vs, hf, e⟩ := bind_ok.mp e
  obtain rfl := pure_ok.mp e
  revert hf
  suffices ∀ (xs : List (Decl × Front.Item)) us, Fine us →
      xs.foldlM (fun vs (x : Decl × Front.Item) => do pure (vs ++ [← Vars.place vs x.1 x.2])) us = .ok vs → Fine vs from
    this _ [] ⟨.nil, by simp, by simp⟩
  intro xs
  induction xs with
  | nil => intro us h e; obtain rfl := pure_ok.mp e; exact h
  | cons x xs ih =>
    intro us h e
    obtain ⟨ws, hw, e⟩ := bind_ok.mp e
    obtain ⟨v, hv, hw⟩ := bind_ok.mp hw
    obtain rfl := pure_ok.mp hw
    exact ih _ (step hv h) e

theorem source_placed {V : Vars} (h : Source V) : Placed V := by
  obtain ⟨_, _, h⟩ := h
  have h := fine h
  refine ⟨fun v hv u hu e _ => ?_, fun v hv k hk ha => ?_⟩
  · rw [List.inj_on_of_nodup_map (List.pairwise_map.mpr h.names) hv hu e]
  · by_cases hs : v.space = .shared
    · exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero ha).trans (h.shared v hv hs).2)
    · have := h.slots v hv hs
      unfold slotSize at this
      rcases hk with rfl | rfl <;> omega

end Lachesis.Realizable.Layout
