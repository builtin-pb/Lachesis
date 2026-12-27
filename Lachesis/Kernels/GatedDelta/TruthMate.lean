import Kernels.GatedDelta.TruthKnown

/-! # A wait that is performed has every lane's arrival

So each lane of the warp has come to the same count, with all of its records before performed. -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} (H : History k d) {t u : Thread k} {i j m n : Nat} {r s : Rec}

namespace History

theorem past_of {e : H.E} {p x} (he : H.X.ev e = .own t (t, i) p x) : H.Past t i :=
  fun _ hj _ hm _ _ _ hz => H.earlier he (.inl (by omega)) hz

variable {H} in
theorem Past.mono (h : H.Past t n) (le : m ≤ n) : H.Past t m := fun j hj => h j (by omega)

variable {H} in
theorem Past.here (h : H.Past t (i + 1)) : H.Here t i := h i (by omega)

variable {H} in
theorem Here.past (h : H.Here t i) : H.Past t (i + 1) := fun _ hj => h.mono (by omega)

theorem mate {e : H.E} {p sem x} (wait : H.X.ev e = .own t (t, i) p (.acc ⟨[.meet t.1 (wp t) full m], .read sem (.wait (.reached 32)) x⟩))
    (hc : u.1 = t.1) (hw : wp u = wp t) :
    ∃ j s, (H.runs u)[j]? = some s ∧ (∃ o ins, MeetR s (.meet t.1 (wp t) full m) o ins) ∧ (H.st u j).meets = m ∧ H.Past u j ∧
      ∃ e p y, H.X.ev e = .own u (u, j) p y := by
  have single : d.paired = false := by rw [H.setup.program]; rfl
  have mask : ∀ q : Fin 32, full.testBit q = true := by decide
  rw [← H.setup.peers t] at wait
  obtain ⟨z, -, -, a, ⟨j, p, sm, y, ha, q, o, ins, hm⟩, -⟩ := Warp.joined (.unpaired single) H.issued.1 H.graph H.covered H.ok wait (u := u) (by rw [hc]) hw (mask _)
  obtain ⟨s, hs, hx⟩ := H.got hm
  exact ⟨j, s, hs, ⟨o, ins, hx⟩, (Loc.meet.inj (H.offer hs hx).1).2.2.2.symm, H.past_of ha, a, p, _, ha⟩

/-- In what is done where all wait nothing failed. -/
theorem clean_of (h : ∀ {e t q p}, H.X.ev e ≠ .own t q p .fail) (hr : (H.runs t)[i]? = some r) (hh : H.Here t i) : r.fails = false := by
  by_contra hf
  obtain ⟨st, h1, h2⟩ := StepOut.fails_iff.mp (by simpa using hf)
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 h1
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 h2
  obtain ⟨e, he⟩ := hh i le_rfl (p := p) (q := q) (z := .fail) (by rw [own_at hr, hp]; exact hq)
  exact h he

/-! ## The prologue -/

/-- The first lines are taken in turn. -/
theorem straight : ∀ {i : Nat}, i ≤ 78 → i ≤ (H.runs t).length → (H.st t i).pc = i
  | 0, _, _ => by rw [(H.st_tape t).zero]; rfl
  | i + 1, h, hi => by
    have hr := List.getElem?_eq_getElem (l := H.runs t) (i := i) (by omega)
    have ih := straight (i := i) (by omega) (by omega)
    rw [(H.st_tape t).on H.setup hr, ih]
    all_goals
      have key : (List.range 78).all (fun p => plain (line p).2 && !(line p).2.holds) = true := by decide +kernel
      have := List.all_eq_true.1 key i (List.mem_range.2 (by omega))
      rw [Bool.and_eq_true, Bool.not_eq_true'] at this
      rw [ih]
    · exact this.1
    · exact .inl this.2

end History
end Lachesis.GatedDelta
