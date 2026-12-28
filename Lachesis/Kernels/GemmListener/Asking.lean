import Kernels.GemmListener.AskingLines

/-! # The asking warp: round after round -/

namespace Lachesis.GemmListener
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

/-- A round, up to what follows it: another, or the end. -/
theorem ask_round (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 = 0) {v : Nat}
    (cont : ∀ q' : St, if more (a v) then Go k d t a n 726 (m0 1 + (v + 1)) 2 q' (askHead t (v + 1)) F else Go k d t a n 797 (m0 1 + (v + 1)) 2 q' (askEnd (v + 1)) F) :
    Go k d t a (n + 71) 726 (m0 1 + v) 2 q (askHead t v) (asking 1 (ln t) v ++ F) := by
  -- behind the election
  have tail (u z : Nat) :=
    let c := cont { q with fl := u != 0 }
    let last := dite (more (a v) = true) (fun hy => ask_d1 (t := t) h hw hr hy (by rw [ite_eq_left hy] at c; exact c)) (fun hy => ask_d0 (t := t) h hw hr hy (by rw [ite_eq_right hy] at c; exact c))
    show Go k d t a (n + 47) 750 _ 2 { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (ask_c0 (z := z) h hw hr hu (by simp [hu]) last).mono (show _ ≤ n + 47 by omega)) (fun hu => ask_c1 (z := z) h hw hr hu (by simpa using hu) last)
  by_cases hl : ln t < 4
  · unfold asking; simp only [hl, ite_true]
    exact ask_a (m := m0 1 + v) h hw hr (ask_b1 h hw hr hl tail)
  · unfold asking; simp only [hl, ite_false]
    exact ask_a (m := m0 1 + v) h hw hr (ask_b0 h hw hr hl tail)

theorem ask_rounds (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 = 0) {V : Nat} (hV : Visits a V) : ∀ {f v : Nat} {q : St}, v + (f + 1) = V →
    Go k d t a (18 + 71 * (f + 1)) 726 (m0 1 + v) 2 q (askHead t v) (loop (asking 1 (ln t)) (f + 1) v ++ closing k t.1 1 V)
  | 0, v, q, e => by
    have hm : more (a v) = false := by have := hV.2.2; rwa [← e] at this
    rw [loop, loop, List.append_nil]
    refine ask_round h hw hr fun q' => ?_
    rw [hm]
    subst e
    have := ask_e (m := m0 1 + (v + 1)) (q := q') (a := a) h hw hr (V := v + 1)
    simp only [closing, hr, true_and, ite_true, show ¬(1 : Nat) = 2 by decide, Bool.false_eq_true, ite_false]
    exact this
  | f + 1, v, q, e => by
    have hm : more (a v) = true := hV.2.1 v (by omega)
    rw [loop, List.append_assoc]
    refine (ask_round (n := 18 + 71 * (f + 1)) h hw hr fun q' => ?_).mono (by omega)
    rw [hm]
    exact ask_rounds h hw hr hV (by omega)

/-- **The warp that asks.** -/
theorem asking_walk (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 = 0) : Role k d t := by
  intro V
  refine ⟨13 + (18 + 71 * V), fun a hV f => ?_⟩
  obtain ⟨f', rfl⟩ : ∃ f', V = f' + 1 := ⟨V - 1, by have := hV.1; omega⟩
  have := ask_in (n := 18 + 71 * (f' + 1)) (m := m0 1) (F := _) h (ask_rounds h hw hr hV (v := 0) (by omega) (q := { fl := f }))
  rw [hw]
  simp only [before, visit, hr, show ¬(1 : Nat) = 0 by decide, show ¬4 ≤ (1 : Nat) by decide, show ¬(1 : Nat) = 2 by decide, and_self, ite_true, ite_false, List.nil_append]
  exact (Go.sel (by simp [Keeps, regsOpen, hw, hr, List.lookup]) this).mono (by omega)

end Lachesis.GemmListener
