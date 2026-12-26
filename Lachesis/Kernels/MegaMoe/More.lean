import Kernels.MegaMoe.Trap

/-! # A thread that has done all its records goes on, or is at the end

`World.more` gives a thread of a world one record more, of which nothing has happened. What is proved of all worlds holds of the longer one; so the line that a thread stands at has a step (`World.goes`). -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {N : Nat → Nat}

/-- **The same execution, and one record more of one thread.** -/
theorem World.more (W0 : World k d C) (hf : ∀ {e t r j}, W0.H.ev e ≠ .own t r j .fail) {t0 : Thread k} {z : State} {r : Rec} (hv : Next (env k d t0) (W0.st t0 (W0.runs t0).length) r z) (hm : ∀ st ∈ r.own, ∀ l x o, Ev.meet l x o ∉ st) (hp : W0.Past t0 (W0.runs t0).length) :
    ∃ W : World k d C, (W0.runs t0).length < (W.runs t0).length ∧ W.st t0 (W0.runs t0).length = W0.st t0 (W0.runs t0).length ∧ W.Past t0 (W0.runs t0).length ∧ W.runs t0 = W0.runs t0 ++ [r] := by
  obtain ⟨st2, ρ2, T2, e2⟩ := (W0.tape t0).snoc (W0.set.codeEq t0) (W0.set.win_lt t0) ((W0.tape t0).last ▸ hv)
  obtain ⟨runs', hruns⟩ : ∃ runs' : Thread k → List Rec, runs' = fun u => if u = t0 then W0.runs u ++ [r] else W0.runs u := ⟨_, rfl⟩
  have r0 : runs' t0 = W0.runs t0 ++ [r] := by rw [hruns]; exact ite_eq_left rfl
  have r1 : ∀ u, u ≠ t0 → runs' u = W0.runs u := fun u hu => by rw [hruns]; exact ite_eq_right hu
  have old : ∀ (u : Thread k) (i : Nat), i < (W0.runs u).length → (runs' u)[i]? = (W0.runs u)[i]? := fun u i hi => by
    by_cases hu : u = t0
    · subst hu; rw [r0, List.getElem?_append_left hi]
    · rw [r1 u hu]
  have oldO : ∀ (u : Thread k) (i k' j : Nat), i < (W0.runs u).length → ownAt runs' u i k' j = ownAt W0.runs u i k' j := fun u i k' j hi => by simp only [ownAt, old u i hi]
  have lo : ∀ {u : Thread k} {i k' j : Nat} {x : Ev Loc}, ownAt W0.runs u i k' j = some x → i < (W0.runs u).length := fun hx => by
    simp only [ownAt, Option.bind_eq_some_iff] at hx
    obtain ⟨_, hx, -⟩ := hx; exact (List.getElem?_eq_some_iff.1 hx).1
  have up : ∀ {u : Thread k} {i k' j : Nat} {x : Ev Loc}, ownAt W0.runs u i k' j = some x → ownAt runs' u i k' j = some x := fun hx => (oldO _ _ _ _ (lo hx)).trans hx
  have new : ∀ {u : Thread k} {i k' j : Nat} {l : Loc} {x : Offer} {o : Offers}, ownAt runs' u i k' j = some (.meet l x o) → ownAt W0.runs u i k' j = some (.meet l x o) := by
    intro u i k' j l x o hx
    by_cases hi : i < (W0.runs u).length
    · rwa [oldO _ _ _ _ hi] at hx
    exfalso
    simp only [ownAt, Option.bind_eq_some_iff] at hx
    obtain ⟨rc, h1, st, h2, h3⟩ := hx
    by_cases hu : u = t0
    · subst hu
      rw [r0] at h1
      have hl := (List.getElem?_eq_some_iff.1 h1).1
      simp only [List.length_append, List.length_singleton] at hl
      obtain rfl : i = (W0.runs u).length := by omega
      rw [List.getElem?_append_right le_rfl, Nat.sub_self] at h1
      cases h1
      exact hm st (List.mem_of_getElem? h2) l x o (List.mem_of_getElem? h3)
    · rw [r1 u hu] at h1; exact hi (List.getElem?_eq_some_iff.1 h1).1
  have tp : ∀ u, ∃ (z : State) (st : Nat → State) (ρ : Nat → Valuation), Tape (env k d u) (runs' u) z st ρ ∧ (u = t0 → st (W0.runs t0).length = W0.st t0 (W0.runs t0).length) := fun u => by
    by_cases hu : u = t0
    · subst hu; rw [r0]; exact ⟨_, st2, ρ2, T2, fun _ => e2.trans (W0.tape u).last.symm⟩
    · rw [r1 u hu]; exact ⟨_, _, _, W0.tape u, fun he => absurd he hu⟩
  choose zs sts ρs T hT using tp
  obtain ⟨name, n1, n2, n3, n4⟩ := W0.he
  have le : ∀ {e : W0.E} {u : Thread k} {i j : Nat} {y : Ev Loc}, W0.H.ev e = .own u (u, i) j y → i < (W0.runs u).length := fun hy => by
    obtain ⟨n, j, h1, -, h2⟩ := Prog.own_name n3 hy
    cases h1; exact lo h2
  refine ⟨{ runs := runs', E := W0.E, H := W0.H, last := zs, st := sts, ρ := ρs, set := W0.set, tape := T, met := ?_, he := ⟨name, n1, ?_, ?_, n4⟩, ha := W0.ha, back := ?_, units := ?_, whole := .inr hf }, ?_, hT t0 rfl, ?_, r0⟩
  · intro t i k' j l x ins hx q o
    refine (W0.met t i k' j l x ins (new hx) q o).trans ⟨?_, ?_⟩
    · rintro ⟨a, b, c, e, y, g1, g2⟩; exact ⟨a, b, c, e, y, up g1, g2⟩
    · rintro ⟨a, b, c, e, y, g1, g2⟩; exact ⟨a, b, c, e, y, new g1, g2⟩
  · intro e t i k' j hn i' k'' j' fp a hlt hx
    have h3 := n3 e
    rw [hn] at h3
    obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 h3
    have := lo hy
    exact n2 e t i k' j hn i' k'' j' fp a hlt ((oldO t i' k'' j' (by omega)).symm.trans hx)
  · intro e
    have h3 := n3 e
    rw [← h3]
    cases hn : name e with
    | init l => rfl
    | own t i k' j =>
      rw [hn] at h3
      obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 h3
      simp only [Prog.evAt, oldO t i k' j (lo hy)]
    | unit t i u j =>
      rw [hn] at h3
      obtain ⟨rc, hrc, -⟩ := Option.bind_eq_some_iff.1 h3
      simp only [Prog.evAt, old t i (List.getElem?_eq_some_iff.1 hrc).1]
  · intro e t i k' y hy i' k'' j z hlt hx
    have := le hy
    exact W0.back hy hlt ((oldO t i' k'' j (by omega)).symm.trans hx)
  · intro e t n j y hy rc u j' b0 x h1 h2 h3
    have := le hy
    exact W0.units hy ((old t n this).symm.trans h1) h2 ((oldO t n 0 u this).symm.trans h3)
  · change _ < (runs' t0).length
    rw [r0]; simp
  · intro m hm k' j z hx
    exact hp m hm ((oldO t0 m k' j hm).symm.trans hx)

/-- **Where a thread has done all its records, the line that it stands at has a step**, unless it has left. -/
theorem World.goes (R : ∀ W : World k d C, Totals W N) (W : World k d C) (hf : ∀ {e t r j}, W.H.ev e ≠ .own t r j .fail) {t : Thread k} (hp : W.Past t (W.runs t).length) (hl : W.pc t (W.runs t).length < len) :
    ∃ r z, Valid (env k d t) (W.st t (W.runs t).length) r z := by
  by_contra hn
  push Not at hn
  obtain ⟨g, i, hc⟩ : ∃ g i, (env k d t).code[(W.st t (W.runs t).length).pc]? = some (g, i) :=
    ⟨_, _, by rw [W.set.codeEq t, List.getElem?_map, List.getElem?_range hl]; rfl⟩
  obtain ⟨W', w1, w2, w3, w4⟩ := W.more hf (.inr (Fails.error .all hc hn)) (by simp [StepOut.fail]) hp
  have hr := List.getElem?_eq_getElem w1
  have hv : Valid (env k d t) (W'.st t (W.runs t).length) (W'.runs t)[(W.runs t).length] (W'.st t ((W.runs t).length + 1)) := by
    cases hm : (line (W'.pc t (W.runs t).length)).2.mask.isSome with
    | true => exact prem_valid W' hr hm w3 (W'.clean w3)
    | false => exact line_valid w1 w3 (told_all (R W') (fun _ _ hi hp => no_trap hi hp) w1 w3) hm
  rw [w2] at hv
  exact hn _ _ hv
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.goes
