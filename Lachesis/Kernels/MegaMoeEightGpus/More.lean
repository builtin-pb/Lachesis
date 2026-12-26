import Kernels.MegaMoeEightGpus.FineT
import Kernels.MegaMoeEightGpus.Follow

/-! # A thread that has done all its records goes on, or is at the end

`World.more` gives a thread of a world one record more, of which nothing has happened. What is proved of all worlds holds of the longer one; so the line that a thread stands at has a step (`World.goes`). -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls}

/-- **The same execution, and one record more of one thread.** -/
theorem World.more (W0 : World k C) (hf : ∀ {e t r j}, W0.H.ev e ≠ .own t r j .fail) {t0 : Thread k} {z : State} {r : Rec} (hv : Next (env k t0) (W0.last t0) r z) (hm : ∀ st ∈ r.own, ∀ l x o, Ev.meet l x o ∉ st) (hp : W0.Past t0 (W0.runs t0).length) :
    ∃ W : World k C, (W0.runs t0).length < (W.runs t0).length ∧ W.st t0 (W0.runs t0).length = W0.last t0 ∧ W.Past t0 (W0.runs t0).length := by
  classical
  obtain ⟨st2, ρ2, T2, e2⟩ := (W0.tape t0).snoc (W0.set.text t0) (W0.set.win_lt t0) hv
  obtain ⟨runs', hruns⟩ : ∃ runs' : k.Th → List Rec, runs' = fun u => if u = k.th t0 then W0.X.all u ++ [r] else W0.X.all u := ⟨_, rfl⟩
  have r0 : runs' t0 = W0.X.all t0 ++ [r] := by rw [hruns]; exact ite_eq_left rfl
  have r1 : ∀ u, u ≠ k.th t0 → runs' u = W0.X.all u := fun u hu => by rw [hruns]; exact ite_eq_right hu
  have old : ∀ (u : k.Th) (i : Nat), i < (W0.X.all u).length → (runs' u)[i]? = (W0.X.all u)[i]? := fun u i hi => by
    by_cases hu : u = k.th t0
    · subst hu; rw [r0, List.getElem?_append_left hi]
    · rw [r1 u hu]
  have oldO : ∀ (u : k.Th) (i k' j : Nat), i < (W0.X.all u).length → ownAt runs' u i k' j = ownAt W0.X.all u i k' j := fun u i k' j hi => by simp only [ownAt, old u i hi]
  have lo : ∀ {u : k.Th} {i k' j : Nat} {x : Ev Loc}, ownAt W0.X.all u i k' j = some x → i < (W0.X.all u).length := fun hx => by
    simp only [ownAt, Option.bind_eq_some_iff] at hx
    obtain ⟨_, hx, -⟩ := hx; exact (List.getElem?_eq_some_iff.1 hx).1
  have up : ∀ {u : k.Th} {i k' j : Nat} {x : Ev Loc}, ownAt W0.X.all u i k' j = some x → ownAt runs' u i k' j = some x := fun hx => (oldO _ _ _ _ (lo hx)).trans hx
  have new : ∀ {u : k.Th} {i k' j : Nat} {l : Loc} {x : Offer} {o : Offers}, ownAt runs' u i k' j = some (.meet l x o) → ownAt W0.X.all u i k' j = some (.meet l x o) := by
    intro u i k' j l x o hx
    by_cases hi : i < (W0.X.all u).length
    · rwa [oldO _ _ _ _ hi] at hx
    exfalso
    simp only [ownAt, Option.bind_eq_some_iff] at hx
    obtain ⟨rc, h1, st, h2, h3⟩ := hx
    by_cases hu : u = k.th t0
    · subst hu
      rw [r0] at h1
      have hl := (List.getElem?_eq_some_iff.1 h1).1
      simp only [List.length_append, List.length_singleton] at hl
      obtain rfl : i = (W0.X.all t0).length := le_antisymm (Nat.le_of_lt_succ hl) (Nat.le_of_not_lt hi)
      rw [List.getElem?_append_right le_rfl, Nat.sub_self] at h1
      cases h1
      exact hm st (List.mem_of_getElem? h2) l x o (List.mem_of_getElem? h3)
    · rw [r1 u hu] at h1; exact hi (List.getElem?_eq_some_iff.1 h1).1
  have issues : ∀ u, ∃ z, Issues (k.prog.env u) (k.prog.env u).start (runs' u) z := fun u => by
    by_cases hu : u = k.th t0
    · subst hu; rw [r0]; refine ⟨z, ?_⟩; have h := T2.run le_rfl; rw [List.take_length, T2.last] at h; exact h
    · rw [r1 u hu]; exact W0.X.issues u
  have tp : ∀ u : Thread k, ∃ (z : State) (st : Nat → State) (ρ : Nat → Valuation), Tape (env k u) (runs' u) z st ρ ∧ (u = t0 → st (W0.X.all t0).length = W0.last t0) := fun u => by
    by_cases hu : u = t0
    · subst hu; rw [r0]; exact ⟨_, st2, ρ2, T2, fun _ => e2⟩
    · rw [r1 u fun h => hu (eq_of_heq (Sigma.mk.inj h).2)]; exact ⟨_, _, _, W0.tape u, fun he => absurd he hu⟩
  choose zs sts ρs T hT using tp
  obtain ⟨name, n1, n2, n3, n4⟩ := W0.X.he
  have le : ∀ {e : W0.E} {u : k.Th} {i j : Nat} {y : Ev Loc}, W0.H.ev e = .own u (u, i) j y → i < (W0.X.all u).length := fun hy => by
    obtain ⟨n, j, h1, -, h2⟩ := Prog.own_name n3 hy
    cases h1; exact lo h2
  let X : Run k.S C :=
    { all := runs', E := W0.E, H := W0.H, hosted := W0.X.hosted, issues, ha := W0.X.ha, inits := W0.X.inits, whole := .inr hf
      met := fun t i k' j l x ins hx q o => (W0.X.met t i k' j l x ins (new hx) q o).trans ⟨fun ⟨a, b, c, e, y, g1, g2⟩ => ⟨a, b, c, e, y, up g1, g2⟩, fun ⟨a, b, c, e, y, g1, g2⟩ => ⟨a, b, c, e, y, new g1, g2⟩⟩
      he := ⟨name, n1, fun e t i k' j hn i' k'' j' fp a hlt hx => by
          have h3 := n3 e
          rw [hn] at h3
          obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 h3
          have := lo hy
          exact n2 e t i k' j hn i' k'' j' fp a hlt ((oldO t i' k'' j' (by omega)).symm.trans hx), fun e => by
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
            simp only [Prog.evAt, old t i (List.getElem?_eq_some_iff.1 hrc).1], n4⟩
      back := fun {e t i k' y} hy {i' k'' j z} hlt hx => by
        have := le hy
        exact W0.X.back hy hlt ((oldO t i' k'' j (by omega)).symm.trans hx)
      units := fun {e t n j y} hy {rc u j' b0 x} h1 h2 h3 => by
        have := le hy
        exact W0.X.units hy ((old t n this).symm.trans h1) h2 ((oldO t n 0 u this).symm.trans h3) }
  refine ⟨⟨X, W0.set, zs, sts, ρs, T⟩, ?_, hT t0 rfl, ?_⟩
  · change _ < (runs' t0).length
    rw [r0, List.length_append]; exact Nat.lt_succ_self _
  · intro m hm k' j z hx
    exact hp m hm ((oldO t0 m k' j hm).symm.trans hx)

/-- **Where a thread has done all its records, the line that it stands at has a step**, unless it is behind the text. -/
theorem World.goes (T : ∀ W : World k C, Sums W) (N : ∀ W : World k C, Counted W.X) (W : World k C) (hf : ∀ {e t r j}, W.H.ev e ≠ .own t r j .fail) (t : Thread k) (hp : W.Past t (W.runs t).length) (hl : W.pc t (W.runs t).length ≠ (env k t).code.length) :
    ∃ r z, Valid (env k t) (W.last t) r z := by
  have e : W.st t (W.runs t).length = W.last t := (W.tape t).last
  have hi : (W.last t).pc < (env k t).code.length := e ▸ (((W.way t).inv le_rfl).1.resolve_left hl).1
  by_contra hn
  push Not at hn
  obtain ⟨W', w1, w2, w3⟩ := W.more hf (.inr (.error .all (List.getElem?_eq_getElem hi) hn)) (by simp [StepOut.fail]) hp
  have hr := List.getElem?_eq_getElem w1
  have hv : Valid (env k t) (W'.st t (W.runs t).length) (W'.runs t)[(W.runs t).length] (W'.st t ((W.runs t).length + 1)) := by
    cases hm : (line (W'.pc t (W.runs t).length)).2.mask.isSome with
    | true => exact prem_valid W' hr hm w3 (W'.clean w3)
    | false => exact line_valid w1 w3 (told_all (T W') (N W') t _ w1 w3) hm
  rw [w2] at hv
  exact hn _ _ hv
end Lachesis.MegaMoeEightGpus
