import Proofs.Kit.Warp.Participants

/-! A meeting fault requires either a conflicting deallocation address or a rendezvous
wait missing one of its suppliers, the latter impossible if the wait is done. -/

namespace Lachesis.Warp

open Lachesis.Front

variable {d : KDecoded} {ℓ : KLaunch} {C : Cert} {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}

/-- For a fault it is enough to compare the offers at its own record.
The warp's other visits need no agreement past the relevant stop. -/
theorem fault_cases (hw : ℓ.nthreads % 32 = 0) (hr : (ℓ.prog d).Runs runs)
    (regular : ∀ {p g z}, d.body[p]? = some (g,z) → z.mask.isSome → C.line true d.body.length p g z)
    {t : Fin ℓ.nctas × Fin ℓ.nthreads} {n : Nat} {r : StepOut Loc} {s0 s1 : TState Reg}
    (same : ∀ {k j l o ins t' n' k' j' o' ins'},
      ownAt runs t n k j = some (.meet l o ins) → ownAt runs t' n' k' j' = some (.meet l o' ins') →
      o.site = o'.site ∧ (Checked d.body o.site = true →
        (∀ g a z, d.body[o.site]? = some (g, .dealloc a z) →
          (Nat.unpair o.arg).2 = (Nat.unpair o'.arg).2) → o.arg = o'.arg))
    (hri : (runs t)[n]? = some r) (hv : Valid ((ℓ.prog d).env t) s0 r s1) (hf : s1.fault = true) :
    ∃ k j x ins, ownAt runs t n k j = some (.meet (.meet t.1 (t.2 / 32) s0.meets) ⟨s0.pc, x⟩ ins) ∧
      ((∃ g a z t' n' k' j' o' ins', d.body[s0.pc]? = some (g, .dealloc a z) ∧
        ownAt runs t' n' k' j' = some (.meet (.meet t.1 (t.2 / 32) s0.meets) o' ins') ∧
        (Nat.unpair x).2 ≠ (Nat.unpair o'.arg).2) ∨
      ∃ k' j' sem v q, ownAt runs t n k' j' = some
        (.acc ⟨[.meet t.1 (t.2 / 32) s0.meets], .read sem (.wait (.reached 32)) v⟩) ∧ ins q = none ∧
        ∃ g z, d.body[s0.pc]? = some (g,z) ∧ needsLane z) := by
  obtain ⟨g, ii, x, ins, hcode, hmask, ⟨k, j, hm⟩, -, hfail⟩ := step_fault hv hf
  have hown : ownAt runs t n k j = some (.meet (((ℓ.prog d).env t).meet s0.meets) ⟨s0.pc, x⟩ ins) := by
    simpa [ownAt, hri] using hm
  refine ⟨k, j, x, ins, hown, ?_⟩
  apply or_iff_not_imp_left.2
  intro hfree
  obtain ⟨hsite, hargs⟩ := offers_of_same hr hown (fun h => same hown h) (fun g a z hc t' n' k' j' o' ins' h' =>
    Classical.byContradiction fun h => hfree ⟨g, a, z, t', n', k', j', o', ins', hc, h', h⟩)
  rw [env_code] at hcode
  have hline := regular hcode hmask
  rcases hfail with hf1 | ⟨hck, hf2⟩ | ⟨tr, ds, a, rfl⟩ | ⟨_, tr, a, xs, rfl⟩ | ⟨⟨hl,q,hq⟩, k', j', sem, v, hwt⟩
  · have h1 : MeetOk s0 ins = true := hsite
    rw [hf1] at h1
    cases h1
  · have h2 : ArgOk x ins = true := hargs (by simp [Checked, hcode, hck])
    rw [hf2] at h2
    cases h2
  all_goals try (obtain ⟨m, hm'⟩ := Option.isSome_iff_exists.1 hmask
                 simp only [Cert.line, hm', Cert.argU, Option.all_some, Option.isNone_some] at hline
                 split at hline <;> simp at hline)
  rw [peers hw, env_meet] at hwt
  exact ⟨k', j', sem, v, q, by simpa [ownAt, hri] using hwt, hq, g, ii, hcode, hl⟩

theorem no_fault_step (hc : C.ok true true d.body d.sregs = true) (hb : Blk ℓ)
    (hw : ℓ.nthreads % 32 = 0) (hr : (ℓ.prog d).Runs runs) (hP : Inputs ℓ d runs)
    (hx : (ℓ.prog d).Executes runs G) (ha : G.Admitted) (hd : FreeAgrees ℓ d runs)
    {t : Fin ℓ.nctas × Fin ℓ.nthreads} {n : Nat} {r : StepOut Loc} {s0 s1 : TState Reg}
    (hri : (runs t)[n]? = some r) (hv : Valid ((ℓ.prog d).env t) s0 r s1) : s1.fault = false := by
  by_contra hf
  obtain ⟨k, j, x, ins, hm, he⟩ := fault_cases (C := C) hw hr (fun line _ => line_of_ok hc line)
    (fun h h' => meet_sites hc hb hr hP h h') hri hv (by simpa using hf)
  rcases he with ⟨g, a, z, t', n', k', j', o', ins', hcode, h', hne⟩ | ⟨k', j', sem, v, q, hwt, hq,_⟩
  · exact hne (hd t n k j t' n' k' j' _ _ _ _ _ _ _ _ hm h' hcode)
  · obtain ⟨b, hb⟩ := hx.own_event hwt
    have := instance_full hw hr.later hr.2.1 hx.upTo (covered hx) ha hm hb q
    simp [hq] at this

theorem no_fault (hc : C.ok true true d.body d.sregs = true) (hb : Blk ℓ)
    (hw : ℓ.nthreads % 32 = 0) (hr : (ℓ.prog d).Runs runs) (hP : Inputs ℓ d runs)
    (hx : (ℓ.prog d).Executes runs G) (ha : G.Admitted) (hd : FreeAgrees ℓ d runs)
    {t : Fin ℓ.nctas × Fin ℓ.nthreads} {s : TState Reg}
    (hs : Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s) : s.fault = false := by
  have go {rs : List (StepOut Loc)} {s0 : TState Reg} (h : Run ((ℓ.prog d).env t) s0 rs s)
      (he : ∀ r ∈ rs, r ∈ runs t) (hf : s0.fault = false) : s.fault = false := by
    induction rs generalizing s0 with
    | nil => subst h; exact hf
    | cons r rs ih =>
      obtain ⟨s', hv, h⟩ := h
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 (he r (by simp))
      exact ih h (fun r hr => he r (List.mem_cons_of_mem _ hr)) (no_fault_step hc hb hw hr hP hx ha hd hn hv)
  exact go hs (fun _ h => h) rfl

end Lachesis.Warp
