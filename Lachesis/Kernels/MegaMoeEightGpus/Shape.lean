import Kernels.MegaMoeEightGpus.Rounds

/-! # How the record of a meeting looks -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp

variable {e : Env Nat Loc} {ρ : Valuation} {s s' : State} {r : Rec}

theorem core_shape {i : Instr Nat} {x : Nat} {ord : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev Loc))} {so : Option State} {ok : Bool} (h : meetStep e s i x ord told pick rest so ok = some (r, s')) (hf : r.fails = false) :
    r.own = syncEvs e s (i.maskAt e s) x ord told ++ rest := by
  obtain ⟨-, h1, -⟩ := meetStep_read h
  dsimp only at h1
  rw [← h1] at hf ⊢
  cases h2 : MeetOk s told.ins && ok <;> cases so <;> simp only [h2, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, Option.isSome_some] at hf ⊢ <;>
    exact absurd (by simp [StepOut.fail]) (fails_iff.1 hf [.fail] (by simp [StepOut.fail]))

/-- **A meeting that goes well** has the warp's rendezvous, with an issue before it at a load of Tensor Memory, and then the line's own stages. -/
theorem Nx.shape (N : Nx e ρ s r s') {i : Instr Nat} (hl : line s.pc = (none, i)) (hm : i.mask.isSome) (hform : meetForm i = true) (hv : Valid e s r s') (hf : r.fails = false) :
    ∃ pre x ord told rest, r.own = pre ++ syncEvs e s full x ord told ++ rest ∧ (pre = [] ∨ ∃ c, pre = [[.issue c]]) := by
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  have hw := N.whole hl hm
  have fin : ∀ {i' : Instr Nat} {x : Nat} {ord : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev Loc))} {so : Option State} {ok : Bool}, meetStep e s i' x ord told pick rest so ok = some (r, s') → i'.maskAt e s = full → ∃ pre x ord told rest, r.own = pre ++ syncEvs e s full x ord told ++ rest ∧ (pre = [] ∨ ∃ c, pre = [[.issue c]]) :=
    fun h hw => ⟨[], _, _, _, _, hw ▸ core_shape h hf, .inl rfl⟩
  cases i with
  | tcLd sh pk ds t o h0 =>
    simp only [Instr.step, tcIssue, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, -, _, -, ⟨r1, z⟩, h, h2, -⟩ := h
    have hr1 : r1.fails = false := by
      rw [fails_iff] at hf ⊢
      exact fun st hst => hf st (by rw [← h2]; exact List.mem_cons_of_mem _ hst)
    have h3 := core_shape h hr1
    rw [hw] at h3
    exact ⟨[[_]], _, _, _, _, by rw [← h2]; simp only [h3]; rfl, .inr ⟨_, rfl⟩⟩
  | shfl md d p a b c mk =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    iterate 3 obtain ⟨_, -, h⟩ := h
    exact fin h hw
  | barWarp m =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    iterate 2 obtain ⟨_, -, h⟩ := h
    exact fin h hw
  | vote md d a neg mk =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h; exact fin h hw
  | redux o e0 d a mk =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h; exact fin h hw
  | elect d p mk =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    iterate 2 obtain ⟨_, -, h⟩ := h
    exact fin h hw
  | bar b n f =>
    cases f with
    | sync =>
      simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      iterate 4 obtain ⟨_, -, h⟩ := h
      exact fin h hw
    | _ => cases hform
  | cluArrive o =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h; exact fin h hw
  | cluWait =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h; exact fin h hw
  | alloc a n =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    iterate 6 obtain ⟨_, -, h⟩ := h
    obtain ⟨_, -, h⟩ := tcStep_iff h
    exact fin h hw
  | dealloc a n =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    iterate 4 obtain ⟨_, -, h⟩ := h
    obtain ⟨_, -, h⟩ := tcStep_iff h
    exact fin h hw
  | tcWait b => exact fin h hw
  | setmaxnreg =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h; exact fin h hw
  | stmatrix n tr a xs =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    iterate 3 obtain ⟨_, -, h⟩ := h
    split at h <;> exact fin h hw
  | _ => cases hform
/-- **A meeting's record** has the warp's rendezvous, with an issue before it at a load of Tensor Memory, and then what the line does; or the meeting alone and a failure. -/
theorem Nx.shape_any (N : Nx e ρ s r s') {i : Instr Nat} (hl : line s.pc = (none, i)) (hm : i.mask.isSome) (hform : meetForm i = true) (hv : Valid e s r s') :
    ∃ pre x ord told rest, (r.own = pre ++ syncEvs e s full x ord told ++ rest ∨ r.own = pre ++ [[meetEv e s full x told.ins], [.fail]]) ∧ (pre = [] ∨ ∃ c, pre = [[.issue c]]) := by
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  have hw := N.whole hl hm
  have fin : ∀ {i' : Instr Nat} {x : Nat} {ord : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev Loc))} {so : Option State} {ok : Bool}, meetStep e s i' x ord told pick rest so ok = some (r, s') → i'.maskAt e s = full → ∃ pre x ord told rest, (r.own = pre ++ syncEvs e s full x ord told ++ rest ∨ r.own = pre ++ [[meetEv e s full x told.ins], [.fail]]) ∧ (pre = [] ∨ ∃ c, pre = [[.issue c]]) :=
    fun h hw => by
      rcases meet_two h with ⟨l2, -, h⟩ | h <;> rw [hw] at h
      · exact ⟨[], _, _, _, _, .inl h, .inl rfl⟩
      · exact ⟨[], _, false, _, [], .inr h, .inl rfl⟩
  cases i with
  | tcLd sh pk ds t o h0 =>
    simp only [Instr.step, tcIssue, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, -, _, -, ⟨r1, z⟩, h, h2, -⟩ := h
    rcases meet_two h with ⟨l2, -, h3⟩ | h3 <;> rw [hw] at h3
    · exact ⟨[[_]], _, _, _, _, .inl (by rw [← h2]; simp only [h3]; rfl), .inr ⟨_, rfl⟩⟩
    · exact ⟨[[_]], _, false, _, [], .inr (by rw [← h2]; simp only [h3]; rfl), .inr ⟨_, rfl⟩⟩
  | shfl md d p a b c mk =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    iterate 3 obtain ⟨_, -, h⟩ := h
    exact fin h hw
  | barWarp m =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    iterate 2 obtain ⟨_, -, h⟩ := h
    exact fin h hw
  | vote md d a neg mk =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h; exact fin h hw
  | redux o e0 d a mk =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h; exact fin h hw
  | elect d p mk =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    iterate 2 obtain ⟨_, -, h⟩ := h
    exact fin h hw
  | bar b n f =>
    cases f with
    | sync =>
      simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      iterate 4 obtain ⟨_, -, h⟩ := h
      exact fin h hw
    | _ => cases hform
  | cluArrive o =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h; exact fin h hw
  | cluWait =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h; exact fin h hw
  | alloc a n =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    iterate 6 obtain ⟨_, -, h⟩ := h
    obtain ⟨_, -, h⟩ := tcStep_iff h
    exact fin h hw
  | dealloc a n =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    iterate 4 obtain ⟨_, -, h⟩ := h
    obtain ⟨_, -, h⟩ := tcStep_iff h
    exact fin h hw
  | tcWait b => exact fin h hw
  | setmaxnreg =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h; exact fin h hw
  | stmatrix n tr a xs =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    iterate 3 obtain ⟨_, -, h⟩ := h
    split at h <;> exact fin h hw
  | _ => cases hform
end Lachesis.MegaMoeEightGpus
