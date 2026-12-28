import Proofs.Kit.StepFacts

/-! # Who lets a later launch start early

Only `griddepcontrol.launch_dependents` does. -/

namespace Lachesis.MegaMhc

variable {R L : Type} [DecidableEq R]

@[simp] def _root_.Lachesis.Ev.calls {L : Type} : Ev L → Bool
  | .launchDependents _ => true
  | _ => false
/-- A record that lets none start. -/
def _root_.Lachesis.StepOut.Mute {L : Type} (r : StepOut L) : Prop := ∀ st ∈ r.own, ∀ e ∈ st, e.calls = false

theorem _root_.Lachesis.StepOut.Mute.fail {r : StepOut L} (h : r.Mute) : r.fail.Mute := by
  intro st hst
  rcases List.mem_append.1 hst with hst | hst
  · exact h st hst
  · simp_all

/-- A rendezvous whose own stages let none start lets none. -/
theorem meetStep_mute {env : Env R L} {s : TState R} {i : Instr R} {x : Nat} {ord : Bool} {told : Told} {pick : Pick}
    {rest : List (List (Ev L))} {t : Option (TState R)} {ok : Bool} {r : StepOut L} {s' : TState R}
    (hr : ∀ st ∈ rest, ∀ e ∈ st, e.calls = false) (h : meetStep env s i x ord told pick rest t ok = some (r, s')) :
    r.Mute := by
  obtain ⟨-, rfl, -⟩ := meetStep_read h
  have base : (if (MeetOk s told.ins && ok) = true then ⟨syncEvs env s (i.maskAt env s) x ord told ++ rest, []⟩
      else ⟨[[meetEv env s (i.maskAt env s) x told.ins]], []⟩ : StepOut L).Mute := by
    split
    · intro st hst
      rcases List.mem_append.1 hst with hst | hst
      · simp only [syncEvs, List.mem_cons, List.not_mem_nil, or_false] at hst
        rcases hst with rfl | rfl <;> simp [meetEv]
      · exact hr st hst
    · simp [StepOut.Mute, meetEv]
  have either : ∀ (b : Bool) (q : StepOut L), q.Mute → (if b then q else q.fail).Mute := by
    rintro (_ | _) q hq <;> [exact hq.fail; exact hq]
  exact either _ _ base

/-- So an allocator instruction's step (`tcStep`). -/
theorem tcStep_mute {env : Env R L} {s : TState R} {i : Instr R} {x : Nat} {told : Told} {pick : Pick}
    {rest : Unit → Option (List (List (Ev L)))} {after : List (List (Ev L))} {r : StepOut L} {s' : TState R}
    (hr : ∀ l, rest () = some l → ∀ st ∈ l, ∀ e ∈ st, e.calls = false)
    (ha : ∀ st ∈ after, ∀ e ∈ st, e.calls = false)
    (h : tcStep env s i x told pick rest after = some (r, s')) : r.Mute := by
  unfold tcStep at h
  dsimp only at h
  split at h
  · cases hre : rest () with
    | none => simp [hre] at h
    | some l =>
      rw [hre] at h
      refine meetStep_mute ?_ h
      intro st hst
      rcases List.mem_append.1 hst with hst | hst
      · exact hr l hre st hst
      · exact ha st hst
  · refine meetStep_mute ?_ h
    intro st hst
    exact ha st (by simpa using hst)

set_option maxHeartbeats 1000000 in
/-- **No step of another instruction lets one start**, arm by arm as in `Instr.step_common`. -/
theorem step_mute {env : Env R L} {s : TState R} {told : Told} {pick : Pick} {i : Instr R} {r : StepOut L}
    {s' : TState R} (hi : i ≠ .launchDependents) (h : Instr.step env s told pick i = some (r, s')) :
    r.Mute := by
  cases i
  case launchDependents => exact absurd rfl hi
  case activemask =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨_, -, rfl, -⟩ := h
    simp [Ev.calls, StepOut.Mute]
  case trap => simp [Instr.step] at h
  case mmaSync =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    cases_type* Exists And
    refine meetStep_mute ?_ (by assumption)
    simp
  case bar f =>
    cases f <;> simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.bind_some] at h <;> cases_type* Exists And <;> refine meetStep_mute ?_ (by assumption) <;> simp [barEvs]
  case alloc =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    cases_type* Exists And
    refine tcStep_mute (fun l hl => ?_) ?_ (by assumption)
    · split at hl <;> simp [Option.bind_eq_some_iff] at hl <;> (try cases_type* And Exists) <;> (try subst_vars) <;>
        simp <;> (try split) <;> (try simp) <;> intro st hst x hx <;> cases_type* Or Exists And <;> subst_vars <;> simp at hx <;> simp [hx]
    · simp
  case dealloc =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    cases_type* Exists And
    refine tcStep_mute (fun l hl => ?_) ?_ (by assumption)
    · simp [Option.bind_eq_some_iff] at hl
      (try cases_type* And Exists) <;> (try subst_vars) <;> simp
    · intro st hst; obtain rfl := Env.mem_peerWait hst; simp
  case relinquish =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    cases_type* Exists And
    refine tcStep_mute (fun l hl => ?_) ?_ (by assumption)
    · cases hl; simp
    · intro st hst; obtain rfl := Env.mem_peerWait hst; simp
  case cpAsync =>
    simp [Instr.step, Option.bind_eq_some_iff] at h
    cases_type* And Exists
    (try split_ifs at *) <;> (try simp [Option.bind_eq_some_iff] at *) <;> (try cases_type* And Exists) <;>
      (try subst_vars) <;> simp [Ev.calls, StepOut.Mute]
  case multimem => obtain ⟨-, ⟨_, rfl, -⟩, -⟩ := multimem_read h; simp [StepOut.Mute]
  case cpBulk mb _ _ =>
    obtain ⟨rest, ho, hf⟩ := (cpBulk_own h).1
    intro st hst
    rw [ho] at hst
    rcases List.mem_cons.1 hst with rfl | hst
    · cases mb <;> simp
    · simp [hf st hst]
  case brx =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, -, rfl, -⟩ := h
    split <;> simp [StepOut.Mute, StepOut.fail]
  case cpFenceProxy =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨_, -, _, -, ⟨_, _⟩, hm, h⟩ := h
    have hn := meetStep_mute (by simp) hm
    split at h <;> simp [Option.bind_eq_some_iff] at h <;> (try cases_type* Exists And) <;> subst_vars <;>
      simpa [Ev.calls, StepOut.Mute, or_imp, forall_and] using hn
  case cpArrive inc _ =>
    cases inc <;> simp [Instr.step, Option.bind_eq_some_iff] at h <;> (try cases_type* And Exists) <;>
      (try subst_vars) <;> simp [Ev.calls, StepOut.Mute]
  case clcQuery _ _ _ fld =>
    cases fld <;> simp [Instr.step, Option.bind_eq_some_iff] at h <;> (try split_ifs at *) <;>
      (try simp at *) <;> (try cases_type* And Exists) <;> (try subst_vars) <;> simp [Ev.calls, StepOut.Mute]
  all_goals
    simp [Instr.step, loadStep, meetStep, meetEv, barEvs, tcStep, tcIssue, Instr.mask, full, Option.bind_eq_some_iff] at h
    (try cases_type* And Exists) <;> (try split_ifs at *) <;> (try simp only [Prod.mk.injEq] at *) <;>
      (try cases_type* And Exists) <;> (try subst_vars)
  all_goals (try split) <;> simp [Mma.issue, Ev.calls, StepOut.Mute, StepOut.fail, syncEvs, meetEv, barEvs]


end Lachesis.MegaMhc
