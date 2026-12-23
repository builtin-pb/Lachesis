import Proofs.Kit.Barriers.Description
import Proofs.Kit.Barriers.Access.Data

/-! # Parameter bytes need no access table -/

namespace Lachesis.Flow.Barriers

open Front Warp Prog Exec.Protocol

variable {Q E : Type} [DecidableEq Q] {ℓ : KLaunch} {d : KDecoded} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {s s' : State} {r : StepOut Loc} {z : Instr Nat} {l : Loc}

private def hide (e : Env Nat Loc) := { e with locate := fun w =>
  match w with
  | .sp .param => fun _ _ => none
  | _ => e.locate w }

private theorem away (single : d.paired = false) (hn : (d.V.vars.map (·.name)).Nodup) (hp : d.V.spaceOf l = .param)
    (ht : Took ((ℓ.prog d).env t) s z r s')
    (same : ∀ x, Instr.step (hide ((ℓ.prog d).env t)) s z x = Instr.step ((ℓ.prog d).env t) s z x) :
    Misses r l := by
  obtain ⟨x,h⟩ := ht
  have hf := instr_fp (env := hide ((ℓ.prog d).env t)) ((same x).trans h)
  have miss : ∀ wr, ¬Warp.Placed (hide ((ℓ.prog d).env t)) z wr l := by
    rintro wr (⟨w,k,a,hit,_⟩|⟨_,he⟩|⟨_,he⟩|he|he|⟨_,peer,_⟩)
    rotate_right
    · cases peer.symm.trans (env_pair single t)
    · by_cases p : w = .sp .param
      · subst w; cases hit
      refine (locate_np (ℓ := ℓ) (d := d) t (w := w) (al := k) (n := a) ?_).2 hn p hp
      cases w with
      | sp sp => cases sp <;> first | exact hit | contradiction
      | _ => exact hit
    · rw [he] at hp; cases hp
    · rw [he] at hp; cases hp
    · obtain rfl : l = .alloc t.1 := (Option.some.inj he).symm; cases hp
    obtain rfl : l = .wg t.1 (t.2.val/128) := (Option.some.inj he).symm; cases hp
  constructor
  · intro k j a ha hl
    obtain ⟨_,_,_,_,_,_,he,_⟩ := hf.meetAt miss ha hl
    rw [←he] at hp
    cases hp
  intro i j a ha hl
  obtain ⟨us,hs,hy⟩ := bind_getElem_mem ha
  exact miss _ (hf.1 _ (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hy) _ hl)

private def Load (r : StepOut Loc) := ∀ xs ∈ r.own, ∀ a : Access Loc Empty .thread,
  .acc a ∈ xs → ∃ v, a.op = .read .weak .ret v

private theorem issued {e : Env Nat Loc} (ht : Took e s z r s')
    (unit : z matches .cpBulk .. | .commit .. | .tryCancel .. | .mma ..) : Load r := by
  obtain ⟨_,h⟩ := ht
  cases z <;> try contradiction
  all_goals
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at h
    cases_type* And Exists
    subst_vars
    simp [Load]

set_option maxHeartbeats 700000 in
private theorem which {u} (single : d.paired = false) (hn : (d.V.vars.map (·.name)).Nodup) (hp : d.V.spaceOf l = .param)
    (ht : Took ((ℓ.prog d).env t) s z r s') (hz : uses z = some u) (ok : writesParam z = false) :
    Load r ∨ Misses r l := by
  unfold uses at hz
  split at hz
  case' h_10 =>
    obtain ⟨p,he,-⟩ := Option.bind_eq_some_iff.mp hz
    fun_cases port z <;> simp only [port] at he
    all_goals try split at he
    all_goals cases he
    · obtain ⟨_,h⟩ := ht
      simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨_,_,_,_,_,_,rfl,_⟩ := h
      left
      simp [Load]
      all_goals intros; subst_vars; exact ⟨_,rfl⟩
    · cases ‹Space› <;> first | exact .inr (away single hn hp ht (fun _ => rfl)) | simp [writesParam] at ok
  case' h_4 fld => cases fld
  all_goals first
    | exact .inl (issued ht rfl)
    | exact .inr (away single hn hp ht (fun _ => rfl))

variable {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {g : Schedule Q LocalWord Nat} {desc : Description Q}

theorem Description.Evidence.arguments (ready : desc.Evidence d g) (unpaired : d.paired = false)
    (admitLaunch : ℓ.Admits d) (hn : (d.V.vars.map (·.name)).Nodup)
    (hw : d.body.all (fun gi => !writesParam gi.2)) (hr : (ℓ.prog d).Runs runs)
    (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted) (hp : d.V.spaceOf l = .param) :
    G.Protected l ((ℓ.prog d).Complete runs) := by
  have access {t} {n : Nat} {r} (atN : (runs t)[n]? = some r) : Load r ∨ Misses r l := by
    obtain ⟨s,_,hv⟩ := valid_at (hr.1 t).choose_spec atN
    obtain ⟨_,guard,z,hz,_⟩ := Warp.stepFacts hv
    have mem : (guard,z) ∈ d.body := List.mem_of_getElem? hz
    obtain ⟨_,hu⟩ := ready.supports mem
    unfold Valid at hv
    rw [hz] at hv
    rcases post_of_step hv with ⟨_,step⟩|⟨_,rfl,_⟩
    · exact which unpaired hn hp step hu (by simpa using List.all_eq_true.mp hw _ mem)
    left; simp [Load]
  refine he.read_only ha (ready.coherent hr he) ?_ ?_ ?_
  · cases l with
    | byte v tag b =>
      rcases tag with _|⟨_,_|_⟩ <;> try contradiction
      simp only [Vars.spaceOf] at hp
      split at hp <;> try contradiction
      rename_i mem
      obtain ⟨x,hx,test⟩ := List.any_eq_true.mp mem
      obtain ⟨rfl,mode⟩ := (by simpa using test : x.name = v ∧ x.space = .param)
      obtain ⟨n,_,eq⟩ := param_init admitLaunch (List.mem_filter.mpr ⟨hx,by simp [mode]⟩) b
      exact ⟨n,eq⟩
    | _ => contradiction
  · rw [he.space]
    change ¬(d.V.spaceOf l = .shared ∨ d.V.spaceOf l = .tmem)
    simp [hp]
  intro e ni hit
  obtain ⟨_,_,_,named,_⟩ := he.upTo
  cases ev : G.ev e with
  | init => exact (ni ⟨_,_,ev⟩).elim
  | own t rec k a =>
    obtain ⟨_,_,_,_,on⟩ := own_name named ev
    obtain ⟨_,atN,slot⟩ := Option.bind_eq_some_iff.mp on
    cases a with
    | acc ac =>
      rcases access atN with read|miss
      · obtain ⟨xs,hx,ha⟩ := Option.bind_eq_some_iff.mp slot
        obtain ⟨fp,op⟩ := ac
        obtain ⟨y,eq⟩ := read _ (List.mem_of_getElem? hx) _ (List.mem_of_getElem? ha)
        cases eq
        exact ⟨.read ev,by simp [Exec.Writes,Exec.acc?,ev,Op.mapR,Op.writes]⟩
      exact (miss.1 slot (by simpa [Exec.In,Exec.fp,ev,Ev.fp] using hit)).elim
    | meet m o ins =>
      obtain ⟨_,_,hv⟩ := valid_at (hr.1 t).choose_spec atN
      obtain ⟨_,_,_,_,step⟩ := Warp.stepFacts hv
      have place := (step.meet m o ins ⟨_,_,slot⟩).2.2.1
      simp only [Exec.In,Exec.fp,ev,Ev.fp,List.mem_singleton] at hit
      rw [hit,place] at hp
      cases hp
    | _ => simp [Exec.In,Exec.fp,ev,Ev.fp] at hit
  | unit i a =>
    obtain ⟨t,_,_,_,_,⟨fp,op⟩,_,atN,slot,_,eq⟩ := unit_name named ev
    obtain ⟨xs,hx,h⟩ := Option.bind_eq_some_iff.mp slot
    obtain ⟨_,_,hv⟩ := valid_at (hr.1 t).choose_spec atN
    have hl : l ∈ fp := by simpa [Exec.In,Exec.fp,ev,(Access.mk.inj eq).1] using hit
    have nowrite : op.writes ≠ true := fun writes =>
      (step_writes hn hw hv).2 xs (List.mem_of_getElem? hx) _ (List.mem_of_getElem? h) writes l hl hp
    have kind := (Payloads.valid unpaired hv (fun mem => ready.supports mem)).2
      xs (List.mem_of_getElem? hx) _ (List.mem_of_getElem? h)
    cases op with
    | read mode use _ =>
      cases use
      obtain rfl : mode = .weak := kind.1
      rw [Access.mapR_read eq] at ev
      refine ⟨.unit_read ev fun a ho => ?_,by simp [Exec.Writes,Exec.acc?,ev,Op.writes]⟩
      obtain ⟨_,_,loc⟩ := (kind.2 a false ho).2 l hl
      exact (locate_np t loc).2 hn nofun hp
    | _ => exact (nowrite rfl).elim

end Lachesis.Flow.Barriers
