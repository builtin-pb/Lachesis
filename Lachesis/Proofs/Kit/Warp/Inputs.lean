import Proofs.Kit.Warp.Sites
import Proofs.Kit.Shape

/-!
# Parameter loads before the first possible wait

Stalls need admission only for the events done. If the code puts its parameter loads in a
prefix with no waits, every parameter load in a stall belongs to that restriction. Other
operands, including the address of a deallocation, need separate proofs.
-/

namespace Lachesis.Warp

open Lachesis.Front

private def early : Instr Reg → Bool
  | .alu .. | .ld .. => true
  | _ => false

/-- All parameter loads are in an initial segment that cannot wait. The code after it has
no successor returning to that segment. -/
def earlyInputs (n : Nat) (code : List (Guard Reg × Instr Reg)) : Bool :=
  n ≤ code.length && code.zipIdx.all fun ((g, i), p) =>
    if p < n then early i
    else match i with
      | .ld _ (.sp .param) .. => false
      | _ => (succs p g i).all (n ≤ ·)

private def NoWait (r : StepOut Loc) : Prop :=
  ∀ st ∈ r.own, ∀ a, Ev.acc a ∈ st → a.op.blocks = false

private theorem early_step {env : Env Reg Loc} {s s' : TState Reg} {r : StepOut Loc}
    {g : Guard Reg} {i : Instr Reg} (hc : env.code[s.pc]? = some (g, i)) (he : early i)
    (hv : Valid env s r s') : NoWait r := by
  intro st hst a ha
  unfold Valid at hv
  rw [hc] at hv
  rcases post_of_step hv with ⟨-, _, _, hs⟩ | ⟨-, rfl, -⟩
  swap
  · simp at hst
  cases i <;> try cases he
  all_goals
    simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hs
    cases_type* And Exists
    subst_vars
    simp at hst
  subst st
  obtain ⟨⟨l, x⟩, -, heq⟩ := List.mem_map.1 ha
  cases heq
  rfl

private theorem before_early {n : Nat} {env : Env Reg Loc} (h : earlyInputs n env.code)
    {rs : List (StepOut Loc)} {s sf : TState Reg} (hr : Run env s rs sf) (ok : ∀ r ∈ rs, r.fails = false) (hp : sf.pc < n) :
    s.pc < n ∧ ∀ r ∈ rs, NoWait r := by
  induction rs generalizing s with
  | nil => subst hr; exact ⟨hp, by simp⟩
  | cons r rs ih =>
    obtain ⟨s', hv, hr⟩ := hr
    obtain ⟨hp', hN⟩ := ih hr fun r hr => ok r (.tail _ hr)
    obtain ⟨g, i, hc, hF⟩ := stepFacts hv
    simp only [earlyInputs, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    have hi := h.2 ((g, i), s.pc) (List.mk_mem_zipIdx_iff_getElem?.2 hc)
    by_cases hp0 : s.pc < n
    · simp only [hp0, ite_true] at hi
      refine ⟨hp0, fun r' hr' => ?_⟩
      rcases List.mem_cons.1 hr' with rfl | hr'
      · exact early_step hc hi hv
      · exact hN r' hr'
    simp only [hp0, ite_false] at hi
    have hsucc : (succs s.pc g i).all (n ≤ ·) = true := by
      split at hi
      · contradiction
      · exact hi
    rcases nextPc_mem (hF.pc (ok _ (.head _))) with hm | hm
    · have : n ≤ s'.pc := of_decide_eq_true (List.all_eq_true.1 hsucc _ hm)
      omega
    · have := h.1
      omega

variable {d : KDecoded} {ℓ : KLaunch} {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E} {D : E → Prop}
  {H : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) {e // D e}}
  {n : Nat}

/-- A blocking event of a stall cannot precede a parameter load from the initial segment. -/
theorem param_done (h : earlyInputs n d.body)
    (hx : (ℓ.prog d).Executes runs G) (hh : G.HangAt D)
    {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i : Nat} {s0 s1 : TState Reg} {r : StepOut Loc}
    (hpre : Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start ((runs t).take i) s0) (ok : ∀ r ∈ (runs t).take i, r.fails = false)
    (hv : Valid ((ℓ.prog d).env t) s0 r s1)
    {g sem k ds a} (hc : d.body[s0.pc]? = some (g, .ld sem (.sp .param) k ds a))
    {e : E} {fp sem' v} (he : G.ev e = .own t (t, i) 0 (.acc ⟨fp, .read sem' .ret v⟩)) : D e := by
  have hp0 : s0.pc < n := by
    by_contra h0
    simp only [earlyInputs, Bool.and_eq_true, List.all_eq_true] at h
    have hi := h.2 (_, s0.pc) (List.mk_mem_zipIdx_iff_getElem?.2 hc)
    simp [h0] at hi
  obtain ⟨-, hN⟩ := before_early (env := (ℓ.prog d).env t) h hpre ok hp0
  by_contra hD
  obtain ⟨b, ⟨-, hblock, -⟩, rfl | hpo⟩ := hh.held e ⟨_, _, _, _, he⟩ hD
  · simp [Exec.blocks, Exec.acc?, he, Op.mapR, Op.blocks] at hblock
  obtain ⟨th, rb, _, kb, _, y, _, hb, -⟩ := id hpo
  obtain ⟨ib, jb, r', rfl, hri, hy⟩ := hx.upTo.own_at hb
  obtain ⟨rfl, hi⟩ := hx.upTo.po_at hpo hb he
  have hi' : ib < i := by omega
  have hr' : ((runs th).take i)[ib]? = some r' := by
    rw [List.getElem?_take, ite_eq_left hi', hri]
  obtain ⟨st, hst, hj⟩ := Option.bind_eq_some_iff.1 hy
  cases y <;> simp only [Exec.blocks, Exec.acc?, hb] at hblock <;> try cases hblock
  case acc a' =>
    have hno := hN r' (List.mem_of_getElem? hr') st (List.mem_of_getElem? hst) a' (List.mem_of_getElem? hj)
    simp [hno] at hblock

theorem param_step_hang (hpd : d.paired = false) (hℓ : ℓ.Admits d) (hn : (d.V.vars.map (·.name)).Nodup)
    (hpw : d.body.all (fun gi => !writesParam gi.2) = true) (h : earlyInputs n d.body)
    (hr : (ℓ.prog d).Runs runs) (ok : ∀ t, ∀ r ∈ runs t, r.fails = false)
    (hx : (ℓ.prog d).Executes runs G) (hh : G.HangAt D) (hp : G.RestrictsTo D H) (ha : H.Admitted)
    {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i : Nat} {s0 s1 : TState Reg} {r : StepOut Loc}
    (hri : (runs t)[i]? = some r) (hv : Valid ((ℓ.prog d).env t) s0 r s1)
    (hpre : Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start ((runs t).take i) s0) :
    ParamOk (paramVal d ℓ) ((ℓ.prog d).env t) s0 r := by
  classical
  refine param_step hpd hℓ hn hpw hr.later (hx.performs (hx.before hh) hp) ha hri hv ?_
  intro g sem k ds a hc j fp sem' v hj
  obtain ⟨e, he⟩ := hx.own_event hj
  exact ⟨⟨e, param_done h hx hh hpre (fun r m => ok t r (List.mem_of_mem_take m)) hv hc he⟩, hp.own he⟩

theorem param_steps_hang (hpd : d.paired = false) (hℓ : ℓ.Admits d) (hn : (d.V.vars.map (·.name)).Nodup)
    (hpw : d.body.all (fun gi => !writesParam gi.2) = true) (h : earlyInputs n d.body)
    (hr : (ℓ.prog d).Runs runs) (ok : ∀ t, ∀ r ∈ runs t, r.fails = false)
    (hx : (ℓ.prog d).Executes runs G) (hh : G.HangAt D) : Inputs ℓ d runs := by
  obtain ⟨_, hp, ha, -⟩ := hh.2.2.2.2
  exact fun hi hv hpre => param_step_hang hpd hℓ hn hpw h hr ok hx hh hp ha hi hv hpre

end Lachesis.Warp
