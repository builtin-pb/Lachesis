import Kernels.FA4Backward.ReadOnly

/-! # Which writes might a parameter read see?

Adapt Warp.step_writes to the allocation pair and asynchronous matrix unit.
This is a property of single instructions. No register invariant or assumption
on what a lane has been told is needed. -/

namespace Lachesis.Backward.ReadOnly
open Front Warp MegaMoeEightGpus

variable {k : KLaunch} {d : KDecoded} {t : Fin k.nctas × Fin k.nthreads}
  {s z : TState Reg} {r : StepOut Loc} {i : Instr Reg}
  {told : Told} {pick : Pick}

private theorem ordinary (hn : (d.V.vars.map (·.name)).Nodup)
    (hi : writesParam i = false) (hp : pairLine i = false)
    (ht : Instr.step ((k.prog d).env t) s told pick i = some (r,z)) :
    Preserved d r := by
  rw [← step_unpaired hp] at ht
  obtain ⟨hu, pre, sync, post, he, hs, hpre, hpost⟩ := instr_fp rfl ht
  have hb : ∀ {sy la : Bool} {b : Access Loc Empty .thread}, Beside (Placed ((k.prog d).env t) i) ((k.prog d).env t) s (i.maskAt ((k.prog d).env t) s) sy la (.acc b) →
      b.op.writes → ∀ l ∈ b.fp, d.V.spaceOf l ≠ .param := by
    rintro sy la b (hb | ⟨-, -, hfp, -⟩) hw l hl
    · exact placed_np hn hi (by simpa [hw] using hb l hl)
    · rw [hfp, List.mem_singleton] at hl; subst hl; simp [Vars.spaceOf, env_meet]
  refine ⟨fun st hst b hbs hw l hl => ?_, fun us hus b hb hw l hl =>
    placed_np hn hi (by rw [← hw]; exact hu us hus b hb l hl)⟩
  rw [he, List.mem_append, List.mem_append] at hst
  rcases hst with (hst | hst) | hst
  · exact hb (hpre st hst _ hbs) hw l hl
  · rcases hs with rfl | ⟨x, ord, told, rfl⟩
    · simp at hst
    · simp only [syncEvs, meetEv, List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl <;> simp at hbs <;> subst hbs <;> simp at hl <;> subst hl <;>
        simp [Vars.spaceOf, env_meet]
  · exact hb (hpost st hst _ hbs) hw l hl

private theorem allocs {e : Env Reg Loc} {g : Guard Reg}
    (h : Within (blind e) (fun l => d.V.spaceOf l ≠ .param))
    (hc : e.code[s.pc]? = some (g,i)) (hg : g.eval e s = some true)
    (ht : Instr.step (blind e) s told pick i = some (r,z)) :
    Preserved d r := by
  have hv : Valid (blind e) s r z := by
    unfold Valid
    rw [show (blind e).code[s.pc]? = _ from hc]
    refine ⟨told,pick,?_⟩
    rw [step,show g.eval (blind e) s = _ from hg]
    exact ht
  have hw := foot h hv
  exact ⟨fun st hs a ha _ => hw.2 st hs a ha,fun u hu a ha _ => hw.1 u hu a ha⟩

private theorem by_kind (hn : (d.V.vars.map (·.name)).Nodup)
    {g : Guard Reg} (hc : ((k.prog d).env t).code[s.pc]? = some (g,i))
    (hg : g.eval ((k.prog d).env t) s = some true)
    (hi : Kind i) (ht : Instr.step ((k.prog d).env t) s told pick i = some (r,z)) :
    Preserved d r := by
  by_cases hp : pairLine i = false
  · exact ordinary (i := i) hn (by simpa using (Bool.and_eq_true_iff.mp hi).1) hp ht
  have h := inside t hn
  cases i <;> simp only [pairLine,not_true_eq_false,Bool.true_eq_false,not_false_eq_true] at hp
  case alloc | dealloc | relinquish =>
    exact allocs (told := told) (pick := pick) h hc hg ht
  case tcCp | multimem | spin | casSpin => simp [Kind] at hi
  case waitLoop =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at ht
    casesm* _ ∧ _, ∃ _, _
    subst_vars
    simp [Preserved,Op.writes]
  case mma =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at ht
    obtain ⟨x, -, ss, hs, _, -, f, -, us, hu, rfl, -⟩ := ht
    refine ⟨?_,fun u hu' b hb wr l hl => ?_⟩
    · simp
    obtain ⟨j, -, hj⟩ := mapM_mem hu u hu'
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at hj
    obtain ⟨rs, _, c, hc, ds, hds, rfl⟩ := hj
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨⟨⟨fp, op⟩, j⟩, _, rfl⟩ := List.mem_map.mp hb
      cases wr
    split at hb
    · cases hb
    rw [List.mem_singleton] at hb
    subst hb
    exact mmaCells_nm h (ss := ss) hs (List.mem_of_getElem? hc) hds l hl

theorem valid (hs : Static d) (hv : Valid ((k.prog d).env t) s r z) :
    Preserved d r := by
  simp only [Static,Bool.and_eq_true,decide_eq_true_eq] at hs
  unfold Valid at hv
  split at hv
  · rename_i g i hc
    obtain ⟨told, pick, h⟩ := hv
    have hi : Kind i := List.all_eq_true.mp hs.2 (g,i) (List.mem_of_getElem? hc)
    simp only [step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨b,hg,h⟩ := h
    cases b with
    | true => exact by_kind hs.1 hc hg hi h
    | false =>
      change some (⟨[],[]⟩,s.adv) = some (r,z) at h
      cases h
      simp [Preserved]
  cases hv

end Lachesis.Backward.ReadOnly

#print axioms Lachesis.Backward.ReadOnly.valid
