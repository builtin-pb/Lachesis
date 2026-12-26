import Kernels.GemmFp4.Allocator

/-! # The two stores of the allocation base

The full rectangle must fit, so the first block writes a zero word and
passes one through the byte. The second subtracts one and clears the byte.
All assertions about writes here are at the width actually stored. -/
namespace Lachesis.GemmFp4
open Front Flow
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

variable {ℓ : KLaunch} {t : Thread ℓ} {r : StepOut Loc}

private theorem span_zero {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat} {ls : List Loc} (hs : ((k.prog d).env t).span a 128 512 = some ls) : a % 2 ^ 32 = 0 := by
  have key (r q : Nat) (hr : r < 128) (hq : q < 512) : tmemLane (tmemAt a r q) < 128 ∧ tmemCol (tmemAt a r q) < 512 := by
    unfold Env.span at hs
    obtain ⟨h1, h2⟩ := Front.mapM_getElem? hs
    have hm : tmemAt a r q ∈ (List.range 128).flatMap fun r => (List.range 512).map (tmemAt a r) := List.mem_flatMap.2 ⟨r, List.mem_range.2 hr, List.mem_map.2 ⟨q, List.mem_range.2 hq, rfl⟩⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm
    have := h2 i
    rw [hi, Option.bind_some, List.getElem?_eq_getElem (by rw [h1]; exact (List.getElem?_eq_some_iff.1 hi).1)] at this
    change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .tmem) 1 _ = _ at this
    simp only [Vars.locateIn] at this
    split at this
    · assumption
    · cases this
  have h1 := key 0 0 (by decide) (by decide)
  have h2 := key 0 511 (by decide) (by decide)
  have h3 := key 127 0 (by decide) (by decide)
  unfold tmemAt tmemLane tmemCol at h1 h2 h3
  omega

/-- A performing lane of the paired allocation, with all 512 columns. -/
structure Grant (t : Thread ℓ) (r : StepOut Loc) : Prop where
  lead : ((ℓ.prog text.program).env t).leads
  ok : r.fails = false
  took : ∃ s z, Took ((ℓ.prog text.program).env t) s
    (.alloc (.imm (place (rank t) hand)) (.imm 512)) r z

private theorem stages {env : Env Reg Loc} {x : Nat} {fp : List Loc} {p : Pair Loc}
    (space : env.bytes (.sp .shared) 4 4 x = some fp)
    (pair : env.pair = some p) (lead : env.leads) (ok : r.fails = false)
    (bound : ∀ a ls, env.span a 128 512 = some ls → a % 2^32 = 0)
    {s z : State} (took : Took env s (.alloc (.imm x) (.imm 512)) r z) :
    ∃ b, r.own[if env.side == 1 then 4 else 5]? =
        some [.acc ⟨[p.hand], .write (.strong .relaxed .cluster) (if env.side == 1 then 0 else b+1)⟩] ∧
      r.own[if env.side == 1 then 3 else 6]? = some [.acc ⟨fp,.write .weak (unitCols * b)⟩] ∧
      (unitCols * b % 2^32 = 0 ∨ env.side = 1 ∧ ∃ y,
        r.own[2]? = some [.acc ⟨[p.hand],.read (.strong .relaxed .cluster) (.wait (.cmp .ne 8 false 0 false)) y⟩] ∧
        b = y.loaded 1 0 - 1) := by
  obtain ⟨told,pick,step⟩ := took
  simp only [Instr.step,TState.val,show nUnits 512 = some 16 by rfl,space,Option.bind_eq_bind,
    Option.bind_some,Option.bind_eq_some_iff] at step
  obtain ⟨la,_,ss,hs,step⟩ := step
  obtain ⟨ls,rest,⟨_,rfl,_⟩|⟨_,rfl,_⟩⟩ := tcStep_cases step
  · rw [ite_eq_left lead] at rest
    by_cases odd : (env.side == 1) = true
    · simp only [odd,ite_true,Option.pure_def,Option.some.injEq] at rest
      subst ls
      simp only [ite_eq_left odd,pair]
      exact ⟨_,rfl,rfl,.inr ⟨beq_iff_eq.mp odd,_,rfl,rfl⟩⟩
    simp only [ite_eq_right odd,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at rest
    obtain ⟨_,_,cs,hcs,rfl⟩ := rest
    have two : ss ≠ [] := by
      simp only [Env.sides,pair,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hs
      obtain ⟨_,_,rfl⟩ := hs; simp
    cases ss with
    | nil => contradiction
    | cons c ss =>
      rw [List.mapM_cons] at hcs
      obtain ⟨_,hit,_⟩ := Option.bind_eq_some_iff.mp hcs
      obtain ⟨_,span,_⟩ := Option.bind_eq_some_iff.mp hit
      simp only [ite_eq_right odd,pair]
      exact ⟨pick.num 0,rfl,rfl,.inl (bound _ _ span)⟩
  · simp [StepOut.fails] at ok

theorem Grant.stages (g : Grant t r) (h : Contract ℓ text.program) :
    ∃ b, r.own[if rank t = 1 then 4 else 5]? =
        some [.acc ⟨[.hand (evenCta ℓ.clusters t.1)], .write (.strong .relaxed .cluster) (if rank t = 1 then 0 else b+1)⟩] ∧
      r.own[if rank t = 1 then 3 else 6]? = some [.acc ⟨bytes t.1 hand 4,.write .weak (unitCols * b)⟩] ∧
      (unitCols * b % 2^32 = 0 ∨ rank t = 1 ∧ ∃ y,
        r.own[2]? = some [.acc ⟨[.hand (evenCta ℓ.clusters t.1)],.read (.strong .relaxed .cluster)
          (.wait (.cmp .ne 8 false 0 false)) y⟩] ∧ b = y.loaded 1 0 - 1) := by
  have pa : ((ℓ.prog text.program).env t).pair = some (pairOf ℓ.clusters t.1) := ite_eq_left (e := none) grouped
  obtain ⟨s,z,run⟩ := g.took
  have res := GemmFp4.stages (h.stretch .own (by decide) (by decide) (by decide) (by decide))
    pa g.lead g.ok (fun _ _ => span_zero) run
  simpa only [Env.side,pa,Option.isSome_some,ite_true,h.rank_window,Option.getD_some,
    Nat.mod_eq_of_lt (rank_lt t),beq_iff_eq,pairOf] using res

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Grant.stages
