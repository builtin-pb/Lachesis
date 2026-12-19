import Proofs.Kit.Barriers.Access.Isolation
import Proofs.Kit.Copy

/-! # Excluding writes to a shared interval

The address check can ignore shared reads. In particular the descriptors
of a multiply need not be known, since its only output is in Tensor
Memory. An outbound tile transfer writes only to global memory.
-/

namespace Lachesis.Flow.Barriers

/-- Keep only operands needed to exclude writes. Shuffle operands are
already absent from `Watch.shared`. -/
def Writers.inputs : Instr Nat → List (Src Nat)
  | .ld .. => []
  | .mma .. => []
  | .cpBulk (.sp .global) (.sp .shared) _ _ (.tile _) none none false => []
  | i => Watch.shared i

namespace Marked

open Front Exec.Protocol

variable {ℓ : KLaunch} {d : KDecoded} {c t : Nat} {p : Marked ℓ d c t}
  {s s' : State} {r : StepOut Loc} {g : Guard Nat} {i : Instr Nat}
  {inp : Inputs} {place : LocalWord → List Loc}

local notation "e" => ℓ.env d c t

/-- An outbound tile transfer writes only global memory, through any map. -/
private theorem store_global {dst src : Src Nat} {cs : List (Src Nat)} {q}
    (h : Instr.step e s (.cpBulk (.sp .global) (.sp .shared) dst src (.tile cs) none none false) q = some (r, s')) :
    (∀ st ∈ r.own, ∀ b, .acc b ∉ st) ∧
      ∀ u ∈ r.unit, ∀ b ∈ u, b.op.writes → ∀ l ∈ b.fp, ∃ a, (e).locate (.sp .global) 1 a = some l := by
  obtain ⟨vm, vs⟩ := q
  simp only [Instr.step, Option.mapM_none, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_,_,_,_,_,rfl,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,_,_,us,hu,rfl,_⟩ := h
  refine ⟨by simp, fun u hu' b hb wr l hl => ?_⟩
  obtain ⟨⟨⟨w, ad⟩, _⟩, hd, ha⟩ := mapM_mem hu u hu'
  obtain ⟨rfl, rfl⟩ : w = .sp .global ∧ ad = some := by simpa [Env.dests] using (List.of_mem_zip hd).1
  simp only [Option.mapM_none, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ha
  obtain ⟨ld, hld, lf, hlf, _, rfl, rfl⟩ := ha
  have glob {xs : List (Option Nat × Nat)} {ls : List Loc}
      (h : xs.mapM (fun p => (some p.2).bind ((e).locate (.sp .global) 1)) = some ls) (hl : l ∈ ls) :
      ∃ a, (e).locate (.sp .global) 1 a = some l := by
    obtain ⟨_,_,hp⟩ := mapM_mem h l hl
    exact ⟨_, hp⟩
  simp only [List.mem_append, List.mem_ite_nil_right, List.mem_ite_nil_left, List.mem_cons, Option.toList_none,
    List.not_mem_nil, or_false, Option.mem_toList, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hb
  rcases hb with ⟨_,_,_,_,rfl⟩ | ⟨-, (rfl | rfl) | ⟨-, rfl⟩⟩
  · cases wr
  · cases wr
  · exact glob hld hl
  · exact glob hlf hl

set_option maxHeartbeats 500000 in
theorem no_writes {u} (free : p.band.owner = .unassigned)
    (A : Addressed e inp place) (supports : uses i = some u)
    (h : ∃ args, (Writers.inputs i).mapM (s.val e) = some args ∧ p.band.allow (g,i) args)
    (ht : Took e s i r s') :
    (∀ st ∈ r.own, ∀ b, .acc b ∈ st → b.op.writes → p.loc ∉ b.fp) ∧
      ∀ u ∈ r.unit, ∀ b ∈ u, b.op.writes → p.loc ∉ b.fp := by
  obtain ⟨args,values,test⟩ := h
  unfold Writers.inputs at values
  split at values
  · obtain ⟨_,step⟩ := ht
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,_,_,_,_,rfl,_⟩ := step
    refine ⟨?_,by simp⟩
    intro st hs b hb wr
    cases List.mem_singleton.mp hs
    obtain ⟨⟨_,_,_⟩,_,eq⟩ := List.mem_map.mp hb
    cases eq
    cases wr
  · obtain ⟨_,step⟩ := ht
    obtain ⟨x,hx,_⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨_,_,_,_,_,_,_,_,_,write,_,_,_,rfl,_⟩ :=
      mmaStep_cases (by simp [KLaunch.env,threadEnv,p.unpaired]) hx step
    refine ⟨by simp,?_⟩
    intro u hu b hb wr mem
    cases List.mem_singleton.mp hu
    rcases List.mem_append.mp hb with rd | out
    · obtain ⟨⟨⟨_,_⟩,_⟩,_,rfl⟩ := List.mem_map.mp rd
      cases wr
    split at out <;> simp at out
    subst b
    unfold Env.mmaCells at write
    obtain ⟨_,_,hit⟩ := mapM_mem write _ mem
    obtain ⟨_,loc,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    exact nonshared (by decide) loc
  · obtain ⟨_,step⟩ := ht
    obtain ⟨own,unit⟩ := store_global step
    refine ⟨fun st hs b hb => (own st hs b hb).elim,fun u hu b hb wr mem => ?_⟩
    obtain ⟨_,loc⟩ := unit u hu b hb wr _ mem
    exact nonshared (by decide) loc
  have fit : p.Fits (g,i) r := by
    by_cases eq : (Band.audit [p.band]).inputs i = Watch.shared i
    · exact inspected A supports (fun _ => ⟨args,by rwa [eq],test⟩) ht
    unfold Watch.inputs Watch.request at eq
    split at eq
    · exact unchanged (fun _ => rfl) ht
    apply False.elim
    apply eq
    simp only [Band.audit]
    cases Watch.shared i <;> rfl
  constructor
  · intro st hs b hb _ mem
    simpa [free] using fit.1 st hs b hb mem
  intro u hu b hb _ mem
  simpa [free] using fit.2 u hu b hb mem

#print axioms no_writes

end Marked
end Lachesis.Flow.Barriers
