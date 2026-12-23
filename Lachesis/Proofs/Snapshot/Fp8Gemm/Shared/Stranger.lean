import Proofs.Snapshot.Fp8Gemm.Cells.Allocator

/-! # Shared memory has one name

The kernel declares one shared variable, so no access reaches a shared byte under another name. -/
namespace Lachesis.Gemm.Shared
open Front Project Flow Warp

set_option maxRecDepth 64000 in
theorem named : program.V.vars.all (fun q => q.space != .shared || q.name == "_ZN7cutlass4smemE") = true := by decide +kernel

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} (v : View h runs G) {t : Thread ℓ}
  {name : String} {home off : Nat} {e : E}

theorem one_name {w : Win} {k n : Nat} (hit : (Prog.env (ℓ.prog program) t).locate w k n = some (.byte name (some (home,none)) off)) :
    name = "_ZN7cutlass4smemE" := by
  change ℓ.locate program t.1 t.2 w k n = _ at hit
  have one {c' t' p : Nat} {sp : Space} (loc : (program.vars ℓ.dyn).locate c' t' sp k p = some (.byte name (some (home,none)) off)) :
      name = "_ZN7cutlass4smemE" := by
    obtain ⟨q,hq,eq⟩ := List.exists_of_findSome?_eq_some loc
    obtain ⟨q',hq',same⟩ := List.mem_map.mp (List.mem_filter.mp hq).1
    split at eq
    swap; · cases eq
    simp only [Option.some.injEq,Loc.byte.injEq] at eq
    obtain ⟨rfl,where',_⟩ := eq
    have ok := List.all_eq_true.mp named q' hq'
    have space : q.space = .shared := by
      cases sp' : q.space <;> simp [sp'] at where'; rfl
    have both : q.space = q'.space ∧ q.name = q'.name := by rw [← same]; split <;> exact ⟨rfl,rfl⟩
    rw [both.1] at space
    rw [both.2]
    simpa [space] using ok
  have var : (program.vars ℓ.dyn).locateIn ℓ.clusters t.1 t.2 w k n = some (.byte name (some (home,none)) off) → name = "_ZN7cutlass4smemE" := by
    intro h
    by_cases hg : w = .generic
    · subst w
      rw [Vars.locateIn_generic] at h
      split_ifs at h <;> exact one h
    unfold Vars.locateIn at h
    split at h <;> (try split_ifs at h) <;> first | cases h | exact absurd rfl hg | exact one h
  simp only [KLaunch.locate] at hit
  split at hit <;> first
    | exact var hit
    | (split at hit
       · cases hit; exact var ‹_›
       · obtain ⟨_,_,_,_,_,eq⟩ := allocLoc_byte hit
         cases eq)

include v in
/-- **Nothing reaches a shared byte of another name.** -/
theorem absent (other : name ≠ "_ZN7cutlass4smemE") (at_ : G.In e (.byte name (some (home,none)) off)) (mem : G.IsMemOp e)
    (init : ¬G.IsInit e) : False := by
  obtain ⟨t,k,r,row,st⟩ := v.index.standing at_ mem init
  obtain ⟨w,hit⟩ := st.touch
  obtain ⟨_,i,_,_,x,step⟩ := hit.issued ((v.run t).step row)
  have fp := instr_fp step
  have miss : ∀ wr, ¬Placed (Prog.env (ℓ.prog program) t) i wr (.byte name (some (home,none)) off) := by
    rintro wr (⟨w,k,n,loc,_⟩|⟨_,he⟩|⟨_,he⟩|he|he|⟨p,pair,here⟩)
    · exact other (one_name loc)
    · cases he
    · cases he
    · cases he
    · cases he
    obtain rfl := Option.some.inj ((Grant.pair (t := t)).symm.trans pair)
    rcases here with he|⟨a,he⟩
    · cases he
    cases a <;> simp [pairOf] at he
  rcases hit with ⟨hs,ha,m,_⟩|⟨hu,ha,m,_⟩
  · obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hs
    obtain ⟨n,hn⟩ := List.mem_iff_getElem?.mp ha
    obtain ⟨_,_,_,_,_,_,eq,_⟩ := fp.meetAt miss (k := k) (j := n) (by rw [hk]; exact hn) m
    cases eq
  exact miss _ (fp.1 _ hu _ ha _ m)

include v in
theorem strange (other : name ≠ "_ZN7cutlass4smemE") : Settled G (.byte name (some (home,none)) off) := by
  refine ⟨fun ⟨x,y,wr,_,init,_,inX,_⟩ => absent v other inX (.inr wr) init,fun rf _ => ?_⟩
  obtain ⟨_,rd,_,inR⟩ := v.admitted.wf.rf_wf _ _ _ rf
  exact (absent v other inR (.inl rd) (Exec.Reads.not_init rd)).elim

end Lachesis.Gemm.Shared
