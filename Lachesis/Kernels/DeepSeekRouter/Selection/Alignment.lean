import Kernels.DeepSeekRouter.Sync.PrivatePlace
import Kernels.DeepSeekRouter.Cluster.Code

/-! # The byte that overlaps the packed table fixes the store window

The base alignment lookup may use a different byte from the one
that overlaps the table. Include even a successful lookup in a
generic window of shared or local memory in the alignment argument.
-/

namespace Lachesis.Router.Cluster.Store
open Front Realizable.Layout

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {w : Win} {k x y j : Nat} {l : Location}

private theorem not_heap {V : Vars} {K : Clusters} {c u : Nat}
    (h : V.locateIn K c u w 1 x = some (.heap j y)) : False := by
  have no {b p sp} (a : V.locate b u sp 1 p = some (.heap j y)) : False := by
    obtain ⟨_,_,_,_,_,_,_,eq⟩ := varInfo a
    cases eq
  cases w with
  | generic => rw [Vars.locateIn_generic] at h; split_ifs at h <;> exact no h
  | cluster => simp only [Vars.locateIn] at h; split at h <;> first | contradiction | exact no h
  | sp sp =>
    cases sp <;> simp only [Vars.locateIn] at h
    all_goals first | exact no h | split at h <;> first | contradiction | exact no h | cases h

theorem heap (H : History g S A B)
    (loc : (S.prog.env t).locate w 1 x = some l)
    (eq : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).byte l = (none,.heap j y)) :
    (w = .generic ∨ w = .sp .global) ∧ A.ℓ.allocLoc 1 x = some (.heap j y) := by
  rw [History.locate] at loc
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp loc
  have same : v = .heap j y := by
    by_cases has : ∃ a b, v = .heap a b
    · obtain ⟨a,b,rfl⟩ := has
      have eqm : (S.launches[t.1.val]'t.1.isLt).memory = id := H.same_mem t.1
      rw [Launches.byte_heap (List.getElem?_eq_getElem t.1.isLt),eqm] at eq
      exact (Prod.mk.inj eq).2
    rw [Launches.byte_own (by intro a b h;exact has ⟨a,b,h⟩)] at eq
    cases eq
  subst v
  have allocs : S.launches[t.1].ℓ.allocLoc = A.ℓ.allocLoc := by
    funext al n
    simp only [KLaunch.allocLoc,H.same_allocs]
  have falseIf {w : Win} (h :
      (S.launches[t.1].d.vars S.launches[t.1].ℓ.dyn).locateIn S.launches[t.1].ℓ.clusters
        t.2.1 t.2.2 w 1 x = some (.heap j y)) : False := not_heap h
  simp only [KLaunch.locate] at hv
  split at hv
  all_goals
    first
      | exact (falseIf hv).elim
      | split at hv
        · cases hv;exact (falseIf ‹_›).elim
        · rw [allocs] at hv
          exact ⟨by simp,hv⟩

private theorem bases : (cluster.program.vars 0).vars.all (fun v => v.base % 4 == 0) = true := by
  decide +kernel

private theorem variable_aligned {c u al q : Nat} {v : Loc} {sp : Space}
    (h : (cluster.program.vars 0).locate c u sp al q = some v)
    (width : k = 2 ∨ k = 4) (div : k ∣ al) : q % k = 0 := by
  obtain ⟨z,hz,_,_,i,hi,rfl,_⟩ := varInfo h
  have base : z.base % 4 = 0 := eq_of_beq (List.all_eq_true.mp bases _ hz)
  have offset := Nat.mod_eq_zero_of_dvd (div.trans (Nat.dvd_of_mod_eq_zero hi))
  rcases width with rfl|rfl <;> omega

theorem aligned (H : History g S A B) (ht : t.1.val = 1) {al : Nat}
    (hw : w = .generic ∨ w = .sp .global) (width : k = 2 ∨ k = 4)
    (div : k ∣ al) (start : ((S.prog.env t).locate w al x).isSome) : x % k = 0 := by
  obtain ⟨l,loc⟩ := Option.isSome_iff_exists.mp start
  rw [History.locate] at loc
  obtain ⟨v,lookup,_⟩ := Option.map_eq_some_iff.mp loc
  have data (h : S.launches[t.1].ℓ.allocLoc al x = some v) : x%k = 0 := by
    unfold KLaunch.allocLoc at h
    split at h
    · exact Nat.mod_eq_zero_of_dvd (div.trans (Nat.dvd_of_mod_eq_zero (by assumption)))
    contradiction
  have shape : S.launches[t.1].d.vars S.launches[t.1].ℓ.dyn = cluster.program.vars 0 := by
    rw [second H ht,kernel H,(H.contract.blocks B (by simp)).2.1]
  rcases hw with rfl|rfl
  · simp only [KLaunch.locate,shape] at lookup
    split at lookup
    · rename_i b h
      rw [Vars.locateIn_generic] at h
      split_ifs at h
      all_goals
        have ha := variable_aligned h width div
        simp only [sharedGeneric,localGeneric,PTX.ctaSharedWindow] at *
        rcases width with rfl|rfl <;> omega
    exact data lookup
  · simp only [KLaunch.locate,Vars.locateIn,H.global_none] at lookup
    exact data lookup

end Lachesis.Router.Cluster.Store
