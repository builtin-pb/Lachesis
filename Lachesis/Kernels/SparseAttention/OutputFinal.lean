import Kernels.SparseAttention.Box
import Proofs.Kit.Value.Observe

/-! # Final words supplied by a unique noninitial writer

The event may be much wider than the result. Its footprint need only
contain the right location at each specified significance.
-/

namespace Lachesis.SparseAttention.Output
open Front Box

variable {k : KLaunch} {d : KDecoded} {E : Type}
  {X : Exec (ids (Thread k) Nat Nat Loc) E} {cp : E}

private theorem last {ls : List Loc} (wf : X.WF) (hw : X.Writes cp) (hn : ¬X.IsInit cp)
    (inside : ∀ l ∈ ls, X.In cp l)
    (only : ∀ l ∈ ls, ∀ e, X.Writes e → ¬X.IsInit e → X.In e l → e = cp) :
    ∀ e l, (l ∈ ls ∧ X.Writes e ∧ X.In e l ∧
      ∀ e', X.Writes e' → X.In e' l → ¬X.co e e') ↔ e = cp ∧ l ∈ ls := by
  intro e l
  constructor
  · rintro ⟨hl,he,hi,top⟩
    have hni : ¬X.IsInit e := fun h =>
      top cp hw (inside l hl) (wf.co_init e cp h hw ⟨l,hi,inside l hl⟩ (by rintro rfl; exact hn h))
    exact ⟨only l hl e he hni hi,hl⟩
  · rintro ⟨eq,hl⟩
    subst e
    refine ⟨hl,hw,inside l hl,?_⟩
    intro x hx hi hco
    by_cases h : X.IsInit x
    · have ne : x ≠ cp := by rintro rfl; exact hn h
      have back := wf.co_init _ _ h hw ⟨l,hi,inside l hl⟩ ne
      exact wf.co_irrefl _ (wf.co_trans _ _ _ hco back ⟨l,inside l hl,inside l hl⟩)
    · rw [only l hl x hx h hi] at hco
      exact wf.co_irrefl _ hco

theorem final_of_unique {a n v N : Nat}
    (wf : X.WF) (space : X.space = d.V.spaceOf)
    (alloc : ∀ i < n, k.allocLoc 1 (a+i) = some (hostAt k (a+i)))
    (hv : v < 2^(8*n))
    (hw : X.Writes cp) (hn : ¬X.IsInit cp) (value : X.wv cp = .num N)
    (nd : (X.fp cp).Nodup)
    (only : ∀ i < n, ∀ e, X.Writes e → ¬X.IsInit e → X.In e (hostAt k (a+i)) → e = cp)
    (part : ∀ i < n, ∃ j : Nat, (X.fp cp)[j]? = some (hostAt k (a+i)) ∧
      (Val.num N).part 8 j = (Val.num v).part 8 i) :
    Final k X a n v := by
  let ls := (List.range n).map fun i => hostAt k (a+i)
  have loc : bytesAt k a n = some ls := mapM_all fun i hi => alloc i (List.mem_range.mp hi)
  have inside : ∀ l ∈ ls, X.In cp l := by
    intro l hl
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
    obtain ⟨_,hp,_⟩ := part i (List.mem_range.mp hi)
    exact List.mem_of_getElem? hp
  have unique : ∀ l ∈ ls, ∀ e, X.Writes e → ¬X.IsInit e → X.In e l → e = cp := by
    intro l hl
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
    exact only i (List.mem_range.mp hi)
  have h8 : ∀ l ∈ ls, (X.space l).bits = 8 := by
    intro l hl
    obtain ⟨u,v,rfl⟩ := bytesAt.heap loc hl
    rw [space]; rfl
  have size : ls.length = n := by simp [ls]
  have same (i : Nat) (l : Loc) (hi : ls[i]? = some l) :
      (∃ p : Nat, (X.fp cp)[p]? = some l) ∧
      ∀ p : Nat, (X.fp cp)[p]? = some l → (Val.num N).part 8 p = (Val.num v).part 8 i := by
    have hi' : i < n := by rw [← size]; exact (List.getElem?_eq_some_iff.mp hi).choose
    unfold ls at hi
    rw [List.getElem?_map,List.getElem?_range hi',Option.map_some] at hi
    cases hi
    obtain ⟨j,hj,he⟩ := part i hi'
    refine ⟨⟨j,hj⟩,fun p hp => ?_⟩
    obtain ⟨hp',ep⟩ := List.getElem?_eq_some_iff.mp hp
    obtain ⟨hj',ej⟩ := List.getElem?_eq_some_iff.mp hj
    have eq : p = j := (List.Nodup.getElem_inj_iff nd).mp (ep.trans ej.symm)
    rwa [eq]
  obtain ⟨ok,eq⟩ := Exec.returns_slice (y := v) (last wf hw hn inside unique) value (by rw [size]; exact hv) h8 same
  exact ⟨ls,loc,fun x => ⟨eq x,fun h => h.symm ▸ ok⟩⟩

end Lachesis.SparseAttention.Output
