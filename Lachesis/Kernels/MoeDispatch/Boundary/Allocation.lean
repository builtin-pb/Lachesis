import Kernels.MoeDispatch.Private.Classify

/-! # A global byte is inside its launch allocation

A successful address lookup can name a heap location only through
the launch's list of allocations. Its lookup bounds the offset before
the host maps the allocation index to a shared memory number.
-/

namespace Lachesis.Dispatch.History
open Front Exec
variable {S : Launches} {C : Calls} {i a b m c u n : Nat}
    {w : Win} {ℓ : KLaunch} {d : KDecoded}

private theorem variable_byte {sp k} {V : Vars} :
    V.locate c u sp k n ≠ some (.heap a b) := by
  intro h
  unfold Vars.locate at h
  obtain ⟨_,_,eq⟩ := List.exists_of_findSome?_eq_some h
  split at eq <;> cases eq

private theorem not_window {V : Vars} {K : Clusters} :
    V.locateIn K c u w i n ≠ some (.heap a b) := by
  intro h
  cases w with
  | generic =>
    rw [Vars.locateIn_generic] at h
    split_ifs at h <;> exact variable_byte h
  | cluster =>
    rw [Vars.locateIn] at h
    split at h
    · exact variable_byte h
    cases h
  | sp s =>
    cases s <;> simp only [Vars.locateIn] at h
    all_goals first | exact variable_byte h | split at h <;> first | exact variable_byte h | cases h

private theorem via_heap (h : ℓ.locate d c u w i n = some (.heap a b)) :
    ∃ A, ℓ.allocs[a]? = some A ∧ b < A.size := by
  have at_ : ℓ.allocLoc i n = some (.heap a b) := by
    simp only [KLaunch.locate] at h
    split at h
    all_goals first
      | exact (not_window h).elim
      | (split at h
         · rename_i hw; cases h; exact (not_window hw).elim
         · exact h)
  obtain ⟨_,A,pos,lo,hi,eq⟩ := allocLoc_byte at_
  obtain ⟨rfl,rfl⟩ := Loc.heap.inj eq
  exact ⟨A,pos,by omega⟩

theorem allocated (H : History S C) {e : H.E} (ni : ¬H.X.IsInit e) (mem : H.X.IsMemOp e)
    (hit : H.X.In e (byte m b)) :
    ∃ κ : Fin S.launches.length, ∃ a A, S.launches[κ].ℓ.allocs[a]? = some A ∧
      m = S.launches[κ].memory a ∧ b < A.size := by
  obtain ⟨t,i,k,x,ev,kind⟩ := H.shape ni mem
  rw [In,fp_own ev,Ev.fp] at hit
  obtain ⟨l,hl,eq⟩ := List.mem_map.mp hit
  rcases kind with ⟨_,look⟩|sync|⟨μ,ord,meet⟩
  · obtain ⟨w,al,n,_,loc⟩ := look l hl
    rw [History.locate] at loc
    obtain ⟨v,found,rfl⟩ := Option.map_eq_some_iff.mp loc
    cases v with
    | heap a z =>
      rw [Launches.byte_heap (List.getElem?_eq_getElem t.1.isLt)] at eq
      obtain ⟨A,ha,lt⟩ := via_heap found
      obtain ⟨hm,rfl⟩ := Loc.heap.inj (Prod.mk.inj eq).2
      exact ⟨t.1,a,A,ha,hm.symm,lt⟩
    | _ => rw [Launches.byte_own (by intros; simp)] at eq; cases eq
  · rw [sync,List.mem_singleton,History.bar] at hl
    rw [hl,Launches.byte_own (by intros; simp)] at eq
    cases eq
  rw [meet,List.mem_singleton,History.meet] at hl
  rw [hl,Launches.byte_own (by intros; simp)] at eq
  cases eq

end Lachesis.Dispatch.History
#print axioms Lachesis.Dispatch.History.allocated
