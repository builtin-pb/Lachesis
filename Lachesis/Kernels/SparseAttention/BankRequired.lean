import Kernels.SparseAttention.BankSeat

/-! # The seats a pending wait needs

The choice of credits is recoverable from the instruction's own visit.
The shape chosen beyond the final visit never labels an instruction. -/

namespace Lachesis.SparseAttention.Bank
open Front Exec.Ring2

variable {o n s u v p r j : Nat} {k : KLaunch}
    {runs : Thread k → List Rec} {c : Fin k.nctas} {f : Nat → Bool}

noncomputable def flags (runs : Thread k → List Rec) (c : Fin k.nctas) (o n u : Nat) : Bool :=
  open Classical in
  decide (∃ r j, AtTile k runs c (3*n+(o-229488)/16) r j ∧ skipped k r j u)

theorem flags_eq (h : AtTile k runs c (3*n+(o-229488)/16) r j) (u : Nat) :
    flags runs c o n u = skipped k r j u := by
  classical
  unfold flags
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨a,b,t,s⟩
    obtain ⟨rfl,rfl⟩ := h.unique t
    exact s
  · exact fun e => ⟨_,_,h,e⟩

theorem index_of_mem (mem : (s,v) ∈ credits f o) : ∃ p, Index f o s p := by
  obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp mem
  exact ⟨_,.inr ⟨i,_,h,rfl⟩⟩

theorem base_index (f : Nat → Bool) (hs : s < baseSeats o) : ∃ p, Index f o s p := by
  by_cases h : s < count o
  · exact ⟨s,.inl ⟨h,rfl⟩⟩
  have hc : count o = 1 := by unfold count at *; split_ifs at * <;> omega
  have hg : ¬gather o := fun g => by have := (count_gather g).2; omega
  apply index_of_mem (v := payment o)
  rw [credits,ite_eq_right hg]
  exact List.mem_map.mpr ⟨s-1,List.mem_range.mpr (by omega),by congr 1; omega⟩

theorem required_index (h : Required k runs c o n s) :
    ∃ p, Index (flags runs c o n) o s p := by
  rcases h with hs | ⟨lo,hi,r,j,t,u,hu,v,hv,rfl⟩
  · exact base_index _ hs
  apply index_of_mem (v := if skipped k r j u then 8192 else 512)
  rw [credits,ite_eq_left (show gather o from ⟨lo,hi⟩)]
  refine List.mem_flatMap.mpr ⟨u,List.mem_range.mpr hu,?_⟩
  unfold strip
  simp only [flags_eq t]
  exact List.mem_map.mpr ⟨v,List.mem_range.mpr hv,rfl⟩

theorem count_le (o : Nat) : count o ≤ baseSeats o := by
  unfold count
  split
  · unfold baseSeats; split_ifs <;> decide
  · exact le_rfl

theorem all_indices (hp : p < (mode (flags runs c o n) o).slots)
    (active : gather o → ∃ r j, AtTile k runs c (3*n+(o-229488)/16) r j) :
    ∃ s, Required k runs c o n s ∧ Index (flags runs c o n) o s p := by
  by_cases h : p < count o
  · exact ⟨_,.inl (h.trans_le (count_le o)),.inl ⟨h,rfl⟩⟩
  simp only [mode,Mode.slots,List.length_replicate,List.length_map] at hp
  have le : p-count o < (credits (flags runs c o n) o).length := by omega
  obtain ⟨s,b,e⟩ : ∃ s b, (credits (flags runs c o n) o)[p-count o]? = some (s,b) :=
    ⟨_,_,List.getElem?_eq_getElem le⟩
  refine ⟨s,?_,.inr ⟨_,_,e,by omega⟩⟩
  have hm := List.mem_of_getElem? e
  unfold credits at hm
  split at hm
  · rename_i g
    obtain ⟨r,j,t⟩ := active g
    obtain ⟨u,hu,hs⟩ := List.mem_flatMap.mp hm
    obtain ⟨v,hv,e⟩ := List.mem_map.mp hs
    cases e
    rw [flags_eq t] at hv
    exact .inr ⟨g.1,g.2,r,j,t,u,List.mem_range.mp hu,v,List.mem_range.mp hv,rfl⟩
  · obtain ⟨j,hj,e⟩ := List.mem_map.mp hm
    cases e
    have := List.mem_range.mp hj
    have := count_pos o
    exact .inl (by omega)

end Lachesis.SparseAttention.Bank
