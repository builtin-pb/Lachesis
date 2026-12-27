import Kernels.MegaMoeEightGpus.FarewellCount

/-! # Coherence ranks for a footprint counted during one call

The rank is below the size of the set by CountedFp.card_lt. Here the
same ordering argument works with an earlier reset and later calls.
-/

namespace Lachesis.Exec.CountedOver
open Classical Finset
variable {I : Ids} {E : Type} {G : Exec I E} {fp : List I.Loc}
    {A : Finset E} {a b : E} (h : G.Admitted) (hc : G.CountedOver fp A)
include h hc

theorem increasing (ha : a ∈ A) (hb : b ∈ A) (co : G.co a b) :
    (A.filter (G.co · a)).card < (A.filter (G.co · b)).card := by
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil fp hc.ne
  refine card_lt_card ⟨?_,fun sub =>
    h.wf.co_irrefl a (mem_filter.mp (sub (mem_filter.mpr ⟨ha,co⟩))).2⟩
  intro u hu
  obtain ⟨hu,ua⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨hu,h.wf.co_trans _ _ _ ua co
    ⟨l,(hc.mem_fp hu).mpr hl,(hc.mem_fp hb).mpr hl⟩⟩

theorem compare (ha : a ∈ A) (hb : b ∈ A) :
    G.co a b ∨ a = b ∨ G.co b a := by
  by_cases eq : a = b
  · exact .inr (.inl eq)
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil fp hc.ne
  exact (h.wf.co_total a b (hc.rmw _ ha).2.1 (hc.rmw _ hb).2.1
    ⟨l,(hc.mem_fp ha).mpr hl,(hc.mem_fp hb).mpr hl⟩ eq).imp_right Or.inr

theorem card_inj (ha : a ∈ A) (hb : b ∈ A)
    (eq : (A.filter (G.co · a)).card = (A.filter (G.co · b)).card) : a = b := by
  rcases compare h hc ha hb with lt|eq|gt
  · exact (ne_of_lt (increasing h hc ha hb lt) eq).elim
  · exact eq
  exact (ne_of_lt (increasing h hc hb ha gt) eq.symm).elim

theorem card_surj {k : Nat} (hk : k < A.card) :
    ∃ a ∈ A, (A.filter (G.co · a)).card = k := by
  have sub : ∀ a ∈ A, (A.filter (G.co · a)).card ∈ range A.card :=
    fun _ ha => mem_range.mpr (CountedFp.card_lt h ha)
  obtain ⟨a,ha,eq⟩ := Finset.surj_on_of_inj_on_of_card_le (fun a _ => (A.filter (G.co · a)).card)
    sub (fun _ _ ha hb eq => card_inj h hc ha hb eq) (by simp) k (mem_range.mpr hk)
  exact ⟨a,ha,eq.symm⟩

end Lachesis.Exec.CountedOver
