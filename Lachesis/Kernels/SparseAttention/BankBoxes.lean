import Kernels.SparseAttention.BankBasic
import Kernels.SparseAttention.BoxQ
import Kernels.SparseAttention.BoxG

/-! # Both parts of a tensor-map load and its optional zero-fill -/

namespace Lachesis.SparseAttention.Bank
open Front Box

variable {boot : Prop} {k : KLaunch} {runs : Thread k → List Rec} {t : Thread k} {q : Tree}
    {r j p s i g c u e y : Nat} {a : Head}

theorem Safe.kv (hs : s < 3) (hj : j < 64) (he : e < 576) (hy : y < 2) :
    Safe (sm c (Layout.kv s j e y)) true := by
  refine shared (.inl ?_)
  by_cases h : e < 512
  · have := Layout.main_range (s := s) hj h hy
    omega
  · exact (Layout.rotary_range hj (by omega) he hy).2

theorem Clean.host : Clean (a.host k r i) := by
  intro l hl
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
  exact Safe.host

theorem Clean.bank (hs : s < 3) (hi : i < a.strips) : Clean (a.bank c s i) := by
  intro l hl
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
  obtain ⟨hj,he,hy⟩ := mem_indices.mp hv
  unfold Head.atShared
  refine Safe.kv hs hj ?_ hy
  rcases a with ⟨_ | _⟩ | _ <;> simp only [Head.col,Head.strips,Head.width] at * <;> omega

theorem Clean.landed {f : Nat × Nat × Nat → Bool} (hs : s < 3) (hu : u < 4)
    (hg : g < 4) (hi : i < 8) :
    Clean (((indices 4 64).filter f).map fun v => sm c (Box.landed s u g i v)) := by
  intro l hl
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
  obtain ⟨hj,he,hy⟩ := mem_indices.mp (List.mem_filter.mp hv).1
  exact Safe.kv hs (owns hu hg hj).1 (by omega) hy

theorem Checks.load {rot : Bool} (hs : s < 3) (hi : i < (Head.q rot).strips)
    (more : Checks boot runs t q) : Checks boot runs t (Tree.qLoad k t.1 r s rot i p q) := by
  refine marked ?_ more
  intro u
  refine ⟨?_,?_⟩
  · cases rot <;>
      exact .tick (.tile (by unfold Word qbar; decide) (by unfold qbar; decide)
        (by omega) Clean.host (Clean.bank hs hi) (by simp [Clean]))
  · intro o n i' eq box _
    cases eq
    cases rot <;> simp [qbar] at box

end Lachesis.SparseAttention.Bank
#print axioms Lachesis.SparseAttention.Bank.Checks.load
