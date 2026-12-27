import Kernels.SparseAttention.MmaProfileLine
import Kernels.SparseAttention.Visit

/-! # The two stage-producing loops

Each iteration is straight, with a known length even when a gather
group skips. A single increasing map locates the records of all
iterations in the run. -/

namespace Lachesis.SparseAttention.Tree
open Front

def offset (width : Nat → Nat) (j : Nat) := ((List.range j).map width).sum

theorem offset_succ (width : Nat → Nat) (j : Nat) :
    offset width (j+1) = offset width j + width j := by
  simp [offset,List.range_succ]

theorem offset_mono (width : Nat → Nat) : Monotone (offset width) := by
  exact monotone_nat_of_le_succ (fun j => by rw [offset_succ]; omega)

variable {N j m n z : Nat} {f : Nat → Tree → Tree} {width : Nat → Nat}
    {rs : List Rec} {xs : List Item} {pos : Nat → Nat} {q : Tree}

private theorem advance (line : ∀ i q, Flat (f i q) q (width i)) (bound : j ≤ N) :
    Flat ((List.range N).foldr f q) ((List.range' j (N-j)).foldr f q) (offset width j) := by
  induction j with
  | zero =>
    rw [Nat.sub_zero,List.range_eq_range']
    exact .nil
  | succ j ih =>
    have h := ih (by omega)
    rw [show N-j = N-(j+1)+1 by omega,List.range'_succ,List.foldr_cons] at h
    rw [offset_succ]
    exact h.join (line j _)

structure Blocks (rs : List Rec) (N : Nat) (f : Nat → Tree → Tree) (width : Nat → Nat) where
  items : List Item
  pos : Nat → Nat
  m : Nat
  placed : Positions rs items pos
  length : items.length = offset width N
  sites : ∀ j < N, ∀ z < width j, ∀ q, (∀ tail, node (f j tail) z = q) →
    Soft.Site items (offset width j+z) m q

theorem Traced.blocks {mark : Nat → MbOp → Prop} (line : ∀ i q, Flat (f i q) q (width i))
    (tr : Traced rs mark m ((List.range N).foldr f q)) :
    (∃ w : Blocks rs N f width, Stamped mark w.items w.pos) ∧ Traced rs mark m q := by
  obtain ⟨xs,pos,n,placed,tr⟩ := tr
  have total := advance (N := N) (q := q) line le_rfl
  rw [Nat.sub_self,List.range'_zero,List.foldr_nil] at total
  obtain ⟨pre,ys,rfl,len,sites,tr⟩ := total.take tr
  refine ⟨⟨⟨pre,pos,m,placed.left.placed,len,?_⟩,placed.left.stamp⟩,⟨ys,_,n,placed.right,tr⟩⟩
  intro j hj z hz act atZ
  have endAt := offset_mono width (show j+1 ≤ N from hj)
  rw [offset_succ] at endAt
  have site := sites (offset width j+z) (by omega)
  rw [(advance (q := q) line hj.le).at_end,show N-j = N-(j+1)+1 by omega,
    List.range'_succ,List.foldr_cons,atZ] at site
  exact site

end Lachesis.SparseAttention.Tree
