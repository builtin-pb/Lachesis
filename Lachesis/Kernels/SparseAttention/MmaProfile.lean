import Kernels.SparseAttention.MmaProfileTurn
import Kernels.SparseAttention.Visit

/-! # The issuer's row in a completed visit -/

namespace Lachesis.SparseAttention
open Front

variable {mark : Nat → MbOp → Prop} {k : KLaunch} {d : KDecoded} {t : Thread k} {rs : List Rec}
    {jobs : List Nat} {r p I s a L m : Nat}

namespace Mma

structure Profile (t : Thread k) (rs : List Rec) (r p I : Nat) where
  items : List Tree.Item
  pos : Nat → Nat
  m : Nat
  tail : Tree
  placed : Tree.Positions rs items pos
  length : items.length = size (tiles k r)
  sites : ∀ i < size (tiles k r),
    Soft.Site items i m (Tree.node (Tree.issueRow k t.1 r p I tail) i)

end Mma

private theorem issueRowsProfile (v : Visit k s a L jobs r p I)
    (tr : Tree.Traced rs mark m (Tree.issueRows k t.1 s a L jobs)) :
    ∃ w : Mma.Profile t rs r p I, Tree.Stamped mark w.items w.pos := by
  induction v with
  | @here r p I raw rest =>
    obtain ⟨xs,pos,n,placed,tr⟩ := tr
    rw [Tree.issueRows] at tr
    obtain ⟨pre,ys,rfl,len,sites,_⟩ :=
      (Mma.drained (by have := two_le_tiles k r; omega : 0 < tiles k r)).take tr
    exact ⟨⟨pre,pos,m,_,placed.left.placed,len,sites⟩,placed.left.stamp⟩
  | @later s a L raw j r p I rest ans _ ih =>
    obtain ⟨xs,pos,n,placed,tr⟩ := tr
    rw [Tree.issueRows,ans] at tr
    obtain ⟨pre,ys,rfl,_,_,tr⟩ :=
      (Mma.drained (by have := two_le_tiles k s; omega : 0 < tiles k s)).take tr
    have tail : Tree.Traced rs mark m (Tree.response t.1 a 256 raw
        (Tree.issueRows k t.1 j (a+1) (L+tiles k s) rest)) :=
      ⟨ys,_,n,placed.right,tr⟩
    exact ih tail.next.next.next

theorem Visit.issuer (v : Visit k t.1 0 0 jobs r p I)
    (tr : Tree.Traced rs mark 0 (Tree.program t jobs))
    (hw : wp t = 8) (he : elected t) : ∃ w : Mma.Profile t rs r p I, Tree.Stamped mark w.items w.pos := by
  unfold Tree.program at tr
  have p := tr.prologue
  rw [Tree.dispatch,ite_eq_right (by omega : ¬ wp t < 4),ite_eq_right (by omega : ¬ wp t < 8),
    Tree.producers,ite_eq_right (by omega : wp t ≠ 9),ite_eq_left hw,
    Tree.issuer,ite_eq_left he] at p
  exact issueRowsProfile v p.next.next.next

end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.Visit.issuer
