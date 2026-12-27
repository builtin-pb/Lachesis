import Kernels.SparseAttention.MemorySpanRank

/-! # Copies and consecutive SM100 products have no intervening writer -/

namespace Lachesis.SparseAttention.Memory
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c : Fin k.nctas}
    {i j u h z r p I : Nat}
    (O : Order H) (life : Lifetime H) (vis : Visit k c 0 0 (tasks k H.runs c) r p I)
    (W : Mma.VisitWitness H c r p I)

include O life vis

theorem last_copy (hj : j < tiles k r) (hi : i < 18) :
    Layout.Between H.X ((W.events.copies i).event 1) ((W.events.scores j i).event 0) := by
  have first := W.events.cp i hi
  have last := W.events.qk j hj i hi
  have hw := issuer H c
  have a := copy_index (w := W.issue) W.stamp hi
  have b := score_index (w := W.issue) W.stamp hj hi
  rw [← W.events.cpIndex _ hi] at a
  rw [← W.events.qkIndex _ hj _ hi] at b
  apply Mma.between
  intro l hit
  rw [Exec.In,Exec.fp,first.write] at hit
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_rectangle.mp hit
  have inside : Layout.qCol i ≤ Layout.qCol i+y ∧ Layout.qCol i+y < Layout.qCol i+8 := by omega
  have cell : Loc.cell c x (Layout.qCol i+y) ∈ rectangle c (Layout.qCol i) 128 8 :=
    cell_rectangle.mpr ⟨rfl,hx,inside⟩
  have src := a.matrix O.clock vis hw.1 first.head first.write cell (.copy hw hi inside)
  have dst := b.matrix O.clock vis hw.1 last.head last.a cell (.query hw hj hi inside)
  have := Layout.q_range hi
  let R := Query.ranked (c := c) (h := x) (z := Layout.qCol i+y) O life (by omega)
  exact R.last (i := 2*p) (j := 2*p+1)
    (Query.write hw hi inside src) (Query.read hw hj hi dst)
    (by rw [Exec.Writes,last.a,Exec.acc?,last.a];nofun) R.adjacent

theorem last_score (hj : j < tiles k r) (hi : i < 18) (nz : i ≠ 0) :
    Layout.Between H.X ((W.events.scores j (i-1)).write (i-1 != 0))
      ((W.events.scores j i).event 2) := by
  have first := W.events.qk j hj (i-1) (by omega)
  have last := (W.events.qk j hj i hi).c (by simp [Layout.qk,nz])
  apply Mma.between
  intro l hit
  change H.X.In ((W.events.scores j (i-1)).write (Layout.qk ((I+j)%3) (i-1)).accumulate) l at hit
  rw [Exec.In,Exec.fp,first.result] at hit
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_rectangle.mp ((Layout.mem_dst (.inl rfl)).mp hit)
  have inside : 400 ≤ 400+y ∧ 400+y < 464 := by omega
  let R := ScoreCell.ranked (c := c) (h := x) O life inside
  have src := score_write O.clock vis W hj (show i-1 < 18 by omega) hx inside
  have dst := score_read O.clock vis W hj hi nz hx inside
  exact R.last (i := 2*(19*(I+j)+(i-1))+1) (j := 2*(19*(I+j)+i)) src dst
    (by rw [Exec.Writes,last,Exec.acc?,last];nofun) (by intros _ _ _ _ _ _;omega)

theorem last_product (hj : j < tiles k r) (hu : u < 2) (hi : i < 4) (nz : i ≠ 0) :
    Layout.Between H.X ((W.events.values j u (i-1)).write (j != 0 || i-1 != 0))
      ((W.events.values j u i).event 2) := by
  have first := W.events.pv j hj u hu (i-1) (by omega)
  have active : (j != 0 || i != 0) = true := by simp [nz]
  have last := (W.events.pv j hj u hu i hi).c active
  apply Mma.between
  intro l hit
  change H.X.In ((W.events.values j u (i-1)).write
    (Layout.pv ((I+j)%3) u (i-1) (j != 0 || i-1 != 0)).accumulate) l at hit
  rw [Exec.In,Exec.fp,first.result] at hit
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_rectangle.mp ((Layout.mem_dst (.inr rfl)).mp hit)
  have inside : 128*u ≤ 128*u+y ∧ 128*u+y < 128*u+128 := by omega
  let R := ProductCell.ranked (c := c) (h := x) O life (show 128*u+y < 256 by omega)
  have src := product_write O.clock vis W hj hu (show i-1 < 4 by omega) hx inside
  have dst := product_read O.clock vis W hj hu hi active hx inside
  exact R.last (i := 2*(5*(I+j)+(i-1))+1) (j := 2*(5*(I+j)+i)) src dst
    (by rw [Exec.Writes,last,Exec.acc?,last];nofun) (by intros _ _ _ _ _ _;omega)

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.last_copy
#print axioms Lachesis.SparseAttention.Memory.last_score
#print axioms Lachesis.SparseAttention.Memory.last_product
