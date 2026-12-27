import Kernels.SparseAttention.MemorySpanUse
import Kernels.SparseAttention.MmaProfileVisit

/-! # Per-cell ranks of the matrix accumulator reads and writes -/

namespace Lachesis.SparseAttention.Memory
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c : Fin k.nctas}
    {i j u h z r p I : Nat}
    (clock : Bank.Clock H) (vis : Visit k c 0 0 (tasks k H.runs c) r p I)
    (W : Mma.VisitWitness H c r p I)

theorem issuer (H : History k d) (c : Fin k.nctas) : Issuer (Mma.thread H c) :=
  ⟨Mma.warp H c,Mma.electedThread H c⟩

include clock vis in
theorem score_write (hj : j < tiles k r) (hi : i < 18) (hh : h < 128) (hz : 400 ≤ z ∧ z < 464) :
    ScoreCell H c h z ((W.events.scores j i).write (i != 0)) (2*(19*(I+j)+i)+1) := by
  have idx := score_index (w := W.issue) W.stamp hj hi
  rw [← W.events.qkIndex _ hj _ hi] at idx
  have hit : Loc.cell c h z ∈ Layout.dst c 400 128 :=
    (Layout.mem_dst (.inl rfl)).mpr (cell_rectangle.mpr ⟨rfl,hh,hz⟩)
  have a := W.events.qk j hj i hi
  have role : D (i != 0) none true := .inr ⟨rfl,rfl⟩
  have site := Cell.score (h := h) (p := p) (I := I) (issuer H c) hj hi hz role
  exact ScoreCell.step (issuer H c) hj hi role
    (idx.matrix clock vis (Mma.warp H c) a.head a.result hit site)

include clock vis in
theorem score_read (hj : j < tiles k r) (hi : i < 18) (nz : i ≠ 0)
    (hh : h < 128) (hz : 400 ≤ z ∧ z < 464) :
    ScoreCell H c h z ((W.events.scores j i).event 2) (2*(19*(I+j)+i)) := by
  have idx := score_index (w := W.issue) W.stamp hj hi
  rw [← W.events.qkIndex _ hj _ hi] at idx
  have hit : Loc.cell c h z ∈ Layout.dst c 400 128 :=
    (Layout.mem_dst (.inl rfl)).mpr (cell_rectangle.mpr ⟨rfl,hh,hz⟩)
  have a := W.events.qk j hj i hi
  have role : D (i != 0) (some .acc) false := .inl ⟨rfl,rfl,by simp [nz]⟩
  have site := Cell.score (h := h) (p := p) (I := I) (issuer H c) hj hi hz role
  exact ScoreCell.step (issuer H c) hj hi role
    (idx.matrix clock vis (Mma.warp H c) a.head (a.c (by simp [Layout.qk,nz])) hit site)

include clock vis in
theorem product_write (hj : j < tiles k r) (hu : u < 2) (hi : i < 4)
    (hh : h < 128) (hz : 128*u ≤ z ∧ z < 128*u+128) :
    ProductCell H c h z ((W.events.values j u i).write (j != 0 || i != 0)) (2*(5*(I+j)+i)+1) := by
  have idx := product_index (w := W.issue) W.stamp hj hu hi
  rw [← W.events.pvIndex _ hj _ hu _ hi] at idx
  have hit : Loc.cell c h z ∈ Layout.dst c (128*u) 256 :=
    (Layout.mem_dst (.inr rfl)).mpr (cell_rectangle.mpr ⟨rfl,hh,hz⟩)
  have a := W.events.pv j hj u hu i hi
  have role : D (j != 0 || i != 0) none true := .inr ⟨rfl,rfl⟩
  have site := Cell.product (h := h) (p := p) (I := I) (issuer H c) hj hi hu hz role
  exact ProductCell.step (issuer H c) hj hi hz role
    (idx.matrix clock vis (Mma.warp H c) a.head a.result hit site)

include clock vis in
theorem product_read (hj : j < tiles k r) (hu : u < 2) (hi : i < 4)
    (active : (j != 0 || i != 0) = true) (hh : h < 128) (hz : 128*u ≤ z ∧ z < 128*u+128) :
    ProductCell H c h z ((W.events.values j u i).event 2) (2*(5*(I+j)+i)) := by
  have idx := product_index (w := W.issue) W.stamp hj hu hi
  rw [← W.events.pvIndex _ hj _ hu _ hi] at idx
  have hit : Loc.cell c h z ∈ Layout.dst c (128*u) 256 :=
    (Layout.mem_dst (.inr rfl)).mpr (cell_rectangle.mpr ⟨rfl,hh,hz⟩)
  have a := W.events.pv j hj u hu i hi
  have role : D (j != 0 || i != 0) (some .acc) false := .inl ⟨rfl,rfl,active⟩
  have site := Cell.product (h := h) (p := p) (I := I) (issuer H c) hj hi hu hz role
  exact ProductCell.step (issuer H c) hj hi hz role
    (idx.matrix clock vis (Mma.warp H c) a.head (a.c active) hit site)

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.score_write
#print axioms Lachesis.SparseAttention.Memory.product_write
