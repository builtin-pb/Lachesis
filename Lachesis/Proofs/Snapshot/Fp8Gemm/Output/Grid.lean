import Proofs.Snapshot.Fp8Gemm.Contract
import Proofs.Kit.Barriers.Dispatch.Traversal

/-! # Tiles and clusters

A cluster is a pair of even grid coordinates, the corner of its two by two CTAs. A CTA works on one half tile: the
corner, exchanged when clusters are numbered along `N` first, plus the CTA's place in its own cluster. Different corners
or places are different half tiles, and each lies within the numbers a register holds. -/
namespace Lachesis.Gemm.Output
open Front

/-- The half tile, row then column, of a corner and a place. -/
def tile (swap : Bool) (x y ox oy : Nat) : Nat × Nat := if swap then (y+ox,x+oy) else (x+ox,y+oy)

theorem tile_inj {swap : Bool} {x y ox oy x' y' ox' oy' : Nat} (hx : x%2 = 0) (hy : y%2 = 0) (hx' : x'%2 = 0) (hy' : y'%2 = 0)
    (ho : ox < 2 ∧ oy < 2 ∧ ox' < 2 ∧ oy' < 2) (eq : tile swap x y ox oy = tile swap x' y' ox' oy') :
    x = x' ∧ y = y' ∧ ox = ox' ∧ oy = oy' := by
  unfold tile at eq
  cases swap <;> simp only [Bool.false_eq_true,ite_true,ite_false,Prod.mk.injEq] at eq <;> omega

/-- The exchange, as the kernel computes it: halves by a multiply-high, their difference doubled and added. -/
theorem exchange {x y : Nat} (hx : x < 2^31) (hy : y < 2^31) :
    (AluOp.madLo 32).apply [(AluOp.sub 32).apply
      [AluOp.selp.apply [y,(AluOp.shr 32 false).apply [(AluOp.mulHi 32 false).apply [y,2^31],0],(AluOp.setp .eq 32 false).apply [2,1]],
       AluOp.selp.apply [x,(AluOp.shr 32 false).apply [(AluOp.mulHi 32 false).apply [x,2^31],0],(AluOp.setp .eq 32 false).apply [2,1]]],
      2,x] = 2*(y/2) + x%2 := by
  have half (z : Nat) (hz : z < 2^31) : AluOp.selp.apply
      [z,(AluOp.shr 32 false).apply [(AluOp.mulHi 32 false).apply [z,2^31],0],(AluOp.setp .eq 32 false).apply [2,1]] = z/2 := by
    simp only [AluOp.apply,product,Cmp.on,Cmp.test,ofInt]
    norm_num
    omega
  rw [half x hx,half y hy]
  simp only [AluOp.apply,ofInt]
  norm_num
  omega

variable {ℓ : KLaunch} {d : KDecoded} {a b c u u' C C' raw x y : Nat}

/-- Cluster `C` has its first CTA at `(x,y)`. -/
structure Corner (ℓ : KLaunch) (C x y : Nat) : Prop where
  even : x%2 = 0 ∧ y%2 = 0
  inside : x < ℓ.grid.1 ∧ y < ℓ.grid.2.1
  index : C = linearIndex ℓ.grid (x,y,0)

theorem grid_bounds (h : Host ℓ d a b c) : ℓ.grid.2.2 = 1 ∧ ℓ.grid.1 ≤ 2^24 ∧ ℓ.grid.2.1 ≤ 2^24 := by
  obtain ⟨_,hm,_,hn,_⟩ := h.sizes
  rw [h.grid]
  unfold hostGrid tilesM tilesN
  split <;> refine ⟨rfl,?_,?_⟩ <;> simp only <;> omega

/-- A CTA's place in its cluster. -/
def spot (ℓ : KLaunch) (u : Nat) : Nat × Nat := ((pos ℓ.grid u).1%2,(pos ℓ.grid u).2.1%2)

theorem corner_cta (h : Host ℓ d a b c) (hu : u < ℓ.nctas) :
    Corner ℓ (ℓ.clusters.clu u) ((pos ℓ.grid u).1 - (spot ℓ u).1) ((pos ℓ.grid u).2.1 - (spot ℓ u).2) := by
  obtain ⟨px,py,pz⟩ := pos_lt (e := ℓ.grid) hu
  rw [(grid_bounds h).1] at pz
  have shape : ℓ.clusters.shape = (2,2,1) := h.cluster
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩ <;> simp only [spot] <;> try omega
  rw [Clusters.clu_corner,shape]
  change linearIndex ℓ.grid (_,_,(pos ℓ.grid u).2.2 - (pos ℓ.grid u).2.2 % 1) = _
  rw [show (pos ℓ.grid u).2.2 - (pos ℓ.grid u).2.2 % 1 = 0 by omega]

/-- CTAs of one cluster at one place are one. -/
theorem same_cta (h : Host ℓ d a b c) (hu : u < ℓ.nctas) (hu' : u' < ℓ.nctas) (clu : ℓ.clusters.clu u = ℓ.clusters.clu u')
    (place : spot ℓ u = spot ℓ u') : u = u' := by
  have shape : ℓ.clusters.shape = (2,2,1) := h.cluster
  have rank : ℓ.clusters.rank u = ℓ.clusters.rank u' := by
    unfold Clusters.rank Clusters.place
    rw [shape]
    obtain ⟨p,q⟩ := Prod.mk.inj place
    change linearIndex (2,2,1) ((pos ℓ.grid u).1%2,(pos ℓ.grid u).2.1%2,(pos ℓ.grid u).2.2%1) =
      linearIndex (2,2,1) ((pos ℓ.grid u').1%2,(pos ℓ.grid u').2.1%2,(pos ℓ.grid u').2.2%1)
    rw [p,q,Nat.mod_one,Nat.mod_one]
  have one := Clusters.cta_rank h.admits.tiles hu hu' clu.symm
  have two := Clusters.cta_rank h.admits.tiles hu hu rfl
  exact two.symm.trans ((congrArg _ rank).trans one)

/-- The grid has one layer. -/
theorem third_answer (h : Host ℓ d a b c) (yes : clcAnswer ℓ.clusters raw = some (some C)) : bits raw 48 16 = 0 := by
  obtain ⟨⟨_,_,hz⟩,_⟩ := answer_inside yes
  have bounds := grid_bounds h
  change bits raw 48 16 < ℓ.grid.2.2 at hz
  omega

/-- A successful reply names a cluster by its corner. -/
theorem corner_answer (h : Host ℓ d a b c) (yes : clcAnswer ℓ.clusters raw = some (some C)) :
    Corner ℓ C (bits raw 0 32) (bits raw 32 16) := by
  have fixed : ℓ.clusters.clu C = C := by
    unfold clcAnswer at yes
    dsimp only at yes
    split at yes <;> try contradiction
    split at yes
    · cases yes
    split at yes <;> try contradiction
    rename_i ok
    rw [← Option.some.inj (Option.some.inj yes)]
    exact ok.2.2.2
  obtain ⟨⟨hx,hy,hz⟩,eq⟩ := answer_inside yes
  have bounds := grid_bounds h
  have zero := third_answer h yes
  replace eq : linearIndex ℓ.grid (bits raw 0 32,bits raw 32 16,bits raw 48 16) = C := eq
  replace hx : bits raw 0 32 < ℓ.grid.1 := hx
  replace hy : bits raw 32 16 < ℓ.grid.2.1 := hy
  rw [zero] at eq
  have at_ : pos ℓ.grid C = (bits raw 0 32,bits raw 32 16,0) := by
    rw [← eq]; exact pos_linearIndex hx hy
  have here : C < ℓ.nctas := by
    rw [← eq]; exact linearIndex_lt hx hy (by change 0 < ℓ.grid.2.2; omega)
  have own := corner_cta h here
  rw [fixed] at own
  have back := own.index
  have other := pos_linearIndex (e := ℓ.grid) (p := (_,_,0)) own.inside.1 own.inside.2
  rw [← back,at_] at other
  simp only [spot,at_,Prod.mk.injEq] at other
  exact ⟨by omega,⟨hx,hy⟩,eq.symm⟩

theorem Corner.unique (p : Corner ℓ C x y) (q : Corner ℓ C' x y) : C = C' := p.index.trans q.index.symm

end Lachesis.Gemm.Output
