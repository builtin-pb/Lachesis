import Kernels.FA4Backward.Main.ComputeValuePartial

/-! # Read-from obligations for the accumulator

Between consecutive multiplies only their common cells matter.
The issuer, output base, size and accumulation flag come from
the selected instructions and are independent of these edges. -/

namespace Lachesis.Backward.Main.Product.Issued
open Front Setup Exec

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {j n d m r : Nat} {x y : Issued D H j}

/-- The later issue consumes the earlier issue's writes wherever
the footprints meet. -/
def Feeds (x y : Issued D H j) : Prop :=
  ∀ w e, H.X.issueOf w = some x.o → H.X.issueOf e = some y.o →
    H.X.Writes w → H.X.Reads e → ∀ l, H.X.In w l → H.X.In e l → H.X.rf w l e

theorem Feeds.follows (edge : x.Feeds y) (same : x.t = y.t)
    (rows : x.p.x.m = y.p.x.m) (col : x.p.x.d = y.p.x.d)
    (enabled : y.p.x.accumulate = true) : Follows x y := by
  have loc := congrArg block same
  refine ⟨loc,rows,col,enabled,?_⟩
  intro w e a wr rd l hit
  have fw : H.X.fp w = outFp x.t j x.p.x := by
    rw [fp_unit wr]; exact out_map _ _ _
  have fr : H.X.fp e = outFp y.t j y.p.x := by
    rw [fp_unit rd]; exact out_map _ _ _
  rw [sameOutput x.active y.active loc x.ready.layout y.ready.layout rows col] at fw
  exact edge w e (by rw [Exec.issueOf,wr]) (by rw [Exec.issueOf,rd])
    (by rw [Writes,acc?,wr]; rfl) (by rw [Reads,acc?,rd]; rfl)
    l (by rwa [In,fw]) (by rwa [In,fr])

/-- The two kinds of dependency in a chain of eight-chunk bundles. -/
def Linked (f : ∀ s, s < n → ∀ i, i < 8 → Issued D H j) : Prop :=
  (∀ s hs i (hi : i < 7), (f s hs i (by omega)).Feeds (f s hs (i+1) (by omega))) ∧
  ∀ s (hs : s+1 < n), (f s (by omega) 7 (by decide)).Feeds (f (s+1) hs 0 (by decide))

private theorem extend {α : Type} (pos : 0 < n) (f : ∀ s, s < n → ∀ i, i < 8 → α) :
    ∃ xs : Nat → Nat → α, ∀ s hs i hi, xs s i = f s hs i hi := by
  refine ⟨fun s i => if h : s<n ∧ i<8 then f s h.1 i h.2 else f 0 pos 0 (by decide),?_⟩
  intro s hs i hi
  exact dif_pos ⟨hs,hi⟩

theorem Linked.partial_result {f : ∀ s, s < n → ∀ i, i < 8 → Issued D H j}
    (edges : Linked f) (T : Table) (a : Cell) (p : Nat) (pos : 0 < n)
    (hr : r < m/2) (hl : a.e < 128) (size : depth D.c a = n)
    (layout : ∀ s hs i hi,
      let x := f s hs i hi
      x.t = t ∧ x.p.x.m = m ∧ x.p.x.d = d ∧
        x.p.x.accumulate = (if i=0 then s != 0 else true))
    (inputs : ∀ s hs i hi,
      let g := if a.x = .v then T.prob else T.ds
      let z := fun k => term D.c a p (128*s+(16*i+k))
      (f s hs i hi).Inputs r a.e (fun k => g a.b (z k).h (z k).i (z k).j)
        (fun k => Backward.operand D.c D.A.ℓ a (z k))) :
    Partial D.c D.A.ℓ T a p ((f (n-1) (by omega) 7 (by decide)).result r a.e) := by
  obtain ⟨xs,atStep⟩ := extend pos f
  have grid (s : Nat) (hs : s < n) (i : Nat) (hi : i < 8) :
      (xs s i).t = t ∧ (xs s i).p.x.m = m ∧ (xs s i).p.x.d = d ∧
        (xs s i).p.x.accumulate = (if i=0 then s != 0 else true) := by
    rw [atStep s hs i hi]
    exact layout s hs i hi
  rw [← atStep (n-1) (by omega) 7 (by decide),← size]
  refine Issued.partial_result xs T a p (by omega) ?_ hl ?_ ?_ ?_ ?_
  · intro s hs i hi
    rw [(grid s (by omega) i hi).2.1]
    exact hr
  · exact (grid 0 pos 0 (by decide)).2.2.2
  · intro s hs i hi
    obtain ⟨left,rows,col,_⟩ := grid s (by omega) i (by omega)
    obtain ⟨right,height,dst,acc⟩ := grid s (by omega) (i+1) (by omega)
    refine Feeds.follows ?_ (left.trans right.symm) (rows.trans height.symm)
      (col.trans dst.symm) (acc.trans (ite_eq_right (by omega)))
    rw [atStep s (by omega) i (by omega),atStep s (by omega) (i+1) (by omega)]
    exact edges.1 s (by omega) i hi
  · intro s hs
    obtain ⟨left,rows,col,_⟩ := grid s (by omega) 7 (by decide)
    obtain ⟨right,height,dst,acc⟩ := grid (s+1) (by omega) 0 (by decide)
    refine Feeds.follows ?_ (left.trans right.symm) (rows.trans height.symm)
      (col.trans dst.symm) acc
    rw [atStep s (by omega) 7 (by decide),atStep (s+1) (by omega) 0 (by decide)]
    exact edges.2 s (by omega)
  intro s hs i hi
  rw [atStep s (by omega) i hi]
  exact inputs s (by omega) i hi

end Lachesis.Backward.Main.Product.Issued
#print axioms Lachesis.Backward.Main.Product.Issued.Linked.partial_result
