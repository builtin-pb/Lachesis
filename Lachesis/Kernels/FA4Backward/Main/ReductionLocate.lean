import Kernels.FA4Backward.Main.ReductionCensus
import Kernels.FA4Backward.Main.ReductionFeed

/-! # One destination byte identifies the accumulator and its label

A single strip can contain real and padded rows. Interpret every
word through the same allocation table, before using the host
freshness guarantees to identify the cell. -/

namespace Lachesis.Backward.Main.Reduction
open Front Setup

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {y z : Cell} {x : Grad} {q p a k j : Nat} {e o : H.E}
  {ls ws : List Loc} {l : Loc} {v old : Val}

theorem Strip.bounds (b : Strip D t x q p a k) :
    D.c.base (.accum x) ≤ a ∧ a+4*k ≤ D.c.base (.accum x)+D.c.bytes (.accum x) := by
  obtain ⟨h,_,guarded⟩ := b
  split at guarded
  next hx =>
    subst x
    obtain ⟨_,_,rfl,i,s,hi,hs,rfl,rfl⟩ := guarded
    obtain ⟨lo,up,_⟩ := Reduce.inside h hi hs
    exact ⟨lo,up⟩
  next hx =>
    obtain ⟨_,_,_,_,rfl,s,hs,rfl,rfl⟩ := guarded
    obtain ⟨lo,up,_⟩ := Final.inside h hx hs
    exact ⟨lo,up⟩

theorem Strip.window (b : Strip D t x q p a k) (hj : j < k) :
    ∃ ws, bytesAt D.A.ℓ (a+4*j) 4 = some ws ∧
      Bulk.word (D.localBytes t a (4*k)) j = ws.map (some 1,·) := by
  obtain ⟨lo,up⟩ := b.bounds
  obtain ⟨_,_,all,_⟩ := D.inv.buffer_bytes D.ls D.adm
    (x:=.accum x) (o:=a-D.c.base (.accum x)) (by omega : 0 < 4*k) (by omega)
  obtain ⟨_,ws,sub,_⟩ := D.inv.buffer_bytes D.ls D.adm
    (x:=.accum x) (o:=a+4*j-D.c.base (.accum x)) (by decide : 0 < 4) (by omega)
  rw [Nat.add_sub_of_le lo] at all
  rw [Nat.add_sub_of_le (lo.trans (Nat.le_add_right a (4*j)))] at sub
  exact ⟨ws,sub,word b.1 all hj sub⟩

theorem same (D : Setup S) (hy : y.Valid {D.c with keys := D.c.padded .k})
    (hz : z.Valid {D.c with keys := D.c.padded .k})
    (left : bytesAt D.A.ℓ (accumulator D.c y) 4 = some ls)
    (right : bytesAt D.A.ℓ (accumulator D.c z) 4 = some ws)
    (hl : l ∈ ls) (hr : l ∈ ws) : y = z := by
  obtain ⟨lo,up⟩ := Layout.accumulator_range D.inv.sizes hy
  obtain ⟨lo',up'⟩ := Layout.accumulator_range D.inv.sizes hz
  rw [← Nat.add_sub_of_le lo] at left
  rw [← Nat.add_sub_of_le lo'] at right
  obtain ⟨eq,a,b⟩ := D.inv.fresh_overlap (x:=.accum y.x) (y:=.accum z.x)
    (o:=accumulator D.c y-D.c.base (.accum y.x))
    (p:=accumulator D.c z-D.c.base (.accum z.x))
    rfl (by omega) (by omega) left right hl hr
  apply Layout.accumulator_unique D.inv.sizes hy hz (Buffer.accum.inj eq)
  rw [eq] at lo a b
  unfold Front.Apart
  omega

theorem Strip.pin (b : Strip D t x q p a k) (hj : j < k)
    (ev : H.X.ev e = .unit o (Bulk.update (D.localBytes t a (4*k)) add v old j))
    (hy : y.Valid {D.c with keys := D.c.padded .k})
    (bytes : bytesAt D.A.ℓ (accumulator D.c y) 4 = some ls)
    (hl : l ∈ ls) (hit : H.X.In e (none,l)) :
    y.x = x ∧ q ∈ labels D.c y ∧ writer D.c y q = block t ∧
      accumulator D.c y = a+4*j ∧
      Bulk.word (D.localBytes t a (4*k)) j = ls.map (some 1,·) ∧
      H.X.fp e = ls.map (none,·) := by
  obtain ⟨z,hx,hz,lab,own,addr⟩ := b.cell hj
  obtain ⟨ws,sub,raw⟩ := b.window hj
  have fp : H.X.fp e = ws.map (none,·) := by
    rw [(Bulk.update_mem ev).2.2,raw,← b.1.launch,D.inv.mapped_bytes D.ls sub]
  rw [Exec.In,fp] at hit
  obtain ⟨b',mem,eq⟩ := List.mem_map.mp hit
  obtain rfl := (Prod.mk.inj eq).2
  rw [← addr] at sub
  obtain rfl := same D hy hz bytes sub hl mem
  obtain rfl := Option.some.inj (bytes.symm.trans sub)
  exact ⟨hx,lab,own,addr,raw,fp⟩

end Lachesis.Backward.Main.Reduction
#print axioms Lachesis.Backward.Main.Reduction.Strip.pin
