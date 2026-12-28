import Kernels.FA4Backward.Main.ComputeValueKV
import Kernels.FA4Backward.Main.ComputeValueLast

/-! # From gradient-product writes to one consuming tcLd

The remaining edges refer to the actual rank and instruction
selected by the label. Address reuse makes the position of that
instruction essential, especially for dQ. -/

namespace Lachesis.Backward.Main.Compute.Logged
open Front Setup
open Issuer (Elected)
open Product.Issued (Linked)

set_option maxHeartbeats 1600000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {H : History S} {T : Table} {C : Logged D H}
  {all : S.prog.Executes H.runs H.X} {t : S.Thread} {y : Cell} {p j : Nat}

structure GradientEdges (C : Logged D H) (all : S.prog.Executes H.runs H.X) : Prop where
  query : ∀ t pos (h : Elected D H t pos) j (hj : j < 2) m (hm : m < work D t),
    Linked (n:=2) (fun _ hs _ hi => h.query all hj hm hs hi) ∧
    ∀ s (hs : s < 2) i (hi : i < 8),
      C.Across (h.query all hj hm hs hi) m s i ∧ (h.query all hj hm hs hi).Cols .kt m 0
  key : ∀ t pos (h : Elected D H t pos) j (hj : j < 2) (x : Grad), x ≠ .q →
    Linked (n:=work D t) (fun _ hs _ hi => h.kv all x hj hs hi) ∧
    ∀ s (hs : s < work D t) i (hi : i < 8),
      C.Packed (h.kv all x hj hs hi) s (if x = .v then 0 else 1) i ∧
      (h.kv all x hj hs hi).Cols (if x = .v then .g else .qt) s 0

def slot (y : Cell) (b : Nat) : Loc :=
  if y.x = .q then .cell b (Strips.queryWord y/4%128) (64+y.e%64)
  else .cell b (y.i%128) ((if y.x = .v then 128 else 384)+y.e)

def FromResult (x : Product.Issued D H j) (e : H.E) (l : Loc) : Prop :=
  ∀ w z, H.X.ev w = .unit x.o ⟨outFp x.t j x.p.x,.write .weak z⟩ →
    H.X.rf w (some 1,l) e

def Terminal (D : Setup S) (H : History S) (all : S.prog.Executes H.runs H.X)
    (y : Cell) (p : Nat) (e : H.E) : Prop :=
  ∀ t pos (h : Elected D H t pos) j (hj : j < 2), block t+j = writer D.c y p →
    let loc := slot y (writer D.c y p)
    if y.x = .q then ∀ m (hm : m < work D t), m = y.i/32-firstQuery D.c (256*p)/32 →
      FromResult (h.query all hj hm (by decide : 1 < 2) (by decide : 7 < 8)) e loc
    else FromResult (h.kv all y.x hj
      (show work D t-1 < work D t by have := h.active.tiles.1; omega)
      (by decide : 7 < 8)) e loc

theorem GradientEdges.receive (edges : C.GradientEdges all) (hc : S.prog.Complete H.runs)
    (cf : Confined D.c D.A.ℓ H.X) (stored : C.Stored T)
    (ht : Active D t) (hy : y.Valid D.c) (hp : p ∈ labels D.c y)
    (owner : writer D.c y p = block t) {e o : H.E} {v : Val}
    (read : H.X.ev e = .unit o ⟨[(some 1,slot y (block t))],.read .weak (.feed .tmem) v⟩)
    (src : Terminal D H all y p e) (fallback : Nat) :
    Partial D.c D.A.ℓ T y p (v.loaded 4 fallback % 2^32) := by
  obtain ⟨u,pos,loc,h⟩ := Issuer.sender ht all hc
  let j := block t%2
  have hj : j < 2 := by unfold j; omega
  have idx : block u+j = writer D.c y p := by unfold j; omega
  have rank := Issuer.writer_rank D hy hp
  rw [owner] at rank
  have final := src u pos h j hj idx
  dsimp only at final
  rw [owner] at final
  by_cases hx : y.x = .q
  · rw [ite_eq_left hx] at rank final
    change j = _ at rank
    let m := y.i/32-firstQuery D.c (256*p)/32
    have hm : m < work D u := (Issuer.query_coords hy hx hp (t:=u) (by rwa [← rank])).2.1
    obtain ⟨chain,inputs⟩ := edges.query u pos h j hj m hm
    have result := h.query_piece all cf stored hy hx hp hj rank idx hm rfl chain inputs
    let x := h.query all hj hm (by decide : 1 < 2) (by decide : 7 < 8)
    have site := x.query_slot y hy.2.2.2 rfl
    have byRank : block x.t+j = block t := idx.trans owner
    rw [byRank] at site
    have feed : FromResult x e (slot y (block t)) := final m hm rfl
    rw [slot,ite_eq_left hx] at read feed
    rw [x.received site read feed fallback]
    exact result
  rw [ite_eq_right hx] at rank final
  change j = _ at rank
  obtain ⟨chain,inputs⟩ := edges.key u pos h j hj y.x hx
  have result := h.kv_piece all cf stored hy hx hp hj rank idx chain inputs
  have last : work D u-1 < work D u := by have := h.active.tiles.1; omega
  let x := h.kv all y.x hj last (by decide : 7 < 8)
  obtain ⟨who,wide,dst,_⟩ := h.kv_layout all y.x hj last (by decide : 7 < 8)
  have site := x.key_slot y hy.2.2.2 wide dst
  have byRank : block x.t+j = block t := by
    change x.t = u at who
    rw [who,idx,owner]
  rw [byRank] at site
  rw [slot,ite_eq_right hx] at read final
  rw [x.received site read final fallback]
  exact result

end Lachesis.Backward.Main.Compute.Logged
#print axioms Lachesis.Backward.Main.Compute.Logged.GradientEdges.receive
