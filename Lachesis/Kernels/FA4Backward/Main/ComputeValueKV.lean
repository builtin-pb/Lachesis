import Kernels.FA4Backward.Main.ComputeValueQuery

/-! # dK and dV for one pack of four query heads

Both use the same sequence of turns. The input planes and the
placement of the accumulator distinguish the two products. -/

namespace Lachesis.Backward.Main.Issuer.Elected
open Front Setup
open Compute (Logged)
open Product.Issued (Linked)

set_option maxHeartbeats 1800000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {pos : Nat → Nat} {y : Cell} {p j s i : Nat} {C : Logged D H} {T : Table}

noncomputable def kv (h : Elected D H t pos) (all : S.prog.Executes H.runs H.X) (x : Grad)
    (hj : j < 2) (hs : s < work D t) (hi : i < 8) : Product.Issued D H j :=
  if x = .v then h.value all hj hs hi else h.key all hj hs hi

theorem kv_layout (h : Elected D H t pos) (all : S.prog.Executes H.runs H.X) (g : Grad)
    (hj : j < 2) (hs : s < work D t) (hi : i < 8) :
    let x := h.kv all g hj hs hi
    x.t = t ∧ x.p.x.m = 256 ∧ x.p.x.d = (if g = .v then 128 else 384) ∧
      x.p.x.accumulate = (if i=0 then s != 0 else true) := by
  cases g <;> exact ⟨rfl,rfl,rfl,rfl⟩

private theorem kv_inputs (h : Elected D H t pos) (all : S.prog.Executes H.runs H.X)
    (cf : Confined D.c D.A.ℓ H.X) (stored : C.Stored T) (hx : y.x ≠ .q) (hl : y.e < 128)
    (hj : j < 2) (hs : s < work D t) (hi : i < 8)
    (yb : y.b = Load.batch D t) (yh : y.h = Load.pack D t/2)
    (yi : y.i = 256*pairX D t+128*j+y.i%128) (label : p = Load.pack D t%2)
    (direct : C.Packed (h.kv all y.x hj hs hi) s (if y.x = .v then 0 else 1) i)
    (cols : (h.kv all y.x hj hs hi).Cols (if y.x = .v then .g else .qt) s 0) :
    let g := if y.x = .v then T.prob else T.ds
    let u := fun k => term D.c y p (128*s+(16*i+k))
    (h.kv all y.x hj hs hi).Inputs (y.i%128) y.e
      (fun k => g y.b (u k).h (u k).i (u k).j)
      (fun k => Backward.operand D.c D.A.ℓ y (u k)) := by
  have hr : y.i%128 < 128 := by omega
  by_cases val : y.x = .v
  · simp only [kv,ite_eq_left val] at direct cols
    have action : h.kv all y.x hj hs hi = h.value all hj hs hi := ite_eq_left val
    rw [action]
    obtain ⟨u,hu,bu,col⟩ := cols (y.e/64) (by omega)
    have seen := (h.value all hj hs hi).seen
    refine Product.Issued.key_args (h.value all hj hs hi) T (s:=s) (i:=i)
      hx hj hr yb yh yi label ?_ ?_
    · simp only [ite_eq_left val]
      exact direct.row all stored h.even hs hj hi (by decide) rfl rfl _ hr
    simp only [ite_eq_left val]
    exact Product.Observed.kv_cols (f:=.g) (a:=0) (acc:=if i=0 then s != 0 else true)
      seen h.active hu h.even bu (Compute.tile_lt hs) hi all cf (.inl rfl) col hl
  simp only [kv,ite_eq_right val] at direct cols
  have action : h.kv all y.x hj hs hi = h.key all hj hs hi := ite_eq_right val
  rw [action]
  obtain ⟨u,hu,bu,col⟩ := cols (y.e/64) (by omega)
  have seen := (h.key all hj hs hi).seen
  refine Product.Issued.key_args (h.key all hj hs hi) T (s:=s) (i:=i)
    hx hj hr yb yh yi label ?_ ?_
  · simp only [ite_eq_right val]
    exact direct.row all stored h.even hs hj hi (by decide) rfl rfl _ hr
  simp only [ite_eq_right val]
  exact Product.Observed.kv_cols (f:=.qt) (a:=256) (acc:=if i=0 then s != 0 else true)
    seen h.active hu h.even bu (Compute.tile_lt hs) hi all cf (.inr rfl) col hl

theorem kv_piece (h : Elected D H t pos) (all : S.prog.Executes H.runs H.X)
    (cf : Confined D.c D.A.ℓ H.X) (stored : C.Stored T)
    (hy : y.Valid D.c) (hx : y.x ≠ .q) (hp : p ∈ labels D.c y)
    (hj : j < 2) (rank : j = y.i%256/128) (idx : block t+j = writer D.c y p)
    (edges : Linked (n:=work D t) (fun _ hs _ hi => h.kv all y.x hj hs hi))
    (src : ∀ s (hs : s < work D t) i (hi : i < 8),
      C.Packed (h.kv all y.x hj hs hi) s (if y.x = .v then 0 else 1) i ∧
      (h.kv all y.x hj hs hi).Cols (if y.x = .v then .g else .qt) s 0) :
    Partial D.c D.A.ℓ T y p
      ((h.kv all y.x hj (show work D t-1 < work D t by have := h.active.tiles.1; omega)
        (by decide : 7 < 8)).result (y.i%128) y.e) := by
  have hl := hy.2.2.2
  obtain ⟨_,size,batch,head,row,label⟩ := key_coords hy hx hp (t:=t) (by rwa [← rank])
  rw [← rank] at row
  refine edges.partial_result (t:=t) (d:=if y.x = .v then 128 else 384) (m:=256)
    T y p h.active.tiles.1 (by omega) hl size
    (fun _ hs _ hi => h.kv_layout all y.x hj hs hi) ?_
  intro s hs i hi
  exact kv_inputs h all cf stored hx hl hj hs hi batch head row label
    (src s hs i hi).1 (src s hs i hi).2

end Lachesis.Backward.Main.Issuer.Elected
#print axioms Lachesis.Backward.Main.Issuer.Elected.kv_piece
