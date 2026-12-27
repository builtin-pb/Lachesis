import Kernels.SparseAttention.MemoryLastScore

/-! # The previous PV result, rescale load, rescale store, and first PV read -/

namespace Lachesis.SparseAttention.Memory
open Front Progress Lachesis.SparseAttention.Mma

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c : Fin k.nctas}
    {j l e b h r p I z : Nat}
    (O : Order H) (life : Lifetime H) (vis : Visit k c 0 0 (tasks k H.runs c) r p I)
    (W : VisitWitness H c r p I)
    {F : Soft.Family k H.runs c r I} (st : F.Stamped H.AtTick)

include vis O in
theorem value_result (hj : j < tiles k r) (he : e < 512) (hh : h < 128) :
    ProductCell H c h (cellCol e) (W.events.result j e) (10*(I+j)+7) := by
  have src := product_write O.clock vis W hj (show e/256 < 2 by omega)
    (show 3 < 4 by decide) hh
    (show 128*(e/256) ≤ cellCol e ∧ cellCol e < 128*(e/256)+128 by unfold cellCol;omega)
  rw [show 10*(I+j)+7 = 2*(5*(I+j)+3)+1 by omega]
  rw [show (j != 0 || (3:Nat) != 0) = true by simp] at src
  exact src

include vis O in
theorem value_start (hj : j < tiles k r) (nz : 0 < j) (he : e < 512) (hh : h < 128) :
    ProductCell H c h (cellCol e) (W.events.start j e) (10*(I+j)) := by
  have dst := product_read O.clock vis W hj (show e/256 < 2 by omega)
    (show 0 < 4 by decide) (by simp [Nat.ne_of_gt nz]) hh
    (show 128*(e/256) ≤ cellCol e ∧ cellCol e < 128*(e/256)+128 by unfold cellCol;omega)
  rw [show 10*(I+j) = 2*(5*(I+j)+0) by omega]
  exact dst

include vis O life st

theorem last_scale (hj : j < tiles k r) (nz : 0 < j) (hb : b < 2) (hh : h < 64)
    (yes : ((F.lane b h).stage j).tile.moves = true) (he : e < 512) :
    let off := Soft.oldPV j+6+5*(cellCol e/32)
    let s := (F.lane b h).stage j
    ToLoad H.X (LastCell H.X) (W.events.result (j-1) e) (F.thread b h) (s.send.pos off) (cellCol e) ∧
    FromStore H.X (LastCell H.X) (W.events.start j e) (F.thread b h) (s.send.pos (off+3)) (cellCol e) := by
  intro off s
  have step := (F.valid _ hb _ hh).steps _ hj
  have stamps := ((st _ hb _ hh).steps _ hj).2
  have lo := Mma.tagged stamps (step.handoff.previous (Nat.ne_of_gt nz)) rfl
  have hi := Mma.tagged stamps step.handoff.arrive rfl
  have hw : wp (F.thread b h) < 4 := by rw [F.warp hb hh];omega
  have hv := vis
  rw [← F.block _ hb _ hh] at hv
  have box : cellCol e < 256 := by unfold cellCol;omega
  have hi' : (F.thread b h).2.val < 128 := by rw [F.index _ hb _ hh];omega
  have len : Soft.scaleLength j s.tile.moves = 42 := ite_eq_left ⟨Nat.ne_of_gt nz,yes⟩
  unfold s at len
  let R := ProductCell.ranked (c := c) (h := (F.thread b h).2.val) O life box
  constructor
  · intro rd y v head read
    have dst := product_lane (st := false) O.clock hw hv hj nz head read box lo hi
      (step.send.mono (by unfold off;omega))
      (step.send.mono (by change off < _;unfold off;omega))
    have src := value_result O vis W (e := e) (show j-1 < tiles k r by omega) he hi'
    rw [F.block _ hb _ hh] at dst ⊢
    exact R.last (i := 10*(I+(j-1))+7) (j := 10*(I+j-1)+8+Bool.false.toNat) src dst
      (by rw [Exec.Writes,read,Exec.acc?,read];nofun)
      (by intros _ _ _ _ _ _;simp only [Bool.toNat_false] at *;omega)
  · intro wr y n head write
    have src := product_lane (st := true) O.clock hw hv hj nz head write box lo hi
      (step.send.mono (by unfold off;omega))
      (step.send.mono (by change off+3 < _;unfold off;omega))
    have dst := value_start O vis W hj nz he hi'
    rw [F.block _ hb _ hh] at src ⊢
    have last := (W.events.pv j hj (e/256) (by omega) 0 (by decide)).c (by simp [Layout.pv,Nat.ne_of_gt nz])
    exact R.last (i := 10*(I+j-1)+8+Bool.true.toNat) (j := 10*(I+j)) src dst
      (by rw [Events.start,Exec.Writes,last,Exec.acc?,last];nofun)
      (by intros _ _ _ _ _ _;simp only [Bool.toNat_true] at *;omega)

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.last_scale
