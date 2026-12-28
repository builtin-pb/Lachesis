import Kernels.FA4Backward.Main.FinalAddress

/-! # TMEM addresses and the layout of one 16 KiB spill

The same register 2554 supplies the base for all 32 vector stores.
Every group of 128 threads writes four consecutive values per thread,
then advances the destination by 2048 bytes. The low bits of the
address at 2800 are built differently from those at 2852. -/

namespace Lachesis.Backward.Main.Final
open Front Setup Script Lachesis.Flow

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {S : Launches} {t : S.Thread} {D : Setup S}

variable {x : Grad} {s j : Nat}

def column (t : S.Thread) (x : Grad) (s : Nat) :=
  (if x = .v then 128 else 384) + 64*group t + 32*s

def region (x : Grad) := if x = .v then 50176 else 17408
def src (t : S.Thread) (x : Grad) := 16384*group t + region x
def start (t : S.Thread) := base t + 16384*group t
def ptr (t : S.Thread) := start t + tid t%128*16
def offset (t : S.Thread) (x : Grad) (j : Nat) :=
  src t x + tid t%128*16 + 2048*j

def bid (t : S.Thread) : BarId := ⟨group t + 1,by unfold group; omega⟩

theorem column_bound (t : S.Thread) (x : Grad) (hs : s < 2) : column t x s + 32 ≤ 512 := by
  unfold column group
  split <;> omega

theorem src_ok (t : S.Thread) (x : Grad) :
    src t x + 16384 ≤ 231424 ∧ src t x % 16 = 0 := by
  unfold src group region
  split <;> omega

theorem reach (t : S.Thread) (x : Grad) (hj : j < 8) :
    offset t x j + 16 ≤ 231424 ∧ offset t x j % 16 = 0 := by
  have := src_ok t x
  unfold offset; omega

theorem disp (h : Active D t) (x : Grad) (hj : j < 8) :
    ofInt 32 ((ptr t : Int) + ↑(region x+2048*j)) = base t + offset t x j := by
  have := (reach t x hj).1
  exact ofInt_add (by unfold ptr start offset src; omega) (h.shared_lt (by omega))

theorem group_base (h : Active D t) :
    AluOp.apply (.add 32) [base t,16384*group t] = start t :=
  Nat.mod_eq_of_lt (h.shared_lt (p:=16384*group t) (by unfold group; omega))

theorem source (h : Active D t) (x : Grad) :
    AluOp.apply (.add 32) [start t,region x] = base t + src t x := by
  have := (src_ok t x).1
  rw [a_add,start,Nat.add_assoc]
  exact Nat.mod_eq_of_lt (h.shared_lt (p:=src t x) (by omega))

theorem store_base (h : Active D t) :
    AluOp.apply (.add 32) [start t,tid t%128*16] = ptr t := by
  unfold ptr start
  rw [a_add,Nat.add_assoc]
  exact Nat.mod_eq_of_lt (h.shared_lt (by unfold group; omega))

/-- At PCs 1615/1617 and again at 2751/2752. -/
theorem select_group (t : S.Thread) :
    AluOp.apply (.and 32) [tid t,128] = group t*128 ∧
    AluOp.apply (.shr 32 false) [group t*128,7] = group t ∧
    AluOp.apply (.shl 32) [group t,14] = 16384*group t := by
  rw [group_tid,a_bit (k:=7) (y:=128) rfl (by decide),a_shr_div (P:=128) rfl,a_shl (P:=16384) rfl]
  omega

theorem test (t : S.Thread) : AluOp.apply (.setp .ne 32 false) [warp t%4,0] =
    ind (warp t%4 ≠ 0) := by
  rw [a_ne,Nat.mod_eq_of_lt (by omega : warp t%4 < 2^32)]
  rfl

theorem vote (t : S.Thread) : ind (warp t%4 ≠ 0) = 0 ↔ warp t%4 = 0 := by simp [ind]

/-- The register values shared by the two gradients at the first
strip of each. Keep the first shift for the different construction
of the second V strip. -/
def shifted (t : S.Thread) := AluOp.apply (.shl 32) [tid t,16]
def common (t : S.Thread) :=
  AluOp.apply (.or 32)
    [AluOp.apply (.and 32) [shifted t,6291456],AluOp.apply (.shl 32) [group t,6]]

set_option maxHeartbeats 4000000 in
private theorem masks : ∀ j < 512,
    let w := j/32
    let g := w/4%2
    let a := AluOp.apply (.shl 32) [j,16]
    let b := AluOp.apply (.and 32) [a,6291456]
    let c := AluOp.apply (.or 32) [b,AluOp.apply (.shl 32) [g,6]]
    let d := AluOp.apply (.or 32) [a,AluOp.apply (.shr 32 false) [j,1]]
    let e := AluOp.apply (.or 32) [d,160]
    AluOp.apply (.or 32) [c,128] = FA4Causal.Act.tcAdr w (128+64*g) ∧
    AluOp.apply (.and 32) [e,6291680] = FA4Causal.Act.tcAdr w (128+64*g+32) ∧
    AluOp.apply (.or 32) [c,384] = FA4Causal.Act.tcAdr w (384+64*g) ∧
    AluOp.apply (.and 32) [AluOp.apply (.shl 32) [j,4],2032] = j%128*16 := by decide +kernel

theorem addresses (h : Active D t) :
    let d := AluOp.apply (.or 32) [shifted t,AluOp.apply (.shr 32 false) [tid t,1]]
    let e := AluOp.apply (.or 32) [d,160]
    AluOp.apply (.or 32) [common t,128] = Reduce.address t (column t .v 0) ∧
    AluOp.apply (.and 32) [e,6291680] = Reduce.address t (column t .v 1) ∧
    AluOp.apply (.or 32) [common t,384] = Reduce.address t (column t .k 0) ∧
    AluOp.apply (.and 32) [AluOp.apply (.shl 32) [tid t,4],2032] = tid t%128*16 :=
  masks _ (D.main_bounds t h.launch).1

theorem next (t : S.Thread) :
    AluOp.apply (.add 32) [Reduce.address t (column t .k 0),32] =
      Reduce.address t (column t .k 1) := by
  simp only [a_add,Reduce.address,FA4Causal.Act.tcAdr,column,group,reduceCtorEq,↓reduceIte]
  omega

end Lachesis.Backward.Main.Final
#print axioms Lachesis.Backward.Main.Final.addresses
