import Kernels.FA4Backward.Main.LoadBulk
import Kernels.FA4Backward.Main.ReduceBulk
import Kernels.FA4Backward.Main.ReduceTensor

/-! # The dV and dK accumulator strips

Warpgroup 1 covers features 64–127 and warpgroup 2 covers 0–63.
Each issues two 4096-word strips per gradient. The key tile can
include padded rows. `Strips.key` numbers every written word even
in a fully padded tile at rank one. -/

namespace Lachesis.Backward.Main.Final
open Front Setup Script Lachesis.Flow

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {S : Launches} {t : S.Thread} {D : Setup S}

variable {x : Grad} {s j : Nat}

def group (t : S.Thread) := warp t / 4 % 2

def origin (D : Setup S) (t : S.Thread) (x : Grad) :=
  let a := Buffer.accum x
  D.c.base a + (D.c.stride a * (Load.pack D t/2) +
    (D.c.plane a * Load.batch D t + 8192*group t) +
    (32768*pairX D t + 16384*(block t%2)))*4

def dest (D : Setup S) (t : S.Thread) (x : Grad) (s : Nat) :=
  origin D t x + 16384*s

def r2764 (D : Setup S) (t : S.Thread) : Regs :=
  [(1253,origin D t .k),(1248,origin D t .v),(97,base t+328),(38,warp t),(32,base t),(0,tid t)]

theorem group_tid (t : S.Thread) : group t = tid t/128%2 := by
  unfold group warp; omega

theorem dest_eq (D : Setup S) (t : S.Thread) (x : Grad) (s : Nat) :
    dest D t x s = D.c.base (.accum x) + Strips.keyStart D.c x
      (Load.batch D t) (Load.pack D t) (pairX D t) (block t%2) (group t) s := by
  dsimp only [dest,origin,Strips.keyStart]
  ring

theorem inside (h : Active D t) (hx : x ≠ .q) (hs : s < 2) :
    D.c.base (.accum x) ≤ dest D t x s ∧
    dest D t x s + 16384 ≤ D.c.base (.accum x) + D.c.bytes (.accum x) ∧
    dest D t x s < 2^64 ∧ dest D t x s % 16 = 0 := by
  obtain ⟨ht,hb⟩ := Load.grid h
  have hp : pairX D t < D.c.pairs := (D.main_bounds t h.launch).2.1
  have hw := (Layout.key_tile D.inv.sizes hp (Nat.mod_lt (block t) Nat.two_pos)
    (show group t < 2 from Nat.mod_lt _ Nat.two_pos) hs (j:=4095) (by decide)).1
  have hg : Load.pack D t/2 < D.c.groups x := by
    unfold Call.packs at ht
    cases x <;> simp [Call.groups] at hx ⊢ <;> omega
  have sw : D.c.stride (.accum .k) = D.c.stride (.accum x) := by
    cases x <;> first | rfl | exact (hx rfl).elim
  rw [sw] at hw
  have bound := Lachesis.Real.mix_lt (y':=0)
    (Lachesis.Real.mix_lt (y':=0) hw (.inl hg)) (.inl hb)
  change Load.batch D t*D.c.plane (.accum x) +
      (Load.pack D t/2*D.c.stride (.accum x) +
        (32768*pairX D t + 16384*(block t%2) + 8192*group t + 4096*s + 4095)) <
        D.c.batch*D.c.plane (.accum x) + 0 at bound
  have width : D.c.bytes (.accum x) = 4*(D.c.batch*D.c.plane (.accum x)) := by
    change D.c.batch*(4*D.c.plane (.accum x)) = _
    ring
  have last := Layout.end_lt ((D.adm.2.1 D.A (by rw [D.ls]; simp)).2.1)
    D.inv.memory (.accum x)
  rw [dest_eq,width]
  dsimp only [Strips.keyStart]
  rw [width] at last
  refine ⟨by omega,by omega,by omega,?_⟩
  have al := (D.inv.memory.allocated (.accum x)).2.1
  simp only [Call.plane,Call.stride]
  ring_nf
  omega

/-- PCs 1653–1660, including the signed widening at 1658. -/
theorem coordinates (h : Active D t) :
    let a := 32768*pairX D t
    let b := 16384*(block t%2)
    let g := 8192*group t
    AluOp.apply (.cvt 64 32 false) [Load.pack D t/2] = Load.pack D t/2 ∧
    AluOp.apply (.cvt 64 32 false) [Load.batch D t] = Load.batch D t ∧
    AluOp.apply (.shl 32) [pairX D t,15] = a ∧
    AluOp.apply (.shl 32) [block t%2,14] = b ∧
    AluOp.apply (.add 32) [a,b] = a+b ∧
    AluOp.apply (.cvt 64 32 true) [a+b] = a+b ∧
    AluOp.apply (.shl 32) [group t,13] = g ∧
    AluOp.apply (.cvt 64 32 false) [g] = g := by
  obtain ⟨ht,hb⟩ := Load.grid h
  have lim := D.inv.sizes.grid
  have hp : pairX D t < D.c.pairs := (D.main_bounds t h.launch).2.1
  have ub := (Layout.widths D.inv.sizes).2.2.2.2.1
  have hg : group t < 2 := Nat.mod_lt _ Nat.two_pos
  intro a b g
  have small : a+b < 2^31 := by unfold a b; omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [a_cvt]; omega
  · rw [a_cvt]; omega
  · rw [a_shl (P:=32768) rfl]; unfold a; omega
  · rw [a_shl (P:=16384) rfl]; unfold b; omega
  · rw [a_add]; omega
  · change ofInt 64 (toInt 32 (a+b)) = a+b
    rw [signed_nat small]; exact ofInt_nat (by omega)
  · rw [a_shl (P:=8192) rfl]; unfold g; omega
  · rw [a_cvt]; unfold g; omega

/-- Instantiate with V at 1661 and K at 1666. -/
theorem origin_eq (h : Active D t) (hx : x ≠ .q) :
    let a := Buffer.accum x
    let u := D.c.plane a * Load.batch D t + 8192*group t
    let v := D.c.stride a * (Load.pack D t/2) + u
    let j := 32768*pairX D t + 16384*(block t%2)
    AluOp.apply (.madLo 64) [D.c.plane a,Load.batch D t,8192*group t] = u ∧
    AluOp.apply (.madLo 64) [D.c.stride a,Load.pack D t/2,u] = v ∧
    AluOp.apply (.add 64) [v,j] = v+j ∧
    AluOp.apply (.shl 64) [v+j,2] = (v+j)*4 ∧
    AluOp.apply (.add 64) [D.c.base a,(v+j)*4] = origin D t x := by
  have bound := (inside h hx (s:=0) (by decide)).2.2.1
  simp only [dest,origin,a_mad,a_add,a_shl (w:=64) (k:=2) (P:=4) rfl] at bound ⊢
  omega

/-- The address used by each four-byte update within the strip. -/
theorem target (h : Active D t) (hx : x ≠ .q) (hs : s < 2) (hj : j < 4096) :
    let y := Strips.keyCell x (Load.batch D t) (Load.pack D t) (pairX D t)
      (block t%2) (group t) s j
    y.Valid { D.c with keys := D.c.padded .k } ∧ Load.pack D t%2 ∈ labels D.c y ∧
    writer D.c y (Load.pack D t%2) = block t ∧
    accumulator D.c y = dest D t x s + 4*j := by
  obtain ⟨ht,hb⟩ := Load.grid h
  obtain ⟨_,hp,_,_,_,_,eq⟩ := D.main_bounds t h.launch
  obtain ⟨a,b,c,d⟩ := Strips.key D.inv.sizes hx hb ht hp (Nat.mod_lt (block t) Nat.two_pos)
    (show group t < 2 from Nat.mod_lt _ Nat.two_pos) hs hj
  intro y
  rw [dest_eq]
  exact ⟨a,b,c.trans eq.symm,d⟩

end Lachesis.Backward.Main.Final
#print axioms Lachesis.Backward.Main.Final.origin_eq
#print axioms Lachesis.Backward.Main.Final.target
