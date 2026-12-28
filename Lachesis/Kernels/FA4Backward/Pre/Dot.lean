import Kernels.FA4Backward.Pre.Dependents
import Kernels.FA4Backward.Pre.Clear

/-! # Which lanes write the row dot

Only lane zero in each half warp writes. All eight selected values are
live, including the one for the last row in the last tile. -/

namespace Lachesis.Backward.Pre
open Front Setup Lachesis.Flow
open AllReduce (writeVec)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {S : Launches} {D : Setup S} {t : S.Thread} {j : Nat}

def dotPtr (D : Setup S) (t : S.Thread) (j : Nat) := stat D t .dot (part t j)

theorem dotPtr_eq (D : Setup S) (t : S.Thread) (j : Nat) :
    dotPtr D t j = D.c.base .dot + 4*(batch D t*D.c.plane .dot +
      pack D t*D.c.stride .dot + 128*tile D t + part t j) := by
  have hp : head D t (part t j) / 4 = pack D t := by unfold head; omega
  unfold dotPtr stat statistic
  rw [hp]
  unfold head token
  omega

theorem addr_dot (h : Active D t) :
    let p := AluOp.apply (.madLo 64) [D.c.plane .dot,batch D t,128*tile D t]
    let r := AluOp.apply (.madLo 64) [D.c.stride .dot,pack D t,p]
    let u := AluOp.apply (.add 64) [r,tid t/16]
    let w := AluOp.apply (.shl 64) [u,2]
    AluOp.apply (.add 64) [D.c.base .dot,w] = dotPtr D t 0 := by
  dsimp only
  rw [a_add,a_shl (P:=4) (by decide),a_add,a_mad,a_mad]
  simp only [Nat.add_mod_mod,Nat.mod_add_mod,Nat.mod_mul_mod]
  have lt : dotPtr D t 0 < 2^64 := (h.stat_access (.inl rfl) (h.part_lt (j:=0) (by decide))).lt
  conv => rhs; rw [← Nat.mod_eq_of_lt lt,dotPtr_eq]
  apply congrArg (· % 2^64)
  unfold part
  ring

theorem live_dot (h : Active D t) (hj : j < 8) :
    AluOp.apply (.setp .lt 32 true) [part t j,left D t] = 1 := by
  have hr := h.part_lt hj
  have rem := h.remaining
  rw [a_lts,toInt_small (by omega),toInt_small (by omega)]
  exact ind_one (by omega)

theorem live_first (h : Active D t) :
    AluOp.apply (.setp .gt 32 true) [left D t,tid t/16] = 1 := by
  have ht := h.bounds.1
  have rem := h.remaining
  rw [a_gts,toInt_small (by omega),toInt_small (by omega)]
  exact ind_one (by omega)

theorem dot_row (h : Active D t) (hj : j < 8) :
    AluOp.apply (.or 32) [tid t/16,16*j] = part t j := by
  have ht := h.bounds.1
  change (tid t/16 ||| 16*j)%2^32 = _
  rw [Nat.or_comm,← Nat.two_pow_add_eq_or_of_lt (i:=4) (b:=tid t/16) (by omega) j]
  unfold part
  omega

def dotRegs (w : Nat → Nat) : Regs :=
  (List.range 8).map fun j => (531+12*j,w j)

def dotRecord (D : Setup S) (t : S.Thread) (j w : Nat) :=
  writeVec (D.vector t (dotPtr D t j) 4 1) .weak 4 [w]

variable {A : Type} {p : Script A} {a : Nat → A} {f : List A} {l : List Record}
  {u v m n pc reg : Nat} {b : Regs} {K : State → Prop}

structure Dots (D : Setup S) (t : S.Thread) (p : Script A) (m : Nat) (a : Nat → A) : Prop where
  meet : ∀ j < 8, p.meetings (a j) = 0
  shape : ∀ j < 8, ∀ w, p.shape (a j) m (dotRecord D t j w)

private theorem put (h : Active D t) (r : Dots D t p m a) (hj : j < 8) {w : Nat}
    (hp : Nat.blt pc 573 = true) (hc : prepare.line pc = (none,.st .weak (.sp .global) 4
      (.disp 630 64 ((64*j : Nat) : Int)) [.reg reg]))
    (ha : b.lookup 630 = some (dotPtr D t 0)) (hv : b.lookup reg = some w)
    (cont : p.Walk t K n (pc+1) m b f (dotRecord D t j w :: l)) :
    p.Walk t K (n+1) pc m b (a j :: f) l := by
  have mem := h.stat_access (x:=.dot) (.inl rfl) (h.part_lt hj)
  have eq : (dotPtr D t 0 : Int) + ((64*j : Nat) : Int) = dotPtr D t j := by
    rw [dotPtr_eq,dotPtr_eq]; unfold part; omega
  refine Script.store (D.preText t h.launch) hp hc (addr:=dotPtr D t j) ?_ ?_
    (mem.elems (w:=4) (n:=1) t (.inl rfl)) (r.meet j hj) (r.shape j hj w) cont
  · simp only [opd,ha]
    exact congrArg some (ofInt_add eq mem.lt)
  · simp [vals,opd,hv]

def dotActions (t : S.Thread) (a : Nat → A) :=
  if tid t%16 = 0 then (List.range 8).map a else []

def dotLog (D : Setup S) (t : S.Thread) (w : Nat → Nat) :=
  if tid t%16 = 0 then ((List.range 8).map fun j => dotRecord D t j (w j)).reverse else []

theorem write_dots (h : Active D t) (r : Dots D t p m a) (w : Nat → Nat)
    (cont : p.Walk t K n 524 m (clearRegs D t u v) f (dotLog D t w ++ l)) :
    p.Walk t K (n+45) 479 m (dotRegs w ++ saved D t u v) (dotActions t a ++ f) l := by
  have tx := D.preText t h.launch
  have ht := h.bounds.1
  have hm := h.bounds.2.1
  have q := (Layout.widths D.inv.sizes).1
  unfold Call.tiles at hm
  have off : AluOp.apply (.shl 32) [tile D t,7] = 128*tile D t := by
    rw [a_shl (P:=128) (by decide)]; omega
  refine Go.alu tx rfl rfl rfl rfl rfl off ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (wide (by omega)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=tid t*8)
    (by rw [a_shl (P:=8) (by decide)]; omega) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (col_mask h) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (a_ne _ _) ?_
  by_cases own : tid t%16 = 0
  case neg =>
    simp only [dotActions,dotLog,ite_eq_right own,List.nil_append] at cont ⊢
    refine Go.taken tx rfl rfl rfl (ind_ne.mpr (by unfold column; omega)) ?_
    refine Go.mono (n:=n) (Go.sel ?_ cont) (by omega)
    repeat' first | exact True.intro | exact rfl | constructor
  simp only [dotActions,dotLog,ite_eq_left own] at cont ⊢
  refine Go.past tx rfl rfl rfl (ind_zero (by unfold column; omega)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=tid t/16)
    (by rw [a_shr_div (P:=16) (by decide),Nat.mod_eq_of_lt (by omega)]) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=left D t) (a_sub_nat (by omega) (by omega)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (live_first h) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=w 0) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (wide (by omega)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (addr_dot h) ?_
  refine put h r (j:=0) (by decide) rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (dot_row h (j:=1) (by decide)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (live_dot h (j:=1) (by decide)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=w 1) rfl ?_
  refine put h r (j:=1) (by decide) rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (dot_row h (j:=2) (by decide)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (live_dot h (j:=2) (by decide)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=w 2) rfl ?_
  refine put h r (j:=2) (by decide) rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (dot_row h (j:=3) (by decide)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (live_dot h (j:=3) (by decide)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=w 3) rfl ?_
  refine put h r (j:=3) (by decide) rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (dot_row h (j:=4) (by decide)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (live_dot h (j:=4) (by decide)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=w 4) rfl ?_
  refine put h r (j:=4) (by decide) rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (dot_row h (j:=5) (by decide)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (live_dot h (j:=5) (by decide)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=w 5) rfl ?_
  refine put h r (j:=5) (by decide) rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (dot_row h (j:=6) (by decide)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (live_dot h (j:=6) (by decide)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=w 6) rfl ?_
  refine put h r (j:=6) (by decide) rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (dot_row h (j:=7) (by decide)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (live_dot h (j:=7) (by decide)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=w 7) rfl ?_
  refine put h r (j:=7) (by decide) rfl rfl rfl rfl ?_
  refine Go.sel ?_ cont
  repeat' first | exact True.intro | exact rfl | constructor

end Lachesis.Backward.Pre
#print axioms Lachesis.Backward.Pre.write_dots
