import Kernels.FA4Backward.Pre.Addresses
import Kernels.FA4Backward.Steps

/-! # The log-sum-exp read

Prove both branches against the text. The wide multiply-adds are residue
calculations. Only the final heap address needs the allocation bound. -/

namespace Lachesis.Backward.Pre
open Front Setup Lachesis.Flow
open AllReduce (readVec)

variable {S : Launches} {D : Setup S} {t : S.Thread}
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

theorem wide {x : Nat} (hx : x < 2^32) :
    AluOp.apply (.cvt 64 32 false) [x] = x := by
  rw [a_cvt,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt (by omega)]

theorem le32 {x y : Nat} (hx : x < 2^31) (hy : y < 2^31) :
    AluOp.apply (.setp .le 32 true) [x,y] = ind (x ≤ y) := by
  simp [AluOp.apply,Cmp.on,Cmp.test,ind,toInt_small hx,toInt_small hy]

theorem addr_log (h : Active D t) (hi : tid t < left D t) :
    let c := D.c
    let a := AluOp.apply (.madLo 64) [c.queries,tid t%4,token D t (tid t)]
    let b := AluOp.apply (.madLo 64) [4*c.queries,pack D t,a]
    let d := AluOp.apply (.madLo 64) [8*c.heads*c.queries,batch D t,b]
    let e := AluOp.apply (.shl 64) [d,2]
    AluOp.apply (.add 64) [c.base .lse,e] = lse D t := by
  dsimp only
  rw [a_add,a_shl (P:=4) (by decide),a_mad,a_mad,a_mad]
  simp only [Nat.add_mod_mod,Nat.mod_mul_mod]
  conv => rhs; rw [← Nat.mod_eq_of_lt (h.log_access hi).lt]
  apply congrArg (· % 2^64)
  simp only [lse,head,Call.channels]
  ring

def grid : Record := ⟨[[.asyncWait .grid]],[]⟩

def logs (D : Setup S) (t : S.Thread) := D.vector t (lse D t) 4 1

/-- If a guard skips the load, its destination still holds positive infinity. -/
def LogRead (D : Setup S) (t : S.Thread) (v : Nat) (rs : List Record) : Prop :=
  if tid t < left D t then ∃ u : Told, ∃ y, rs = [readVec (logs D t) .weak u] ∧
      v = (u.own 0).loaded 4 y
  else rs = [] ∧ v = 0x7f800000

def startRegs (D : Setup S) (t : S.Thread) (u : Nat) : Regs :=
  [(37,left D t),(35,4*D.c.queries),(34,pack D t),(33,batch D t),
    (30,tile D t),(29,tid t)] ++ Entry.preRegs D.c t u

def afterLog (D : Setup S) (t : S.Thread) (u x : Nat) :=
  (39,x) :: startRegs D t u

variable {A : Type} {p : Script A} {a g : A} {f : List A} {log : List Record}
  {n u : Nat} {K : State → Prop}

theorem read_log (h : Active D t) (hi : tid t < left D t)
    (meet : p.meetings a = 0) (shape : ∀ v, p.shape a 0 (readVec (logs D t) .weak v))
    (cont : ∀ x rs, LogRead D t x rs →
      p.Walk t K n 49 0 (afterLog D t u x) f (rs ++ log)) :
    p.Walk t K (n+12) 37 0 (startRegs D t u) (a::f) log := by
  have tx := D.preText t h.launch
  have ht := h.bounds.1
  have hm := h.bounds.2.1
  have hq := (Layout.widths D.inv.sizes).1
  have hrow := (h.valid hi).2
  have mem := h.log_access hi
  unfold Call.tiles at hm
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=32*tile D t)
    (by rw [a_shl (P:=32) (by decide)]; omega) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=tid t/4)
    (by rw [a_shr_div (P:=4) (by decide),Nat.mod_eq_of_lt (by omega)]) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=tid t%4) (a_low (k:=2) rfl (by decide)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (wide (by omega)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=token D t (tid t))
    (by rw [a_add]; exact Nat.mod_eq_of_lt (show token D t (tid t) < 2^32 by omega)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (wide (by omega)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (addr_log h hi) ?_
  refine Script.load tx rfl rfl (addr:=lse D t) ?_ (mem.elems (w:=4) (n:=1) t (.inl rfl))
    meet shape ?_
  · exact congrArg some (ofInt_add (a:=lse D t) (j:=0) (by simp) mem.lt)
  intro v y _
  refine Go.sel (b':=afterLog D t u ((v.own 0).loaded 4 (y.num 0))) ?_
    (cont _ [readVec (logs D t) .weak v] ?_)
  · repeat' first | exact True.intro | exact rfl | constructor
  · simp only [LogRead,ite_eq_left hi]
    exact ⟨v,y.num 0,rfl,rfl⟩

/-- The prefix before the interleaved vector loads. Skip exactly twelve
instructions on an out-of-range log read. -/
theorem start (h : Active D t) (gridMeet : p.meetings g = 0) (gridShape : p.shape g 0 grid)
    (meet : p.meetings a = 0) (shape : ∀ v, p.shape a 0 (readVec (logs D t) .weak v))
    (cont : ∀ x rs, LogRead D t x rs →
      p.Walk t K n 49 0 (afterLog D t u x) f (rs ++ grid :: log)) :
    p.Walk t K (n+25) 24 0 (Entry.preRegs D.c t u)
      (g :: (if tid t < left D t then a::f else f)) log := by
  have tx := D.preText t h.launch
  obtain ⟨ht,hm,hp,hb⟩ := h.bounds
  obtain ⟨_,hf⟩ := h.remaining
  have q := (Layout.widths D.inv.sizes).1
  have gridok := D.inv.sizes.grid
  have hm' : 128*tile D t ≤ 4*D.c.queries := by unfold Call.tiles at hm; omega
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=tid t) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=tile D t) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=pack D t) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=batch D t) rfl ?_
  refine Script.simple tx rfl rfl (fun s _ _ _ => rfl) gridMeet gridShape rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (wide (by omega)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (wide (by omega)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=4*D.c.queries)
    (by rw [a_shl (P:=4) (by decide)]; omega) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=128*tile D t)
    (by rw [a_shl (P:=128) (by decide)]; omega) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=left D t) (a_sub_nat hm' (by omega)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (le32 hf (by omega)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=0x7f800000) rfl ?_
  split
  · rename_i hi
    refine Go.past tx rfl rfl rfl (ind_zero (by omega)) ?_
    refine Go.sel ?_ (read_log h hi meet shape cont)
    repeat' first | exact True.intro | exact rfl | constructor
  rename_i hi
  refine Go.taken tx rfl rfl rfl (ind_ne.mpr (by omega)) ?_
  refine Go.mono (n:=n) ?_ (by omega)
  refine Go.sel ?_ (cont 0x7f800000 [] (by simp [LogRead,hi]))
  repeat' first | exact True.intro | exact rfl | constructor

theorem enter (h : Active D t) (gridMeet : p.meetings g = 0) (gridShape : p.shape g 0 grid)
    (meet : p.meetings a = 0) (shape : ∀ v, p.shape a 0 (readVec (logs D t) .weak v))
    (init : K {})
    (cont : ∀ u x rs, LogRead D t x rs →
      p.Walk t K n 49 0 (afterLog D t u x) f (rs ++ [grid])) :
    Sim (S.prog.env t) (fun _ _ => True) (p.plan t) (n+49) (S.prog.env t).start
      (g :: (if tid t < left D t then a::f else f), []) :=
  Entry.pre (n:=n+25) D h.launch (p.accepts t) init fun u =>
    start h gridMeet gridShape meet shape (cont u)

end Lachesis.Backward.Pre
#print axioms Lachesis.Backward.Pre.enter
