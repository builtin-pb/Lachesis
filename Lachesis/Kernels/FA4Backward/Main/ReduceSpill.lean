import Kernels.FA4Backward.Main.ReduceRead
import Kernels.FA4Backward.Post.Permute

/-! # Two vector stores for each of eight strips

Registers 2790 down to 2775 and 2838 down to 2823 hold the packed pairs.
Each pair is unpacked once. The same shared offset is reused after four
strips, with a proxy fence and counted sync on each pass.
-/

namespace Lachesis.Backward.Main.Reduce
open Front Setup Script Lachesis.Flow Chunks

set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {n m i j z pc d r : Nat} {f : List Act} {done : List Record → Prop}
  {log : List Record} {b : Regs} {p : Fragment}

def site (j : Nat) := if j = 0 then 2993 else 2994 + 20*j - (j-5)
def temp (j : Nat) := if j = 0 then 2853 else 2854 + 14*j - (j-5)
def pairReg (j : Nat) := if j < 4 then 2790-4*j else 2838-4*(j-4)
def testReg (j : Nat) := if j = 0 then 2846 else 2867+14*(min j 5-1)

def carried (D : Setup S) (t : S.Thread) (i : Nat) (p : Fragment) (j : Nat) : Regs :=
  (testReg j,ind (warp t ≠ 0))::(2862,rankBase D t i)::bank D t i p

def inputRegs (D : Setup S) (t : S.Thread) (i : Nat) (p : Fragment) (j : Nat) : Regs :=
  if j = 0 then first D t i p else carried D t i p j

def testPC (j : Nat) := site j + (if j = 0 then 10 else 8)

theorem carried_live (D : Setup S) (t : S.Thread) (i : Nat) (p : Fragment) (j : Nat) :
    Live (testReg j + 1 + (if j = 0 then 16 else 0)) (carried D t i p j) := by
  have le : (testReg j = 2846 ∧ j = 0) ∨ (2867 ≤ testReg j ∧ j ≠ 0) := by
    unfold testReg; split <;> omega
  refine extend (bank_live D t i p)
    (save:=[(testReg j,ind (warp t ≠ 0)),(2862,rankBase D t i)])
    (by split <;> omega) ?_ ?_ ?_
  · simp only [List.all_cons,List.all_nil,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨by omega,by decide,True.intro⟩
  · simp only [List.all_cons,List.all_nil,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨by split <;> omega,by split <;> omega,True.intro⟩
  refine ⟨by simp,?_,True.intro⟩
  simp [List.lookup_cons,beq_eq_false_iff_ne.mpr (by omega : 2862 ≠ testReg j)]

theorem input_live (D : Setup S) (t : S.Thread) (i : Nat) (p : Fragment) (hj : j < 8) :
    Live (temp j) (inputRegs D t i p j) := by
  unfold inputRegs
  split
  · next eq => subst j; exact first_live D t i p
  next ne =>
    exact (carried_live D t i p j).up (by interval_cases j <;> first | contradiction | decide)

structure Quad (pc d r j z : Nat) : Prop where
  room : pc+2 < 3164
  lo : 2726 < d
  high : r < d
  a : backward.line pc = (none,.unpack 32 [d,d+1] (.reg r))
  b : backward.line (pc+1) = (none,.unpack 32 [d+2,d+3] (.reg (r-1)))
  st : backward.line (pc+2) = (none,.st .weak (.sp .shared) 4
    (.disp 2726 32 ((source j + 2048*z : Nat) : Int))
    [.reg d,.reg (d+1),.reg (d+2),.reg (d+3)])

theorem quads (hj : j < 8) :
    Quad (site j) (temp j) (pairReg j) j 0 ∧
    Quad (site j+3) (temp j+4) (pairReg j-2) j 1 := by
  interval_cases j <;> constructor <;> exact ⟨by decide,by decide,by decide,rfl,rfl,rfl⟩

private theorem four (w x y v : Nat) (b : Regs) (d W : Nat) :
    vals W ((d+3,v)::(d+2,y)::(d+1,x)::(d,w)::b)
      [.reg d,.reg (d+1),.reg (d+2),.reg (d+3)] = some [w,x,y,v] := by
  simp [vals,opd,List.lookup_cons,beq_eq_false_iff_ne.mpr (by omega : d ≠ d+1),
    beq_eq_false_iff_ne.mpr (by omega : d ≠ d+2),beq_eq_false_iff_ne.mpr (by omega : d ≠ d+3)]

theorem write (h : Active D t) (hw : warp t < 4) (hj : j < 8) (hz : z < 2)
    (c : Quad pc d r j z) (hb : Live d b)
    (ptr : b.lookup 2726 = some (base t+tid t*16))
    (ha : b.lookup r = some (p.pair (j*8+z*4)))
    (hb' : b.lookup (r-1) = some (p.pair (j*8+z*4+2)))
    (cont : (script t done).Walk t (round 2) n (pc+3) m b f
      (spill t (offset t j z) (p.vector j z)::log)) :
    (script t done).Walk t (round 2) (n+3) pc m b (.store4 t (offset t j z)::f) log := by
  obtain ⟨room,lo,high,a,b',st⟩ := c
  have fit := reach hw hj hz
  refine Go.unpack h.text (Nat.blt_eq.mpr (by omega)) a ha ?_
  refine Go.unpack h.text (Nat.blt_eq.mpr (by omega)) b' (v:=p.pair (j*8+z*4+2)) ?_ ?_
  · rw [opd,Post.lookup_low (by omega),Post.lookup_low (by omega),hb']
  refine h.store4 (Nat.blt_eq.mpr room) st (ws:=p.vector j z) ?_ ?_ rfl fit.1 fit.2 ?_
  · rw [opd,Post.lookup_low (by omega),Post.lookup_low (by omega),
      Post.lookup_low (by omega),Post.lookup_low (by omega),ptr]
    exact congrArg some (disp h hw hj hz)
  · rw [four,(p.unpack _).1,(p.unpack _).2,(p.unpack _).1,(p.unpack _).2]
    rfl
  exact Go.sel (restore hb (args:=[]) True.intro 4 rfl (by simp)) cont

def proxy : Record := ⟨[[.fence (.proxy (.sp .shared))]],[]⟩

def arrive4 (t : S.Thread) (pc : Nat) := Act.barrier t pc ⟨4,by decide⟩ 128 true

def sync4 (t : S.Thread) (m pc : Nat) (u : Told) :=
  sync t m pc 4 false u (counted t ⟨4,by decide⟩ 128 true u) (ArgOk 4 u.ins)

def writes4 (t : S.Thread) (j : Nat) : List Act :=
  [.store4 t (offset t j 0),.store4 t (offset t j 1),fixed proxy,arrive4 t (site j+7)]

def writeLog (t : S.Thread) (j m : Nat) (p : Fragment) (u : Told) (l : List Record) :=
  sync4 t m (site j+7) u :: proxy :: spill t (offset t j 1) (p.vector j 1) ::
    spill t (offset t j 0) (p.vector j 0) :: l

private theorem args (D : Setup S) (t : S.Thread) (i : Nat) (p : Fragment) (hj : j < 8) :
    let b := inputRegs D t i p j
    b.lookup 2726 = some (base t+tid t*16) ∧
    b.lookup (pairReg j) = some (p.pair (j*8+0*4)) ∧
    b.lookup (pairReg j-1) = some (p.pair (j*8+0*4+2)) ∧
    b.lookup (pairReg j-2) = some (p.pair (j*8+1*4)) ∧
    b.lookup (pairReg j-2-1) = some (p.pair (j*8+1*4+2)) := by
  interval_cases j <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem spillPair (h : Active D t) (hw : warp t < 4) (hi : i < work D t) (hj : j < 8)
    (cont : ∀ u, (script t done).Walk t (round 2) n (testPC j) (m+1)
      (carried D t i p j) f (writeLog t j m p u log)) :
    (script t done).Walk t (round 2) (n+10) (site j) m (inputRegs D t i p j)
      (writes4 t j++f) log := by
  have line : site j+7 < 3164 ∧
      backward.line (site j+6) = (none,.fence (.proxy (.sp .shared))) ∧
      backward.line (site j+7) = (none,.bar (.imm 4) (.imm 128) .sync) := by
    interval_cases j <;> exact ⟨by decide,rfl,rfl⟩
  have live := input_live D t i p hj
  obtain ⟨a,b⟩ := quads hj
  obtain ⟨ptr,v,w,x,y⟩ := args D t i p hj
  have room := line.1
  refine write h hw hj (by decide) a live ptr v w ?_
  refine write h hw hj (by decide) b (live.up (by omega)) ptr x y ?_
  refine plain h (Nat.blt_eq.mpr (by omega)) line.2.1 ?_
  refine barrier h (Nat.blt_eq.mpr room) line.2.2 rfl ?_
  intro u
  by_cases eq : j = 0
  · subst j
    obtain ⟨_,_,_,_,_,_,mul,add⟩ := frame_eq h hi
    refine Go.alu h.text rfl rfl rfl rfl rfl mul ?_
    refine Go.alu h.text rfl rfl rfl rfl rfl add ?_
    exact Go.sel (retain (bank_live D t i p) (args:=[]) True.intro 4 rfl rfl
      (save:=[(2846,ind (warp t ≠ 0)),(2862,rankBase D t i)]) (by trivial)) (cont u)
  have end' := cont u
  rw [testPC,ite_eq_right eq] at end'
  rw [inputRegs,ite_eq_right eq]
  exact end'.mono (by omega)

end Lachesis.Backward.Main.Reduce
#print axioms Lachesis.Backward.Main.Reduce.spillPair
