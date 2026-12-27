import Kernels.GatedDelta.StateMove
import Kernels.GatedDelta.ProductLoop
import Kernels.GatedDelta.Roles
import Kernels.GatedDelta.Bounds

/-! # Warps 4 to 7: from the first line to the first task -/

namespace Lachesis.GatedDelta.State
open Front Flow
open Inverse (hold tell)
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m p i s : Nat} {q : Tree}

/-- The factor of the products: argument 21, in both halves. -/
def factor (k : KLaunch) : Nat := AluOp.apply (.pack 32) [(k.arg 21).field 0 4, (k.arg 21).field 0 4]

/-- What the common part of the text leaves to these warps. -/
def enters (t : Thread k) : Regs :=
  [(4,1), (66,Arr.cu.addr k), (67,stride k), (68,32768), (69,16384), (70,128), (71,slots k), (72,Arr.pool.addr k), (73,stride k), (74,32768), (75,16384),
   (76,128), (77,Arr.pool.addr k), (78,Arr.rd.addr k), (79,Arr.wr.addr k), (80,(k.arg 24).field 8 1), (81,(k.arg 24).field 9 1), (82,(k.arg 24).field 4 4), (83,B k),
   (84,(k.arg 25).field 8 1), (85,(k.arg 25).field 9 1), (86,(k.arg 25).field 4 4), (87,(k.arg 25).field 0 4), (95,1024), (97,t.2), (101,wp t), (103,t.1), (104,k.nctas), (105,1),
   (155,ln t), (179,1328), (181,1352), (192,1336), (213,1400), (293,0), (294,0), (2304,adr 560)]

theorem enters_held (h : Setup k d) (t : Thread k) : Keeps (Role.state.regs t) (enters t) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := h.host.pool 16 (by decide)
  obtain ⟨b0, b1, b2, b3, b4⟩ := h.host.pool 17 (by decide)
  refine ⟨rfl,rfl,congrArg some a4,congrArg some a3,congrArg some a2,congrArg some a1,rfl,rfl,congrArg some b4,congrArg some b3,congrArg some b2,congrArg some b1,congrArg some b0,?_⟩
  repeat' first | exact True.intro | refine And.intro rfl ?_

/-- What stays the same from task to task beside the lane's fixed numbers. -/
def steady (t : Thread k) : Regs :=
  [(66,Arr.cu.addr k), (67,stride k), (68,32768), (69,16384), (71,slots k), (72,Arr.pool.addr k), (73,stride k), (74,32768), (75,16384),
   (77,Arr.pool.addr k), (78,Arr.rd.addr k), (79,Arr.wr.addr k), (82,(k.arg 24).field 4 4), (83,B k), (86,(k.arg 25).field 4 4), (87,(k.arg 25).field 0 4), (101,wp t),
   (2309,B k*32), (2310,0), (2311,AluOp.apply (.cvt 32 16 false) [(k.arg 25).field 8 1]), (2312,AluOp.apply (.cvt 32 16 false) [(k.arg 25).field 9 1]),
   (2313,AluOp.apply (.cvt 32 16 false) [(k.arg 24).field 8 1]), (2314,AluOp.apply (.cvt 32 16 false) [(k.arg 24).field 9 1]),
   (2325,seat t), (2332,128*seat t), (2354,factor k), (2356,128*seat t), (2378,k.nctas)]

/-- The registers before task `i`. -/
def before (t : Thread k) (i : Nat) : Regs :=
  let n := prior k t.1 i
  (103,task k t.1 i) :: (if i < tasks k t.1 then [(2373,seqNo k t.1 i), (2375,task k t.1 i%32)] else []) ++
    gates n ++ flips (n+i) ++ vals n ++ outs n ++ start (seat t) ++ steady t

/-! ## The numbers of a lane -/

/-- What the setup reads later and leaves alone. -/
def aside (t : Thread k) : Regs :=
  [(4,1), (66,Arr.cu.addr k), (67,stride k), (68,32768), (69,16384), (71,slots k), (72,Arr.pool.addr k), (73,stride k), (74,32768), (75,16384),
   (77,Arr.pool.addr k), (78,Arr.rd.addr k), (79,Arr.wr.addr k), (82,(k.arg 24).field 4 4), (83,B k), (86,(k.arg 25).field 4 4), (87,(k.arg 25).field 0 4),
   (101,wp t), (103,t.1), (104,k.nctas), (105,1), (179,1328), (181,1352), (192,1336), (213,1400), (293,0), (294,0),
   (2309,B k*32), (2311,AluOp.apply (.cvt 32 16 false) [(k.arg 25).field 8 1]), (2312,AluOp.apply (.cvt 32 16 false) [(k.arg 25).field 9 1]),
   (2313,AluOp.apply (.cvt 32 16 false) [(k.arg 24).field 8 1]), (2314,AluOp.apply (.cvt 32 16 false) [(k.arg 24).field 9 1]),
   (2323,t.1/32), (2324,AluOp.apply (.mulHi 32 false) [t.1/32,(k.arg 24).field 4 4])]
def asideKeys : List Nat := [4,66,67,68,69,71,72,73,74,75,77,78,79,82,83,86,87,101,103,104,105,179,181,192,213,293,294,2309,2311,2312,2313,2314,2323,2324]
example : keys (aside (k := k) t) = asideKeys := rfl

def seen (p : Nat) : Regs := [(95,1024), (97,128+p), (155,p%32), (70,128), (76,128), (2310,0)]
def placed (p : Nat) : Regs := [(95,1024), (155,p%32), (76,128), (2310,0), (2325,p), (2328,2097152*(p/32)), (2331,p), (2332,128*p), (2335,2*(p%4)),
  (2333,2097152*(p/32) + 384), (2336,2097152*(p/32) + 448), (2337,2097152*(p/32) + 128), (2348,side p), (2353,1024 + Inverse.cell 0 (row p) (col p))]
def late (p : Nat) : Regs := (start p).filter fun x => x.1 != 2379 && x.1 != 179 && x.1 != 181 && x.1 != 192 && x.1 != 213
def setup1 : List Code := [.run (List.range' 2164 29) []]
def setup2 : List Code := [.run (List.range' 2194 13) []]
noncomputable def checkSetup1 (p : Nat) : Bool := blockOk (4+p/32) (p%32) 2164 2193 (seen p) (placed p) (2318 :: asideKeys) setup1
noncomputable def checkSetup2 (p : Nat) : Bool := blockOk (4+p/32) (p%32) 2194 2207 (placed p) (late p ++ [(2310,0), (2325,p), (2332,128*p), (2356,128*p), (2335,2*(p%4))]) (2354 :: asideKeys) setup2
set_option maxRecDepth 100000 in
theorem okSetup1 : ((List.range 128).all checkSetup1) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem okSetup2 : ((List.range 128).all checkSetup2) = true := by decide +kernel

def setup (d : KDecoded) (t : Thread k) (q : Tree) : Tree :=
  let e := env k d t
  let p := seat t
  let q := Tree.tiles k <| Tree.bar t 2147 .alloc <| Tree.handleRead t.1 <| Tree.parameter k 21 0 4 1 <|
    Tree.acts e t setup1 (fileOf (seen p ++ (2318,(k.arg 21).field 0 4) :: aside t)) fun _ =>
    Tree.acts e t setup2 (fileOf (placed p ++ (2354,factor k) :: aside t)) fun _ => q
  Tree.regs t 2141 (if wp t = 4 then Tree.alloc t 2145 q else q)

set_option maxHeartbeats 2000000 in
theorem setup_walk (h : Setup k d) (hw : 4 ≤ wp t ∧ wp t < 8) (m : Nat)
    (cont : ∀ m, Walk (env k d t) s 2225 m (before t 0) q) :
    Walk (env k d t) (s + 90) 2141 m (Role.state.regs t) (setup d t q) := by
  have ht := h.ofText t
  have hc := t.1.isLt
  have pos : 0 < tasks k t.1 := Nat.succ_pos _
  obtain ⟨hp, ew, el, es⟩ := seat_warp hw
  have small : k.nctas < 2^32 := by have := h.nctas; omega
  have o1 := all_get okSetup1 hp
  have o2 := all_get okSetup2 hp
  unfold checkSetup1 at o1
  unfold checkSetup2 at o2
  rw [← ew, ← el] at o1 o2
  have rest : ∀ m, Walk (env k d t) (s + 84) 2146 m (enters t)
      (Tree.tiles k <| Tree.bar t 2147 .alloc <| Tree.handleRead t.1 <| Tree.parameter k 21 0 4 1 <|
        Tree.acts (env k d t) t setup1 (fileOf (seen (seat t) ++ (2318,(k.arg 21).field 0 4) :: aside t)) fun _ =>
        Tree.acts (env k d t) t setup2 (fileOf (placed (seat t) ++ (2354,factor k) :: aside t)) fun _ => q) := fun m => by
    refine Walk.tiles h rfl rfl (Walk.bar h rfl rfl (Walk.handleRead h rfl rfl rfl ?_))
    iterate 4 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    have first : AluOp.apply (.setp .le 32 true) [B k*32,t.1] = 0 := h.firstTask hc
    refine Go.alu ht rfl rfl rfl rfl rfl first ?_
    iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
    refine Go.past ht rfl rfl rfl rfl ?_
    refine Walk.parameter h (i := 22) (o := 0) (ds := [2318]) (w := 4) (a := 5767168) rfl rfl rfl rfl rfl (by decide) ?_
    iterate 4 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    have hb : t.1.val < B k * 32 := by have := h.nctas; omega
    refine Go.alu ht rfl rfl rfl rfl rfl (h.div32 hb (.inr rfl)) ?_
    refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    refine Go.sel (b' := seen (seat t) ++ (2318,(k.arg 21).field 0 4) :: aside t) ?_ ?_
    · refine ⟨rfl,congrArg some es,congrArg some el,?_⟩
      repeat' first | exact True.intro | refine And.intro rfl ?_
    refine Go.mono (Walk.block (n := s + 37) (free := (2318,(k.arg 21).field 0 4) :: aside t) h o1 ?_) (by rw [show cost setup1 = 29 from rfl])
    refine Go.alu ht rfl rfl rfl rfl rfl (rfl : _ = factor k) ?_
    refine Go.sel (b' := placed (seat t) ++ (2354,factor k) :: aside t) ?_ ?_
    · repeat' first | exact True.intro | refine And.intro rfl ?_
    refine Go.mono (Walk.block (n := s + 23) (free := (2354,factor k) :: aside t) h o2 ?_) (by rw [show cost setup2 = 13 from rfl])
    iterate 5 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    have hs : t.1.val/32 < B k := by omega
    have v0 := h.modB hs (.inl rfl)
    refine Go.alu ht rfl rfl rfl rfl rfl v0 ?_
    refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu ht rfl rfl rfl rfl rfl (h.mod32 hb) ?_
    have e1 : AluOp.apply (.mulLo 32) [k.nctas,1] = k.nctas := by rw [a_mul,Nat.mul_one,Nat.mod_eq_of_lt small]
    refine Go.alu ht rfl rfl rfl rfl rfl e1 ?_
    refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
    refine Go.alu ht rfl rfl rfl rfl rfl e1 ?_
    iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
    have e4 : AluOp.apply (.shl 32) [2*(seat t%4),2] = 8*(seat t%4) := by rw [a_shl (P := 4) rfl]; omega
    refine Go.alu ht rfl rfl rfl rfl rfl e4 ?_
    iterate 4 refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
    refine Go.mono (Go.sel (b' := before t 0) ?_ (cont _)) (by omega)
    unfold before
    dsimp only
    rw [ite_eq_left pos,show prior k t.1 0 = 0 from rfl,seqNo,← first_task]
    repeat' first | exact True.intro | refine And.intro rfl ?_
  unfold setup
  dsimp only
  refine Go.mono (n := s + 84 + 5) (Walk.regs h rfl rfl (Go.sel (enters_held h t) ?_)) (by omega)
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  split
  · next e4 =>
    refine Go.past ht rfl rfl rfl (by rw [a_ne,ind_eq]; omega) ?_
    refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
    refine Walk.alloc h rfl rfl rfl rfl (Go.sel ?_ (rest _))
    repeat' first | exact True.intro | refine And.intro rfl ?_
  · next e4 =>
    refine Go.mono (n := s + 84 + 1) (Go.taken ht rfl rfl rfl (by rw [a_ne,ind_ne]; omega) (Go.sel ?_ (rest _))) (by omega)
    repeat' first | exact True.intro | refine And.intro rfl ?_
end Lachesis.GatedDelta.State
#print axioms Lachesis.GatedDelta.State.setup_walk
