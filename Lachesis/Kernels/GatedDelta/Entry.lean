import Kernels.GatedDelta.Parameters
import Kernels.GatedDelta.Select
import Kernels.GatedDelta.HostBytes

/-! # Registers and reads common to all six roles -/

namespace Lachesis.GatedDelta
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

def startRegs (t : Thread k) : Regs :=
  [(0,t.2), (1,t.1), (2,k.nctas), (3,1), (4,1), (5,0), (6,0), (7,0)]

theorem Setup.start (h : Setup k d) (t : Thread k) :
    At (fun _ => True) (env k d t).start 0 0 (startRegs t) := by
  refine ⟨rfl, rfl, ?_, trivial⟩
  intro x v hv
  rw [h.initial]
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | x
  all_goals exact hv

def argumentFields : List (Nat × Nat × Nat × Nat) :=
    [(0,16,4,4), (4,2,1,1), (4,0,1,2), (2,2,1,1), (2,0,1,2), (1,2,1,1),
     (1,0,1,2), (0,2,1,1), (0,0,1,2), (1,16,4,4), (2,16,4,4), (4,16,4,4),
     (11,0,8,1), (12,0,8,1), (15,0,8,1), (16,48,8,1), (16,40,8,1), (16,32,8,1),
     (16,24,8,1), (16,16,4,1), (16,0,8,1), (17,48,8,1), (17,40,8,1),
     (17,32,8,1), (17,24,8,1), (17,0,8,1), (18,0,8,1), (19,0,8,1),
     (24,8,1,2), (24,4,4,1), (24,0,4,1), (25,8,1,2), (25,4,4,1), (25,0,4,1),
     (26,0,8,1), (27,0,8,1), (28,0,8,1), (29,8,4,1), (29,0,8,1), (30,0,8,1)]

def Tree.fields (k : KLaunch) (off count : Nat) (q : Tree) : Tree :=
  ((argumentFields.drop off).take count).foldr (fun (i,o,w,n) => parameter k i o w n) q

def Tree.arguments (k : KLaunch) := Tree.fields k 0 argumentFields.length

def descriptorHalf (k : KLaunch) (i o : Nat) := AluOp.apply (.pack 32)
  [(k.arg i).field o 4, (k.arg i).field (o+4) 4]
def activeFlag (k : KLaunch) (i o : Nat) := AluOp.apply (.setp .ne 16 false)
  [AluOp.apply (.and 16) [(k.arg i).field o 1, 1], 0]

def group0 (k : KLaunch) : Regs :=
  [(12,descriptorHalf k 0 24), (13,descriptorHalf k 0 16), (16,activeFlag k 4 2),
   (20,activeFlag k 4 1)]

def group1 (k : KLaunch) : Regs :=
  [(23,activeFlag k 2 2), (27,activeFlag k 2 1), (30,activeFlag k 1 2),
   (34,activeFlag k 1 1)]

def group2 (k : KLaunch) : Regs :=
  [(37,activeFlag k 0 2), (41,activeFlag k 0 1), (46,descriptorHalf k 1 24),
   (47,descriptorHalf k 1 16), (52,descriptorHalf k 2 24), (53,descriptorHalf k 2 16),
   (58,descriptorHalf k 4 24), (59,descriptorHalf k 4 16)]

def group3 (k : KLaunch) : Regs :=
  [(60,1572864), (61,2097152), (62,2621440),
   (63,Arr.gate.addr k), (64,Arr.beta.addr k), (65,3670016),
   (66,Arr.cu.addr k), (67,stride k), (68,(k.arg 16).field 40 8)]

def group4 (k : KLaunch) : Regs :=
  let field (i o w : Nat) := (k.arg i).field o w
  [(69,field 16 32 8), (70,field 16 24 8),
   (71,slots k), (72,Arr.pool.addr k), (73,field 17 48 8),
   (74,field 17 40 8), (75,field 17 32 8), (76,field 17 24 8),
   (77,field 17 0 8), (78,Arr.rd.addr k), (79,Arr.wr.addr k)]

def group5 (k : KLaunch) : Regs :=
  let field (i o w : Nat) := (k.arg i).field o w
  [(80,field 24 8 1), (81,field 24 9 1), (82,field 24 4 4),
   (83,B k), (84,field 25 8 1), (85,field 25 9 1),
   (86,field 25 4 4), (87,field 25 0 4), (88,Arr.q.addr k),
   (89,Arr.key.addr k)]

def group6 (k : KLaunch) : Regs :=
  let field (i o w : Nat) := (k.arg i).field o w
  [(90,Arr.v.addr k), (91,field 29 8 4), (92,Arr.out.addr k),
   (93,Arr.work.addr k)]

def argRegs (t : Thread k) : Regs :=
  group6 k ++ group5 k ++ group4 k ++ group3 k ++ group2 k ++ group1 k ++ group0 k ++ startRegs t

namespace Walk
set_option maxRecDepth 6000
set_option maxHeartbeats 650000
set_option pp.maxSteps 300

private theorem group0Steps (h : Setup k d) {n : Nat} {q : Tree} {b : Regs}
    (low : b.all (fun z => z.1 < 8) = true)
    (cont : Walk (env k d t) n 9 0 (group0 k ++ b) q) :
    Walk (env k d t) (n+9) 0 0 b (Tree.fields k 0 3 q) := by
  have ht := h.ofText t
  refine Walk.parameter h (i := 1) (o := 16) (ds := [8, 9, 10, 11]) (w := 4) (a := 262160) rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Walk.parameter h (i := 5) (o := 2) (ds := [14]) (w := 1) (a := 1310722) rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Walk.parameter h (i := 5) (o := 0) (ds := [17, 18]) (w := 1) (a := 1310720) rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine select 13 8 cont low rfl rfl ?_
  repeat' first | refine And.intro rfl ?_ | exact True.intro

private theorem group1Steps (h : Setup k d) {n : Nat} {q : Tree} {b : Regs}
    (low : b.all (fun z => z.1 < 21) = true)
    (cont : Walk (env k d t) n 21 0 (group1 k ++ b) q) :
    Walk (env k d t) (n+12) 9 0 b (Tree.fields k 3 4 q) := by
  have ht := h.ofText t
  refine Walk.parameter h (i := 3) (o := 2) (ds := [21]) (w := 1) (a := 786434) rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Walk.parameter h (i := 3) (o := 0) (ds := [24, 25]) (w := 1) (a := 786432) rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Walk.parameter h (i := 2) (o := 2) (ds := [28]) (w := 1) (a := 524290) rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Walk.parameter h (i := 2) (o := 0) (ds := [31, 32]) (w := 1) (a := 524288) rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine select 14 21 cont low rfl rfl ?_
  repeat' first | refine And.intro rfl ?_ | exact True.intro

private theorem group2Steps (h : Setup k d) {n : Nat} {q : Tree} {b : Regs}
    (low : b.all (fun z => z.1 < 35) = true)
    (cont : Walk (env k d t) n 36 0 (group2 k ++ b) q) :
    Walk (env k d t) (n+15) 21 0 b (Tree.fields k 7 5 q) := by
  have ht := h.ofText t
  refine Walk.parameter h (i := 1) (o := 2) (ds := [35]) (w := 1) (a := 262146) rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Walk.parameter h (i := 1) (o := 0) (ds := [38, 39]) (w := 1) (a := 262144) rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Walk.parameter h (i := 2) (o := 16) (ds := [42, 43, 44, 45]) (w := 4) (a := 524304) rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Walk.parameter h (i := 3) (o := 16) (ds := [48, 49, 50, 51]) (w := 4) (a := 786448) rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Walk.parameter h (i := 5) (o := 16) (ds := [54, 55, 56, 57]) (w := 4) (a := 1310736) rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine select 25 35 cont low rfl rfl ?_
  repeat' first | refine And.intro rfl ?_ | exact True.intro

private theorem group3Steps (h : Setup k d) {n : Nat} {q : Tree} {b : Regs}
    (low : b.all (fun z => z.1 < 60) = true)
    (cont : Walk (env k d t) n 45 0 (group3 k ++ b) q) :
    Walk (env k d t) (n+9) 36 0 b (Tree.fields k 12 5 q) := by
  have ht := h.ofText t
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Walk.parameter h (i := 12) (o := 0) (ds := [63]) (w := 8) (a := 3145728) rfl rfl rfl rfl rfl (by decide) ?_
  refine Walk.parameter h (i := 13) (o := 0) (ds := [64]) (w := 8) (a := 3407872) rfl rfl rfl rfl rfl (by decide) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Walk.parameter h (i := 16) (o := 0) (ds := [66]) (w := 8) (a := 4194304) rfl rfl rfl rfl rfl (by decide) ?_
  refine Walk.parameter h (i := 17) (o := 48) (ds := [67]) (w := 8) (a := 4456496) rfl rfl rfl rfl rfl (by decide) ?_
  refine Walk.parameter h (i := 17) (o := 40) (ds := [68]) (w := 8) (a := 4456488) rfl rfl rfl rfl rfl (by decide) ?_
  refine select 9 60 cont low rfl rfl ?_
  repeat' first | refine And.intro rfl ?_ | exact True.intro

private theorem group4Steps (h : Setup k d) {n : Nat} {q : Tree} {b : Regs}
    (low : b.all (fun z => z.1 < 69) = true)
    (cont : Walk (env k d t) n 56 0 (group4 k ++ b) q) :
    Walk (env k d t) (n+11) 45 0 b (Tree.fields k 17 11 q) := by
  refine Walk.parameter h (i := 17) (o := 32) (ds := [69]) (w := 8) (a := 4456480) rfl rfl rfl rfl rfl (by decide) ?_
  refine Walk.parameter h (i := 17) (o := 24) (ds := [70]) (w := 8) (a := 4456472) rfl rfl rfl rfl rfl (by decide) ?_
  refine Walk.parameter h (i := 17) (o := 16) (ds := [71]) (w := 4) (a := 4456464) rfl rfl rfl rfl rfl (by decide) ?_
  refine Walk.parameter h (i := 17) (o := 0) (ds := [72]) (w := 8) (a := 4456448) rfl rfl rfl rfl rfl (by decide) ?_
  refine Walk.parameter h (i := 18) (o := 48) (ds := [73]) (w := 8) (a := 4718640) rfl rfl rfl rfl rfl (by decide) ?_
  refine Walk.parameter h (i := 18) (o := 40) (ds := [74]) (w := 8) (a := 4718632) rfl rfl rfl rfl rfl (by decide) ?_
  refine Walk.parameter h (i := 18) (o := 32) (ds := [75]) (w := 8) (a := 4718624) rfl rfl rfl rfl rfl (by decide) ?_
  refine Walk.parameter h (i := 18) (o := 24) (ds := [76]) (w := 8) (a := 4718616) rfl rfl rfl rfl rfl (by decide) ?_
  refine Walk.parameter h (i := 18) (o := 0) (ds := [77]) (w := 8) (a := 4718592) rfl rfl rfl rfl rfl (by decide) ?_
  refine Walk.parameter h (i := 19) (o := 0) (ds := [78]) (w := 8) (a := 4980736) rfl rfl rfl rfl rfl (by decide) ?_
  refine Walk.parameter h (i := 20) (o := 0) (ds := [79]) (w := 8) (a := 5242880) rfl rfl rfl rfl rfl (by decide) ?_
  refine select 11 69 cont low rfl rfl ?_
  repeat' first | refine And.intro rfl ?_ | exact True.intro

private theorem group5Steps (h : Setup k d) {n : Nat} {q : Tree} {b : Regs}
    (low : b.all (fun z => z.1 < 80) = true)
    (cont : Walk (env k d t) n 64 0 (group5 k ++ b) q) :
    Walk (env k d t) (n+8) 56 0 b (Tree.fields k 28 8 q) := by
  refine Walk.parameter h (i := 25) (o := 8) (ds := [80, 81]) (w := 1) (a := 6553608) rfl rfl rfl rfl rfl (by decide) ?_
  refine Walk.parameter h (i := 25) (o := 4) (ds := [82]) (w := 4) (a := 6553604) rfl rfl rfl rfl rfl (by decide) ?_
  refine Walk.parameter h (i := 25) (o := 0) (ds := [83]) (w := 4) (a := 6553600) rfl rfl rfl rfl rfl (by decide) ?_
  refine Walk.parameter h (i := 26) (o := 8) (ds := [84, 85]) (w := 1) (a := 6815752) rfl rfl rfl rfl rfl (by decide) ?_
  refine Walk.parameter h (i := 26) (o := 4) (ds := [86]) (w := 4) (a := 6815748) rfl rfl rfl rfl rfl (by decide) ?_
  refine Walk.parameter h (i := 26) (o := 0) (ds := [87]) (w := 4) (a := 6815744) rfl rfl rfl rfl rfl (by decide) ?_
  refine Walk.parameter h (i := 27) (o := 0) (ds := [88]) (w := 8) (a := 7077888) rfl rfl rfl rfl rfl (by decide) ?_
  refine Walk.parameter h (i := 28) (o := 0) (ds := [89]) (w := 8) (a := 7340032) rfl rfl rfl rfl rfl (by decide) ?_
  refine select 10 80 cont low rfl rfl ?_
  repeat' first | refine And.intro rfl ?_ | exact True.intro

private theorem group6Steps (h : Setup k d) {n : Nat} {q : Tree} {b : Regs}
    (low : b.all (fun z => z.1 < 90) = true)
    (cont : Walk (env k d t) n 68 0 (group6 k ++ b) q) :
    Walk (env k d t) (n+4) 64 0 b (Tree.fields k 36 4 q) := by
  refine Walk.parameter h (i := 29) (o := 0) (ds := [90]) (w := 8) (a := 7602176) rfl rfl rfl rfl rfl (by decide) ?_
  refine Walk.parameter h (i := 30) (o := 8) (ds := [91]) (w := 4) (a := 7864328) rfl rfl rfl rfl rfl (by decide) ?_
  refine Walk.parameter h (i := 30) (o := 0) (ds := [92]) (w := 8) (a := 7864320) rfl rfl rfl rfl rfl (by decide) ?_
  refine Walk.parameter h (i := 31) (o := 0) (ds := [93]) (w := 8) (a := 8126464) rfl rfl rfl rfl rfl (by decide) ?_
  refine select 4 90 cont low rfl rfl ?_
  repeat' first | refine And.intro rfl ?_ | exact True.intro

theorem entry (h : Setup k d) {n : Nat} {q : Tree}
    (cont : Walk (env k d t) n 68 0 (argRegs t) q) :
    Walk (env k d t) (n+68) 0 0 (startRegs t) (Tree.arguments k q) := by
  refine group0Steps h rfl ?_
  refine group1Steps h rfl ?_
  refine group2Steps h rfl ?_
  refine group3Steps h rfl ?_
  refine group4Steps h rfl ?_
  refine group5Steps h rfl ?_
  refine group6Steps h rfl ?_
  exact cont

end Walk
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Walk.entry
