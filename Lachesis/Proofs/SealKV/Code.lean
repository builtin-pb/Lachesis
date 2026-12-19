import Proofs.SealKV.Contract
import Proofs.SealKV.Path
import Proofs.Kit.Separate

/-!
The compiled main loop walks four pieces at a time. Its five live
floating-point numbers are the maximum, sum and four accumulators.
The scalar tail uses the same piece path. At a cut the bank keeps only
the registers read before the next cut writes them.
-/

namespace Lachesis.SealKV

open Front Flow

def arg (i : Nat) : Term := .var i

def ctaT : Term := .var 10
def tidT : Term := .var 11
def rowT : Term := .var 12
def laneT : Term := .var 13
def batchT : Term := .var 14
def remT : Term := .var 15
def headT : Term := .var 16
def queryT : Term := .var 17
def cacheT : Term := .var 18
def lengthT : Term := .var 19
def warpT : Term := .var 20
def countT : Term := .var 21
def parityT : Term := .var 22
def pieceT : Term := .var 23
def slotT : Term := .var 24
def remainT : Term := .var 25
def logT : Term := .var 26
def tailT : Term := .var 27

def add32 (x y : Term) : Term := .binary (.add 32) x y
def add64 (x y : Term) : Term := .binary (.add 64) x y
def shift (w : Nat) (x : Term) (k : Nat) : Term := .binary (.shl w) x (.lit k)
def wide (sg : Bool) (x y : Term) : Term := .binary (.mulWide 32 sg) x y
def eq32 (x y : Term) : Term := .binary (.setp .eq 32 false) x y
def neg32 (x : Term) : Term := .unary (.neg 32) x

def scaledHeads : Term := .binary (.mulLo 32) (arg 6) (arg 5)
def remainder : Term := .binary (.sub 32) rowT (.binary (.mulLo 32) batchT scaledHeads)
def queryTerm : Term := .binary (.sub 32) remT (.binary (.mulLo 32) headT (arg 6))
def opLane : Term := add64 (arg 0) (wide false laneT (.lit 16))
def tailTerm : Term := .binary (.and 32) countT (.lit 3)
def mainRemain : Term := neg32 (.binary (.and 32) countT (.lit 2147483644))
def mainSlot : Term := add32 (shift 32 warpT 1) (.lit 4)
def tailSlot : Term := shift 32 (add32 warpT pieceT) 1

def startBank : Bindings := [(0,some ctaT),(1,some (.lit 256)),(2,some tidT)]

def layout : List (Nat × Nat × Nat) :=
  [(262144,8,8), (524288,8,8), (786432,8,8), (1048576,8,8), (1310720,4,4),
   (1572864,4,4), (1835008,4,4), (2097152,8,8), (2359296,4,4), (2621440,8,8)]

def params : List Access := layout.zipIdx |>.map fun ((base,k,_),i) =>
  .ordinary (.load (.sp .param) k (.lit base) (some (arg i)))

def bindTo (bs : List (Nat × Term)) : Nat → Term :=
  fun n => (bs.lookup n).getD (.var n)

def arrives (pc : Nat) (bs : Bindings) (xs : List (Nat × Term) := []) : Nat → Bank → Bool :=
  fun pc' b => pc' == pc && realizes b (bindTo xs) (fun i => i != 26) bs

def argumentRegs : Bindings := (List.range 10).map (fun i => (i+3, some (arg i)))
def rowRegs : Bindings := [(17,some rowT),(18,some laneT)]
def rowTest (outside : Bool) : Rules :=
  [(.binary (.shr 32 false) (.ternary (.madLo 32) ctaT (.lit 256) tidT) (.lit 5), rowT),
   (.binary (.and 32) tidT (.lit 31), laneT),
   (.binary (.setp .ge 32 true) rowT (arg 4), .lit outside.toNat)]

def divBatchRegs : Bindings := argumentRegs ++ rowRegs ++ [(20,some scaledHeads)]
def remStartRegs : Bindings := (21,some batchT) :: divBatchRegs
def divHeadRegs : Bindings := remStartRegs ++ [(23,some remT)]
def lengthRegs : Bindings := (24,some headT) :: divHeadRegs

def rowCheck (d : KDecoded) (outside : Bool) : Bool :=
  Path.check d.body (simplify (rowTest outside)) 19
    (if outside then fun pc _ => pc == 232 else arrives 19 divBatchRegs) 20 0 (bank startBank) params

def remCheck (d : KDecoded) : Bool :=
  Path.check d.body (simplify [(remainder,remT)]) 22
    (arrives 22 divHeadRegs) 2 20 (bank remStartRegs) []

/-- The optional two pointer arguments give three length lookup paths. -/
inductive LengthSource | host | sequence | map
  deriving DecidableEq, Repr

def lengthTests (mode : LengthSource) (live split : Bool) : Rules :=
  [(.binary (.setp .eq 64 false) (arg 7) (.lit 0), .lit (decide (mode = .host)).toNat),
   (.binary (.setp .lt 32 true) (if mode = .host then arg 8 else lengthT) (.lit 1), .lit (!live).toNat),
   (.binary (.setp .lt 32 true) countT (.lit 2), .lit (!split).toNat)] ++
  if mode = .host then [] else
    [(.binary (.setp .eq 64 false) (arg 9) (.lit 0), .lit (decide (mode = .sequence)).toNat)]

def slotLoad : Term := .disp (add64 (arg 9) (wide true batchT (.lit 4))) 64 0
def lengthLoad (cached : Bool) : Term :=
  .disp (add64 (arg 7) (wide true (if cached then cacheT else batchT) (.lit 4))) 64 0

def tableLoad : Term :=
  .disp (add64 (arg 2) (wide true (shift 32 (.ternary (.madLo 32) batchT (arg 5) headT) 2) (.lit 4))) 64 0

def lengthAccesses (mode : LengthSource) (live : Bool) : List Access :=
  (match mode with
  | .host => []
  | .sequence => [.input (lengthLoad false) [some lengthT]]
  | .map => [.input slotLoad [some cacheT], .input (lengthLoad true) [some lengthT]]) ++
  (if live then [.input tableLoad [some warpT,some countT,some parityT,none]] else [])

def setupRegs : Bindings :=
  rowRegs ++ [(3,some (arg 0)),(4,some (arg 1)),(6,some (arg 3)),(9,some (arg 6)),
    (23,some remT),(24,some headT),(38,some warpT),(39,some countT),(40,some parityT)]

def lengthCheck (d : KDecoded) (mode : LengthSource) (live split : Bool) : Bool :=
  Path.check d.body (simplify (lengthTests mode live split)) 44
    (if live && split then arrives 44 setupRegs else fun pc _ => pc == 232)
    21 23 (bank lengthRegs) (lengthAccesses mode live)

def accum : Bindings := [50,51,53,54,55,56].map (·,none)

def finishRegs : Bindings := rowRegs ++ [(6,some (arg 3))] ++ accum

def pieceRegs : Bindings :=
  finishRegs ++ [(4,some (arg 1)),(9,some (arg 6)),(38,some warpT),(40,some parityT),
    (45,some (.unary (.cvt 64 32 true) queryT)), (47,some opLane),
    (48,some tailT),(52,some pieceT)]

def headerRegs (tail : Bool) : Bindings :=
  pieceRegs ++ if tail then [(154,some slotT),(155,some remainT)] else [(58,some slotT),(60,some remainT)]

def setupTests (tail : Bool) : Rules :=
  [(queryTerm,queryT),(tailTerm,tailT),(.binary (.setp .lt 32 false) countT (.lit 4),.lit tail.toNat)]

def setupCheck (d : KDecoded) (tail : Bool) : Bool :=
  Path.check d.body (simplify (setupTests tail)) 66
    (if tail then arrives 179 pieceRegs [(23,.lit 0)] else
      arrives 66 (headerRegs false) [(23,.lit 0),(24,mainSlot),(25,mainRemain)])
    22 44 (bank setupRegs) []

def tailSetupCheck (d : KDecoded) : Bool :=
  Path.check d.body (simplify []) 182
    (arrives 182 (headerRegs true) [(24,tailSlot),(25,neg32 tailT)])
    3 179 (bank pieceRegs) []

/-- PCs at the five copies of the piece body and at their continuations. -/
def piecePC : Fin 5 → Nat × Nat
  | 0 => (66,95)
  | 1 => (95,121)
  | 2 => (121,146)
  | 3 => (146,172)
  | 4 => (182,210)

def firstPieceOffset : Term := .ternary .selp parityT (.lit 0) (eq32 pieceT (.lit 0))

def selectedSlot : Fin 5 → Term
  | 0 => add32 (add32 firstPieceOffset slotT) (.lit 4294967292)
  | 1 => add32 slotT (.lit 4294967294)
  | 2 => slotT
  | 3 => add32 slotT (.lit 2)
  | 4 => add32 firstPieceOffset slotT

def slotRow (site : Fin 5) : Term :=
  add64 (wide true (selectedSlot site) (arg 6)) (.unary (.cvt 64 32 true) queryT)

def logLoad (site : Fin 5) : Term := .disp (add64 (arg 1) (shift 64 (slotRow site) 2)) 64 0
def valueLoad (site : Fin 5) : Term := .disp (add64 opLane (shift 64 (slotRow site) 9)) 64 0

def maskTest : AluOp := .fsetp ⟨false,true,false,false⟩ Float.f32 false 1

def pieceTests (masked : Bool) : Rules :=
  [(.binary maskTest logT (.lit maskedWord), .lit masked.toNat)]

def pieceAccesses (site : Fin 5) (masked : Bool) : List Access :=
  [.input (logLoad site) [some logT]] ++
  if masked then [] else [.input (valueLoad site) [none,none,none,none]]

def pieceCheck (d : KDecoded) (site : Fin 5) (masked : Bool) : Bool :=
  let regs := headerRegs (site == 4)
  Path.check d.body (simplify (pieceTests masked)) (piecePC site).2 (arrives (piecePC site).2 regs)
    29 (piecePC site).1 (bank regs) (pieceAccesses site masked)

def latchTests (tail more tailLeft : Bool) : Rules :=
  [(.binary (.setp .ne 32 false) (add32 remainT (.lit (if tail then 1 else 4))) (.lit 0), .lit more.toNat),
   (eq32 tailT (.lit 0), .lit (!tailLeft).toNat)]

def advance (tail : Bool) : List (Nat × Term) :=
  let stride := if tail then 1 else 4
  [(23,add32 pieceT (.lit stride)),(24,add32 slotT (.lit (2*stride))),
   (25,add32 remainT (.lit stride))]

def latchCheck (d : KDecoded) (tail more tailLeft : Bool) : Bool :=
  let next := if more then arrives (if tail then 182 else 66) (headerRegs tail) (advance tail)
    else if !tail && tailLeft then arrives 179 pieceRegs (advance tail)
    else arrives 215 finishRegs
  Path.check d.body (simplify (latchTests tail more tailLeft)) (if tail then 215 else 179)
    next (if tail then 5 else 7) (if tail then 210 else 172) (bank (headerRegs tail)) []

def outTerm : Term :=
  add64 (add64 (arg 3) (wide false rowT (.lit 256))) (wide false (shift 32 laneT 1) (.lit 4))

def outCvt : AluOp :=
  .fcvt (.flt Float.f32) Float.bf16 2 1 .rn false false false

def outBeforeCvt (second : Bool) : Bindings :=
  (189,some outTerm) ::
  if second then [(193,none),(194,none)]
  else [(190,none),(191,none),(183,none),(53,none),(54,none)]

def outAfterCvt (second : Bool) : Bindings :=
  ((if second then 195 else 192),none) :: outBeforeCvt second

def outStore (second : Bool) : Access :=
  .ordinary (.store (.sp .global) 4 (.disp outTerm 64 (if second then 4 else 0)))

def outBeforeCheck (d : KDecoded) : Bool :=
  Path.check d.body (simplify []) 226 (arrives 226 (outBeforeCvt false)) 11 215 (bank finishRegs) []

def outAfterCheck (d : KDecoded) (second : Bool) : Bool :=
  if second then Path.check d.body (simplify []) 232 (fun pc _ => pc == 232)
    1 231 (bank (outAfterCvt true)) [outStore true]
  else Path.check d.body (simplify []) 230 (arrives 230 (outBeforeCvt true))
    3 227 (bank (outAfterCvt false)) [outStore false]

private def StoreWindow : Flow.Line → Prop
  | (_, .st sem w ..) => sem = .weak ∧ w = .sp .global
  | _ => True

private instance (l : Flow.Line) : Decidable (StoreWindow l) := by
  rcases l with ⟨g,i⟩
  cases i <;> unfold StoreWindow <;> infer_instance

structure Decoded (d : KDecoded) : Prop where
  peers : d.peers = false
  paired : d.paired = false
  sregs : d.sregs = [.ctaid .x, .ntid .x, .tid .x]
  noShared : ∀ v ∈ d.V.vars, v.space ≠ .shared
  names : (d.V.vars.map (·.name)).Nodup
  paramNames : (d.params.map (·.name)).Nodup
  layout : d.params.map (fun v => (v.base,v.size,v.align)) = layout
  paramsApart : ∀ q ∈ d.params, ∀ v ∈ d.params, v ≠ q → Apart v.base v.size q.base q.size
  globals : GlobalsBelow d
  calm : ∀ l ∈ d.body, l.2.calm = true
  lineOK : ∀ l ∈ d.body, Path.lineOK l
  stores : ∀ l ∈ d.body, StoreWindow l
  divBatch : d.body[19]? = some (none, .alu (.div 32 true) 21 [.reg 17,.reg 20])
  divHead : d.body[22]? = some (none, .alu (.div 32 true) 24 [.reg 23,.reg 9])
  exit : d.body[232]? = some (none, .exit)
  row : ∀ b, rowCheck d b = true
  remainder : remCheck d = true
  length : ∀ (m : Fin 3) live split, lengthCheck d ([.host,.sequence,.map][m.val]) live split = true
  setup : ∀ b, setupCheck d b = true
  tailSetup : tailSetupCheck d = true
  piece : ∀ (i : Fin 5) b, pieceCheck d i b = true
  latch : ∀ a b c, latchCheck d a b c = true
  cvt0 : d.body[226]? = some (none,.alu outCvt 192 [.reg 191,.reg 190])
  cvt1 : d.body[230]? = some (none,.alu outCvt 195 [.reg 194,.reg 193])
  outBefore : outBeforeCheck d = true
  outAfter : ∀ b, outAfterCheck d b = true

instance (d : KDecoded) : Decidable (Decoded d) := by
  let P : Prop :=
    d.peers = false ∧ d.paired = false ∧ d.sregs = [.ctaid .x, .ntid .x, .tid .x] ∧
      (∀ v ∈ d.V.vars, v.space ≠ .shared) ∧ (d.V.vars.map (·.name)).Nodup ∧
      (d.params.map (·.name)).Nodup ∧ d.params.map (fun v => (v.base,v.size,v.align)) = layout ∧
      (∀ q ∈ d.params, ∀ v ∈ d.params, v ≠ q → Apart v.base v.size q.base q.size) ∧
      GlobalsBelow d ∧ (∀ l ∈ d.body, l.2.calm = true) ∧ (∀ l ∈ d.body, Path.lineOK l) ∧
      (∀ l ∈ d.body, StoreWindow l) ∧
      d.body[19]? = some (none, .alu (.div 32 true) 21 [.reg 17,.reg 20]) ∧
      d.body[22]? = some (none, .alu (.div 32 true) 24 [.reg 23,.reg 9]) ∧
      d.body[232]? = some (none, .exit) ∧
      (∀ b, rowCheck d b = true) ∧ remCheck d = true ∧
      (∀ (m : Fin 3) live split, lengthCheck d ([.host,.sequence,.map][m.val]) live split = true) ∧
      (∀ b, setupCheck d b = true) ∧ tailSetupCheck d = true ∧
      (∀ (i : Fin 5) b, pieceCheck d i b = true) ∧
      (∀ a b c, latchCheck d a b c = true) ∧
      d.body[226]? = some (none,.alu outCvt 192 [.reg 191,.reg 190]) ∧
      d.body[230]? = some (none,.alu outCvt 195 [.reg 194,.reg 193]) ∧
      outBeforeCheck d = true ∧ ∀ b, outAfterCheck d b = true
  letI : Decidable P := by
    dsimp only [P, Apart]
    repeat' refine @instDecidableAnd _ _ ?_ ?_
    all_goals infer_instance
  exact decidable_of_iff' P (by
    constructor
    · rintro ⟨a,b,c,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s,t,u,v,w,x,y,z,y'⟩
      exact ⟨a,b,c,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s,t,u,v,w,x,y,z,y'⟩
    · rintro ⟨a,b,c,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s,t,u,v,w,x,y,z,y'⟩
      exact ⟨a,b,c,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s,t,u,v,w,x,y,z,y'⟩)

private theorem checked :
    (decodeKernelText text).toOption.any (fun d => decide (Decoded d)) = true := by native_decide

theorem Decoded.of {d : KDecoded} (hd : decodeKernelText text = .ok d) : Decoded d := by
  have h := checked
  rw [hd] at h
  exact of_decide_eq_true h

end Lachesis.SealKV
