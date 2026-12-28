import Kernels.FA4SplitContext.MatrixMatched
import Kernels.FA4SplitContext.CorrNeed

/-! # Register availability along the issued prefix

The initial scan reuses the correction guard's live sets. Between
a load and a rescale store, retain the words, packed pairs and products
of this vector. An edge can also return from the task mailbox. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Prepare Combine.Control
open Dispatch (Record Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {r : Record} {pc : Nat}
  {ds : List Reg} {src : Src Reg} {op : Instr Reg}

def vectorNeed (off reg : Nat) : List Reg :=
  let k := (off-1)/26
  let first := if k = 0 then 0 else 1
  let j := off - (26*k + first)
  let origin := reg + 48*k + first
  let packed := if k = 0 && j ≤ 9 then [] else [reg+24]
  packed ++ List.range' origin (if j = 0 then 0 else
    16 + min (8+(1-first)+8) (j-1) + 2*(j-(18-first)))

def prelude (pc : Nat) : List Reg :=
  if pc < 3321 then [1,2,33,34]
  else if pc ≤ 3492 then Corr.need pc ++ (if 3322 ≤ pc then [2983] else []) ++
    (if 3359 ≤ pc then [3013] else []) ++ (if 3468 ≤ pc then [3115] else [])
  else if pc < 3500 then
    [3102,3103,3013,3115,3109,3044,2983] ++
    List.range' 3138 (min 5 (pc-3492)) ++ (if pc ≥ 3498 then [3100] else []) ++
    (if pc ≥ 3499 then [3143] else [])
  else if pc ≤ 3512 then [3044]
  else if pc ≤ 3520 then
    (if pc = 3513 || pc = 3514 || pc = 3515 then [3155] else []) ++
    (if pc ≥ 3516 then [3158] else []) ++ (if pc ≥ 3517 then [3159] else []) ++
    (if pc ≥ 3520 then [3162] else [])
  else if 5301 ≤ pc && pc ≤ 5305 then [3044]
  else []

def wants (pc : Nat) : List Reg :=
  if pc < 31 || pc ≥ 5309 then [] else
  [0,29,37] ++ prelude pc ++
  (if 3521 ≤ pc && pc ≤ 5047 then [3163] else []) ++
  (if 3550 ≤ pc && pc ≤ 4030 then List.range' 3191 (min 4 (pc-3549)) else []) ++
  (if 3566 ≤ pc && pc ≤ 3581 then [3203] else []) ++
  (if 3582 ≤ pc && pc ≤ 3789 then
    (if pc ≤ 3590 then [3203] else []) ++ vectorNeed (pc-3581) 3217 else []) ++
  (if 3798 ≤ pc && pc ≤ 3813 then [3605] else []) ++
  (if 3814 ≤ pc && pc ≤ 4021 then
    (if pc ≤ 3822 then [3605] else []) ++ vectorNeed (pc-3813) 3619 else [])

def argsPresent (D : List Reg) (xs : List (Src Reg)) :=
  xs.all (fun a => a.reg?.all D.contains)

def creates (D : List Reg) (op : Instr Reg) : Bool :=
  match op with
  | .tcLd .s32x32b false _ _ 0 0 => true
  | .unpack _ _ a => argsPresent D [a]
  | .ld .weak (.sp .shared) 4 _ (.disp 37 32 2384) => D.contains 37
  | _ => (Combine.Control.operands op).any (argsPresent D)

def flows (D : List Reg) (g : Guard Reg) (op : Instr Reg) (d : Nat) : Bool :=
  if op.dsts.contains d then g.isNone && creates D op else D.contains d

noncomputable def feeds (pc : Nat) : Bool :=
  let (g,op) := lineAt pc
  let D := wants pc
  (targets pc 5311 op).all (fun q => (wants q).all (flows D g op)) &&
    match op with
    | .tcSt _ _ _ _ _ xs => !running pc || argsPresent D xs
    | _ => true

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 65536 in
theorem all_feeds : (List.range' 31 5278).all feeds = true := by decide +kernel

end Lachesis.FA4SplitContext.Tile.Matrix.Tensor

