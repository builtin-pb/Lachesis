import Kernels.FA4SplitContext.W15ElectionRoute

/-! # Uniform operands and regions of independent work

A lane may choose either edge around its query loads, local arithmetic,
atomic increment or publication. These short regions never change a
common operand or advance the meeting ordinal. -/
namespace Lachesis.FA4SplitContext.W15.Uniform
open Front Flow Combine.Control

def bank (pc : Nat) : List Nat :=
  let b := [311,312]
  let d := 338::b
  let w := [311,338,369,424]
  let y := 474::w
  let h := 526::y
  let l := [530,531,474,311,338,369,424]
  let g := [592,474,311,338,369]
  if Nat.blt pc 425 then
    if Nat.beq pc 370 then [1] else if Nat.beq pc 371 then [1,311]
    else if Nat.blt pc 403 then b else d
  else if Nat.blt pc 491 then
    match pc with
    | 425 => 365::d
    | 426 => 367::365::d
    | 427 => 368::367::365::d
    | 428 => 369::368::367::365::d
    | 429 => 369::367::365::d
    | 430 | 431 => 370::369::367::365::d
    | 432 => [370,369,365,371] ++ d
    | 433 => [372,370,369,365,371] ++ d
    | 434 => [373,372,370,369,365,371] ++ d
    | 435 => [373,370,369,365,371] ++ d
    | 436 => [373,367,370,369,365,371] ++ d
    | 488 => [370,369,365,367] ++ d
    | 489 => [421,370,369,365,367] ++ d
    | 490 => [421,370,369,365,367,371] ++ d
    | _ => [370,369,365,371] ++ d
  else if Nat.blt pc 509 then
    match pc with
    | 491 => [369,365,367] ++ d
    | 492 | 493 => [422,369,365,367] ++ d
    | 494 => [422,424,369,365,367] ++ d
    | 495 => [369,365,367] ++ d
    | 496 => [425,369,367] ++ d
    | 497 | 498 | 499 => [426,369] ++ d
    | 500 => [429,426,369] ++ d
    | 501 => [430,429,426,369] ++ d
    | 502 => [431,430,426,369] ++ d
    | 503 => [432,431,430,426,369] ++ d
    | 504 => [430,426,369] ++ d
    | 505 => [433,430,426,369] ++ d
    | 506 => [434,430,426,369] ++ d
    | _ => [432,430,426,369] ++ d
  else if Nat.blt pc 537 then 430::w
  else if Nat.beq pc 537 then [311,338,424,465]
  else if Nat.blt pc 551 then w
  else if Nat.blt pc 602 then y
  else if Nat.blt pc 675 then
    match pc with
    | 602 => h
    | 603 => 528::h
    | 604 => 529::528::h
    | 605 => 528::h
    | 606 => 530::528::h
    | 607 => 526::l
    | 608 => 532::526::l
    | 609 => 533::532::526::l
    | 610 => 534::533::532::526::l
    | 611 => 534::526::l
    | 612 => 534::528::526::l
    | 666 => 528::530::h
    | 667 => 584::528::530::h
    | 668 => 584::528::526::l
    | 669 => 528::h
    | 670 | 671 | 672 | 673 | 674 => 585::528::h
    | _ => if Nat.blt pc 644 then 526::l else 558::526::l
  else if Nat.blt pc 685 then
    match pc with
    | 675 => 528::h
    | 676 => 590::528::h
    | 677 => 591::528::h
    | 678 | 679 | 680 => g
    | 681 => 595::g
    | 682 => [595]
    | 683 => [597]
    | 684 => [597]
    | _ => []
  else []

def joinAt (pc : Nat) : Nat :=
  if Nat.ble 378 pc && Nat.blt pc 382 then 382
  else if Nat.ble 386 pc && Nat.blt pc 402 then 402
  else if Nat.ble 443 pc && Nat.blt pc 447 then 447
  else if Nat.ble 451 pc && Nat.blt pc 467 then 467
  else if Nat.ble 546 pc && Nat.blt pc 550 then 550
  else if Nat.ble 556 pc && Nat.blt pc 560 then 560
  else if Nat.ble 564 pc && Nat.blt pc 580 then 580
  else if Nat.ble 619 pc && Nat.blt pc 623 then 623
  else if Nat.ble 627 pc && Nat.blt pc 643 then 643
  else if Nat.ble 730 pc && Nat.blt pc 734 then 734
  else pc

def known (ds : List Nat) : Src Reg → Bool
  | .reg i => ds.contains i
  | .imm _ => true
  | _ => false

def integral : AluOp → Bool
  | .mov | .add _ | .sub _ | .mulLo _ | .madLo _ | .min .. | .selp | .setp ..
  | .and _ | .or _ | .xor _ | .popc _ => true
  | _ => false

def paramAddr (a : Nat) : Bool :=
  [16,17,18].any (fun i => Nat.beq a (2^18*(i+1)))

def generated (pc : Nat) (d : Nat) : Flow.Line → Bool
  | (none,.alu o x xs) => Nat.beq d x && (Nat.beq pc 537 ||
      (Nat.beq xs.length o.arity && xs.all (known (bank pc)) &&
        integral o))
  | (none,.ld .weak (.sp .param) 4 [x] (.imm a)) => Nat.beq d x && paramAddr a
  | (none,.shfl .idx x p _ b (.imm 31) (.imm _)) =>
      Nat.beq d x && !Nat.beq d p && known (bank pc) b
  | (none,.vote .ballot x _ false (.imm _)) => Nat.beq d x
  | _ => false

def issuing (pc : Nat) : Flow.Line → Bool
  | (none,.shfl _ _ _ a b c (.imm mask)) =>
      Nat.beq mask full && known (Check.need pc) a && known (Check.need pc) b && known (Check.need pc) c
  | (none,.vote .ballot _ a false (.imm mask)) =>
      Nat.beq mask full && known (Check.need pc) a
  | (none,.elect _ _ (.imm mask)) => Nat.beq mask full
  | _ => false

def stable (pc : Nat) : Flow.Line → Bool
  | (some (x,true),.bra _) => (bank pc).contains x || Nat.beq pc 540 || Nat.beq pc 741
  | (_,.bra _) => false
  | _ => true

def progress (pc q : Nat) (l : Flow.Line) : Bool :=
  Nat.beq q 5311 || Nat.beq q 742 ||
    (Nat.ble 370 q && Nat.blt q 742 &&
      (bank q).all fun d => if l.2.dsts.contains d then generated pc d l else (bank pc).contains d)

def apart (pc q : Nat) (l : Flow.Line) : Bool :=
  Nat.beq q 5311 || (Nat.ble 370 q && Nat.blt q 742 && Nat.beq (joinAt q) (joinAt pc)
    && (bank q == bank pc) && (bank q).all (fun d => !l.2.dsts.contains d))

def check (pc : Nat) (l : Flow.Line) : Bool :=
  !l.2.dsts.contains 43 &&
    if Nat.beq (joinAt pc) pc then
      (!l.2.mask.isSome || issuing pc l) && stable pc l &&
        (targets pc 5311 l.2).all (fun q => progress pc q l)
    else !l.2.mask.isSome && (targets pc 5311 l.2).all (fun q => apart pc q l)

noncomputable def checks (pc : Nat) := check pc (Tile.lineAt pc)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3600000 in
private theorem first : (List.range' 370 121).all checks := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3600000 in
private theorem middle : (List.range' 491 111).all checks := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3600000 in
private theorem last : (List.range' 602 73).all checks := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3600000 in
private theorem guard : (List.range' 675 67).all checks := by decide +kernel

theorem good {pc : Nat} (lo : 370 ≤ pc) (hi : pc < 742) : check pc (Tile.lineAt pc) := by
  by_cases a : pc < 491
  · exact List.all_eq_true.mp first _ (List.mem_range'_1.mpr ⟨lo,by omega⟩)
  by_cases b : pc < 602
  · exact List.all_eq_true.mp middle _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases d : pc < 675
  · exact List.all_eq_true.mp last _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp guard _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

end Lachesis.FA4SplitContext.W15.Uniform
#print axioms Lachesis.FA4SplitContext.W15.Uniform.good
