import Kernels.FA4SplitContext.SoftGuide
import Kernels.FA4SplitContext.SoftData

/-! # The common meeting schedule of a softmax warp

The first warp performs extra elections. There is a predecessor
shuffle for a nonzero batch index. Every key block has ten meetings
regardless of which lane releases the upper half.
-/

namespace Lachesis.FA4SplitContext.Soft
open Front Flow Prepare Tile
open W15 (OfferAt Table)

def introduction (c : FA4SplitContext.Call) (b : Nat) : Nat → OfferAt
  | 0 => (2166,fun _ => 0)
  | 1 => (2167,fun _ => 2)
  | 2 => (2186,endpoints c 0)
  | 9 => (2305,fun i => ind (i < b))
  | 10 => if b = 0 then (2314,pairs c 0) else (2311,scanned (c.contribution 0))
  | 11 => if b = 0 then (2315,counts c 0) else (2314,pairs c 0)
  | 12 => (2315,counts c 0)
  | i => W15.round 2208 4 (c.contribution 0) (i-3)

def constant (pc v : Nat) : OfferAt := (pc,fun _ => v)

def roll (tid j : Nat) : Nat → OfferAt
  | 0 => constant (sourcePC j 0) (addr tid 0)
  | 1 => constant (sourcePC j 1) (addr tid 32)
  | 2 => constant (if j = 0 then 2648 else 3017) (syncId tid).val
  | 3 => constant (if j = 0 then 2861 else 3198) 0
  | 4 => constant (storePC j 0) (addr tid 32)
  | 5 => constant (if j = 0 then 2871 else 3208) 0
  | 6 => constant (storePC j 1) (addr tid 48)
  | 7 => constant (if j = 0 then 2884 else 3221) 0
  | 8 => constant (if j = 0 then 2886 else 3223) 0
  | _ => constant (if j = 0 then 2887 else 3224) 0

def launched (b n : Nat) := if n = 0 then 9 else 12+(if b = 0 then 0 else 1)
def origin (w b n : Nat) := setupCount w + launched b n

def proposal (c : FA4SplitContext.Call) (w b n m : Nat) : OfferAt :=
  if m < setupCount w then ((setupTable w).site m,(setupTable w).value m)
  else if m < origin w b n then introduction c b (m-setupCount w)
  else if m < origin w b n+10*n then
    roll (w*32) ((m-origin w b n)/10) ((m-origin w b n)%10)
  else if m = origin w b n+10*n ∧ n ≠ 0 then constant 3307 (syncId (w*32)).val
  else constant 3317 2

def calendar (c : FA4SplitContext.Call) (w b n : Nat) : Table where
  site i := (proposal c w b n i).1
  value i := (proposal c w b n i).2

variable {c : FA4SplitContext.Call} {w b n j i tid : Nat}

theorem first_part (hi : i < setupCount w) :
    (calendar c w b n).site i = (setupTable w).site i ∧
      (calendar c w b n).value i = (setupTable w).value i := by
  simp [calendar,proposal,hi]

theorem scan_part (hi : i < launched b n) :
    proposal c w b n (setupCount w+i) = introduction c b i := by
  rw [proposal,if_neg (by omega),if_pos (by unfold origin; omega),Nat.add_sub_cancel_left]

theorem block_part (hj : j < n) (hi : i < 10) :
    proposal c w b n (origin w b n+10*j+i) = roll (w*32) j i := by
  have le : setupCount w ≤ origin w b n := Nat.le_add_right _ _
  rw [proposal,if_neg (by omega),if_neg (by omega),if_pos (by omega),
    show (origin w b n+10*j+i-origin w b n)/10 = j by omega,
    show (origin w b n+10*j+i-origin w b n)%10 = i by omega]

theorem report_part (hn : 0 < n) :
    proposal c w b n (origin w b n+10*n) = constant 3307 (syncId (w*32)).val := by
  have le : setupCount w ≤ origin w b n := Nat.le_add_right _ _
  rw [proposal,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]

theorem last_part :
    proposal c w b n (origin w b n+10*n+(if n=0 then 0 else 1)) = constant 3317 2 := by
  have le : setupCount w ≤ origin w b n := Nat.le_add_right _ _
  rw [proposal,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by split_ifs <;> omega)]

theorem warp_sync : (syncId (tid/32*32)).val = (syncId tid).val := by
  unfold syncId Corr.Fix.slot stage
  simp only
  rw [show tid/32*32/32=tid/32 by omega,show tid/32*32/128=tid/128 by omega]

theorem warp_address (a : Nat) : addr (tid/32*32) a = addr tid a := by
  unfold addr stripe stage tensorAddr
  rw [show tid/32*32/32=tid/32 by omega,show tid/32*32/128=tid/128 by omega]

theorem roll_part (hj : j < n) (hi : i < 10) :
    proposal c (tid/32) b n (origin (tid/32) b n+10*j+i) = roll tid j i := by
  rw [block_part hj hi]
  interval_cases i <;> simp only [roll,warp_sync,warp_address]

end Lachesis.FA4SplitContext.Soft
