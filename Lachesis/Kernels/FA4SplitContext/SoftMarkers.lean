import Kernels.FA4SplitContext.SoftIndex

/-! # Interleaving of named arrivals and return waits

There is one arrival for every key block and a final arrival for
the statistics. The first wait observes initialization. All later
waits include the corresponding 128 correction releases. -/

namespace Lachesis.FA4SplitContext.Soft
open Front Prepare Tile
open Dispatch (Location)
open Corr.Fix (Block)

variable {c : FA4SplitContext.Call} {S : Launches} {p f : Launched}
  {t : S.Thread} {B : Block c} {D : Transcript} {i j : Nat}

noncomputable def gateAt (p f : Launched) (t : S.Thread) (B : Block c) (j : Nat) :=
  atBlock p f t B j + if j = size B then 2 else 6

def gatePC (B : Block c) (j : Nat) :=
  if j = size B then 3307 else if j = 0 then 2648 else 3017

noncomputable def wakeAt (p f : Launched) (t : S.Thread) (B : Block c) : Nat → Nat
  | 0 => atBlock p f t B 0
  | j+1 => atBlock p f t B j + if j = size B then 6 else width f t-1

def wakePC (B : Block c) : Nat → Nat
  | 0 => 2403
  | j+1 => if j = size B then 3316 else if j = 0 then 2893 else 3229

def wake (t : S.Thread) (pc n : Nat) :=
  observe pc (event t 208) (n%2 == 0)

theorem gate_get (pos : 0 < size B) (hj : j < size B+1) :
    (trace p f t B D)[gateAt p f t B j]? = some (arrive64 t (gatePC B j)) := by
  unfold gateAt gatePC
  by_cases eq : j = size B
  · subst j
    simp only [if_true]
    exact final_gate pos
  rw [if_neg eq,if_neg eq]
  exact correction_gate (by omega)

theorem wake_parity (n : Nat) : Phase.odd .parity (n%2) = ((n+1)%2 == 0) := by
  rw [Phase.odd,Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]
  omega

theorem wake_get (pos : 0 < size B) (hj : j < size B+2) :
    (trace p f t B D)[wakeAt p f t B j]? = some (wake t (wakePC B j) j) := by
  cases j with
  | zero => exact read_open pos
  | succ j =>
    rw [wakeAt,wakePC]
    by_cases eq : j = size B
    · subst j
      have len : (priorBlock p f t B ++ blocks f t B D 0 0).length = atBlock p f t B (size B)+3 := by
        rw [List.length_append,blocks_size pos,atBlock,Nat.add_assoc]
      rw [if_pos rfl,if_pos rfl,trace,List.getElem?_append_right (by omega),len,
        show atBlock p f t B (size B)+6-(atBlock p f t B (size B)+3) = 3 by omega]
      change some (observe 3316 (event t 208) (Phase.odd .parity ((0+(0+size B))%2))) =
        some (wake t 3316 (size B+1))
      simp only [Nat.zero_add,wake_parity,wake]
    rw [if_neg eq,if_neg eq,read_scale (by omega),readFlag,wake_parity]
    rfl

theorem wake_lt_gate (hj : j < size B+1) :
    wakeAt p f t B j < gateAt p f t B j := by
  cases j with
  | zero =>
    rw [wakeAt,gateAt]
    split <;> omega
  | succ j =>
    have ht : width f t - 1 < width f t := by have := width_le (f:=f) (t:=t); omega
    rw [wakeAt,if_neg (by omega),gateAt]
    exact lt_of_lt_of_le (earlier_block (Nat.lt_succ_self j) ht) (Nat.le_add_right _ _)

theorem gate_lt_wake :
    gateAt p f t B j < wakeAt p f t B (j+1) := by
  have := width_le (f:=f) (t:=t)
  rw [gateAt,wakeAt]
  split <;> omega

theorem wake_sorted (lt : i < j) (hj : j < size B+2) :
    wakeAt p f t B i < wakeAt p f t B j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have edge := (wake_lt_gate (p:=p) (f:=f) (t:=t) (B:=B) (j:=j) (by omega)).trans gate_lt_wake
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|small
    · exact edge
    exact (ih small (by omega)).trans edge

theorem gate_sorted (lt : i < j) (hj : j < size B+1) :
    gateAt p f t B i < gateAt p f t B j := by
  exact earlier_block (p:=p) (f:=f) (t:=t) (B:=B) lt (d:=if i = size B then 2 else 6)
    (by have := width_le (f:=f) (t:=t); split <;> omega) |>.trans_le (Nat.le_add_right _ _)

end Lachesis.FA4SplitContext.Soft

#print axioms Lachesis.FA4SplitContext.Soft.wake_get
