import Kernels.FA4SplitContext.CopyClassRecord

/-! # Which parts of a transfer can write payload bytes -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Corr.Fix (Block)
open Corr.Fix.Output (atByte)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c} {R : Runner H B t}
  {i j k o idx amt n sig : Nat} {tx : Int} {raw : Val}
  {z e : H.E} {r : Record} {b : Access Location H.E .unit} {y : Ev Location}

private theorem signal_low (hi : 2432≤o) (lo : sig<64)
    (s : H.X.ev e=.unit z (.signal (shared t.2.1.val sig 8) (.mb n tx) raw))
    (hit : H.X.In e (atByte t.2.1.val o)) : False := by
  rw [In,fp_unit s] at hit
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
      (some 1,.byte "__dynamic_shmem__0" (some (t.2.1.val,none)) o) := inferInstance
  obtain ⟨_,_,eq⟩ := W15.shared_byte (x:=t.2.1.val) (o:=sig) (n:=8) (lone.mem.mp hit)
  simp at eq
  omega

set_option maxHeartbeats 800000 in
theorem Runner.payload (U : H.Units) (pt : R.Point i j) (hr : (H.runs t)[i]?=some r)
    (ev : H.X.ev z=.own t (t,i) 0 y) (unit : H.X.ev e=.unit z b)
    (wr : H.X.Writes e) (hi : 2432≤o) (hit : H.X.In e (atByte t.2.1.val o))
    (packet : Bank.Packet t.2.1.val sig amt idx r) (lo : sig<64) : R.StripWrite j e := by
  obtain rfl := packet.issued hr ev
  cases packet with
  | @direct src dst tail amt v w =>
    obtain ⟨ix,act,all⟩ := U hr ev
    obtain ⟨m,lt,rfl⟩ := all _ _ unit
    have small : m<4 := by split at lt <;> simp at lt <;> omega
    interval_cases m
    · rw [Writes,acc?,act 0 ⟨src,.read .weak (.feed .src) v⟩ rfl] at wr
      cases wr
    · exact ⟨i,z,dst,pt,ev,.inl ⟨ix 0,act 1 ⟨dst,.copy 0⟩ rfl⟩⟩
    · exact (signal_low (t:=t) hi lo (n:=0) (tx:= -amt) (raw:=w)
        (act 2 (.signal (shared t.2.1.val sig 8) (.mb 0 (-amt)) w) rfl) hit).elim
    have nonempty : tail.isEmpty=false := by
      cases h : tail.isEmpty
      · rfl
      simp [h] at lt
    exact ⟨i,z,tail,pt,ev,.inr
      (act 3 ⟨tail,.write .weak 0⟩ (by rw [if_neg (by simp [nonempty])];rfl))⟩
  | @indirect addr slot src dst tail amt v u w =>
    obtain ⟨ix,act,all⟩ := U hr ev
    obtain ⟨m,lt,rfl⟩ := all _ _ unit
    have small : m<5 := by split at lt <;> simp at lt <;> omega
    interval_cases m
    · rw [Writes,acc?,act 0 ⟨slot,.read .weak (.feed (.map addr)) v⟩ rfl] at wr
      cases wr
    · rw [Writes,acc?,act 1 ⟨src,.read .weak (.feed .src) u⟩ rfl] at wr
      cases wr
    · exact ⟨i,z,dst,pt,ev,.inl ⟨ix 1,act 2 ⟨dst,.copy 1⟩ rfl⟩⟩
    · exact (signal_low (t:=t) hi lo (n:=0) (tx:= -amt) (raw:=w)
        (act 3 (.signal (shared t.2.1.val sig 8) (.mb 0 (-amt)) w) rfl) hit).elim
    have nonempty : tail.isEmpty=false := by
      cases h : tail.isEmpty
      · rfl
      simp [h] at lt
    exact ⟨i,z,tail,pt,ev,.inr
      (act 4 ⟨tail,.write .weak 0⟩ (by rw [if_neg (by simp [nonempty])];rfl))⟩

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Runner.payload
