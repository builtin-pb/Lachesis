import Kernels.FA4SplitContext.FClass

/-! # Fixed, rotating and per-lane addresses disjoint from the grant word -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.WordGuard
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {u : Told} {v : Pick}
  {i k pc x addr n al : Nat} {d : Src Reg} {op : Instr Reg} {y : Ev Location}

def keep (addr : Nat) := Nat.blt addr 1336 || Nat.ble 1340 addr
def avoids (addr n : Nat) := Nat.ble (addr+n) 1336 || Nat.ble 1340 addr

open Band in
def check (T : List Live) (pc n : Nat) (a : Src Reg) : Bool :=
  match a with
  | .disp r 32 (.ofNat j) =>
    match region r with
    | none => false
    | some b =>
      (Nat.ble (hi b+j+n) 1336 || Nat.ble 1340 (lo b + j)) &&
      Nat.blt (hi b + j) (2^32) &&
      T.any fun d => Nat.beq d.reg r && d.on pc
  | _ => false

open Band in
theorem address {e : Env Reg Dispatch.Location} {s : State} {a : Src Reg}
    {T : List Live} {x n : Nat} (known : Live.Known T x s)
    (good : Good T x) (yes : check T s.pc n a) :
    ∃ b, s.val e a = some b ∧ avoids b n := by
  unfold check at yes
  split at yes
  · rename_i r j
    cases eq : region r with
    | none => rw [eq] at yes; contradiction
    | some b =>
      rw [eq] at yes
      simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.blt_eq,
        List.any_eq_true,Nat.beq_eq] at yes
      obtain ⟨⟨away,cap⟩,d,hd,rfl,active⟩ := yes
      have bound := good _ hd
      simp only [ok,eq,Bool.and_eq_true,Nat.ble_eq] at bound
      refine ⟨d.value x + j,?_,?_⟩
      · rw [TState.val,known _ hd active]
        exact congrArg some (ofInt_add (w:=32) (a:=d.value x) (j:=(j : Int)) (by simp) (by omega))
      simp only [avoids,Bool.or_eq_true,Nat.ble_eq]
      omega
  contradiction

noncomputable def separated (pc n : Nat) (d : Src Reg) : Bool :=
  (fixedAt pc d).any (fun x => avoids x n) ||
  check SoftRegs.rows pc n d || check Epilogue.rows pc n d ||
  (List.range 16).all (fun x => (ringAt pc x d).any (fun y => avoids y n))

variable (H : History c S p f a) (ht : t.1.val = 1) (regs : Addresses s)
include H ht regs

theorem clear_at (ok : separated s.pc n d) :
    ∃ addr, s.val (S.prog.env t) d = some addr ∧ avoids addr n := by
  simp only [separated,Bool.or_eq_true] at ok
  rcases ok with ((base|soft)|out)|ring
  · cases h : fixedAt s.pc d with
    | none => rw [h] at base; contradiction
    | some y =>
      rw [h] at base
      exact ⟨y,fixed_at H ht regs h,base⟩
  · obtain ⟨x,hx,hk⟩ := regs.soft
    exact address hk (SoftRegs.bands hx) soft
  · obtain ⟨x,hx,hk⟩ := regs.out
    exact address hk (Epilogue.bands hx) out
  exact ring_at H ht regs ring

end Lachesis.FA4SplitContext.Tile.Matrix.WordGuard
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.WordGuard.clear_at
