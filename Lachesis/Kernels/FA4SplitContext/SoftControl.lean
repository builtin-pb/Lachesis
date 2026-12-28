import Kernels.FA4SplitContext.FClass
import Kernels.FA4SplitContext.MatrixLayout

/-! # Address test for the mbarrier arrays below the grant word

A signal cannot target the two return words. Only correction lanes
send their ordinary arrivals. Descriptors and the cyclic K and V
stages use a separate proof of their address-producing registers. -/
namespace Lachesis.FA4SplitContext.Tile.Low
open Front Flow

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Dispatch.Record} {u : Told} {v : Pick}
  {d : Src Reg} {pc n addr : Nat} {permit : Bool}

def keep (a : Nat) := Nat.ble 1296 a

def dataAt (a : Src Reg) (pc : Nat) :=
  match a with
  | .disp r 32 (.ofNat j) =>
    match Band.region r with
    | none => false
    | some b =>
      Nat.ble 1296 (Band.lo b + j) && Nat.blt (Band.hi b+j) (2^32) &&
      ((SoftRegs.rows ++ Epilogue.rows).any fun d => Nat.beq d.reg r && d.on pc)
  | _ => false

noncomputable def above (pc : Nat) (a : Src Reg) :=
  (fixedAt pc a).any keep || dataAt a pc

def valid (permit : Bool) (a : Nat) :=
  Nat.ble 1024 a && Nat.ble a 3400 && Nat.beq (a%8) 0 &&
    (Nat.blt a 1232 || Nat.ble 1248 a || permit)

noncomputable def target (permit : Bool) (pc : Nat) (a : Src Reg) :=
  (fixedAt pc a).any (valid permit) ||
  (List.range 16).all (fun x => (ringAt pc x a).any (valid permit)) ||
  (List.range 512).all fun x =>
    (opd 0 (Live.bank SoftRegs.rows pc x) a).any (valid permit)

variable (H : History c S p f a) (ht : t.1.val=1) (regs : Addresses s)
include H ht regs

theorem above_valid (h : above s.pc d) :
    ∃ b, s.val (S.prog.env t) d = some b ∧ 1296 ≤ b := by
  rcases Bool.or_eq_true_iff.mp h with base|data
  · cases eq : fixedAt s.pc d with
    | none => rw [eq] at base; contradiction
    | some y =>
      rw [eq] at base
      exact ⟨_,fixed_at H ht regs eq,Nat.ble_eq.mp base⟩
  unfold dataAt at data
  split at data
  · rename_i r j
    cases eq : Band.region r with
    | none => rw [eq] at data; contradiction
    | some b =>
      rw [eq] at data
      simp only [Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,List.any_eq_true,Nat.beq_eq] at data
      obtain ⟨⟨lo,hi⟩,d,hd,rfl,active⟩ := data
      obtain ⟨x,kn,ok⟩ : ∃ x, s.regs d.reg=some (d.value x) ∧ Band.ok d x := by
        rcases List.mem_append.mp hd with soft|out
        · obtain ⟨x,hx,v⟩ := regs.soft
          exact ⟨x,v d soft active,SoftRegs.bands hx _ soft⟩
        obtain ⟨x,hx,v⟩ := regs.out
        exact ⟨x,v d out active,Epilogue.bands hx _ out⟩
      simp only [Band.ok,eq,Bool.and_eq_true,Nat.ble_eq] at ok
      refine ⟨d.value x + j,?_,by omega⟩
      rw [TState.val,kn]
      exact congrArg some (ofInt_add (w:=32) (a:=d.value x) (j:=(j : Int)) (by simp) (by omega))
  contradiction

theorem target_valid (h : target permit s.pc d) :
    ∃ b, s.val (S.prog.env t) d = some b ∧ valid permit b := by
  simp only [target,Bool.or_eq_true] at h
  rcases h with (base|ring)|soft
  · cases eq : fixedAt s.pc d with
    | none => rw [eq] at base; contradiction
    | some y =>
      rw [eq] at base
      exact ⟨_,fixed_at H ht regs eq,base⟩
  · exact ring_at H ht regs ring
  obtain ⟨x,hx,kn⟩ := regs.soft
  have one := List.all_eq_true.mp soft x (List.mem_range.mpr hx)
  cases eq : opd 0 (Live.bank SoftRegs.rows s.pc x) d with
  | none => rw [eq] at one; exact False.elim (Bool.false_ne_true one)
  | some y =>
    rw [eq] at one
    exact ⟨_,kn.knows.opd (text H ht) eq,one⟩
end Lachesis.FA4SplitContext.Tile.Low
