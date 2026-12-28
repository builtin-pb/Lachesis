import Kernels.FA4SplitContext.FAway
import Kernels.FA4SplitContext.FLive
import Proofs.Kit.Flow.Arith

/-! # Bounds on shared addresses formed from a thread identifier

The two statistics buffers end just below the barriers at 3392.
The epilogue's transposed rows start at or above 4096. The proof
checks a bound once per base register, independent of how many
instructions reuse that base.
-/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow

namespace Band
inductive Region where
  | flag
  | stats
  | row
  | tile
  deriving DecidableEq

def region : Nat → Option Region
  | 1836 | 1837 | 1847 | 1849 | 2979 => some .flag
  | 1854 => some .stats
  | 3194 | 4667 => some .row
  | 4044 | 4052 | 4079 | 4084 | 4111 | 4116 | 4140 | 4145 | 4486 | 4577
  | 4699 | 4707 | 4734 | 4739 | 4766 | 4771 | 4795 | 4800 | 5138 | 5214 => some .tile
  | _ => none

def lo : Region → Nat
  | .tile => 4096
  | _ => 1024
def hi : Region → Nat
  | .tile => 131071
  | .row => 1532
  | .stats => 2044
  | .flag => 1256

def ok (d : Live) (x : Nat) :=
  match region d.reg with
  | none => true
  | some b => Nat.ble (lo b) (d.value x) && Nat.ble (d.value x) (hi b)

def Good (T : List Live) (x : Nat) := ∀ d ∈ T, ok d x

def check (T : List Live) (pc n : Nat) (a : Src Reg) : Bool :=
  match a with
  | .disp r 32 (.ofNat j) =>
    match region r with
    | none => false
    | some b =>
      (Nat.ble (hi b+j+n) 3392 || Nat.ble 3424 (lo b + j)) &&
      Nat.blt (hi b + j) (2^32) &&
      T.any fun d => Nat.beq d.reg r && d.on pc
  | _ => false

theorem address {e : Env Reg Dispatch.Location} {s : State} {a : Src Reg}
    {T : List Live} {x n : Nat} (known : Live.Known T x s)
    (good : Good T x) (yes : check T s.pc n a) :
    ∃ b, s.val e a = some b ∧ outside b n := by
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
      simp only [outside,Bool.or_eq_true,Nat.ble_eq]
      omega
  contradiction

end Band
end Lachesis.FA4SplitContext.Tile
