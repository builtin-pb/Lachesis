import Kernels.SparseAttention.OutputPlan
import Kernels.SparseAttention.OutputPair
import Kernels.SparseAttention.CancelReaders
import Kernels.SparseAttention.Alloc

/-! # Register boundaries for the four output batches -/

namespace Lachesis.SparseAttention.Output
open Front Lachesis.Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {live : Bool} {a : Nat}

def base (t : Thread k) (r i : Nat) : Regs :=
  (inRegs t r i false 0).take 8

noncomputable def ds (j : Nat) : List Nat :=
  match (line (loadPC j)).2 with
  | .tcLd _ _ ds _ _ _ => ds
  | _ => []

noncomputable def vals64 (j : Nat) (xs : Nat → Nat) : Regs :=
  ((ds j).zip ((List.range 64).map xs)).reverse

noncomputable def dead (j : Nat) (live : Bool) : Regs :=
  if live then [] else vals64 j (fun _ => 0)

def shared (live : Bool) (a : Nat) : Regs :=
  [(1641,(!live).toNat),(1640,cat 32 (factor live a) (factor live a))]

def generic (s l v : Nat) := 1099511627776 + adr (offset s l v)

def permutation (s l : Nat) : Regs :=
  (List.range 8).map fun v => (1673-3*v,1099511627776+adr (Layout.sw 128 (offset s l v)))

def addresses (s l : Nat) : Regs :=
  (List.range 8).map fun v => (1704+29*v,adr (dest s l 0 v))

def source (t : Thread k) (s : Nat) := adr (65536*s + 16384*wp t)

def regs (t : Thread k) (s j : Nat) (live : Bool) (a : Nat) : Regs :=
  shared live a ++ if j = 0 then [(1636,generic s t.2 0)]
    else (1915,source t s) :: addresses s t.2

theorem factor_lt (ha : a < 2^32) : factor live a < 2^32 := by
  cases live
  · exact (show one < 2^32 by decide)
  · exact ha

theorem masked_off {x y a : Nat} (h : live = false) :
    masked live x = 0 ∧ masked live y = 0 ∧ factor live a = one := by subst live; exact ⟨rfl,rfl,rfl⟩

theorem flag (hw : wp t < 4) : t.2.val < 128 := by unfold wp at hw; omega

end Lachesis.SparseAttention.Output
