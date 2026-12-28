import Kernels.FA4SplitContext.FProtected
import Kernels.FA4SplitContext.FVerified

/-! # The two classes of ordinary shared data stores

The work packet occupies the gap between the statistics and the output
tile. Only the softmax code writes below the gap, and only the
correction code uses the transposed tile above it. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Output
open Front Flow Tile
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched} {t : S.Thread}
  {s z : State} {a' : Src Reg} {n : Nat}

/-- Large tile copies start at raw address 3456, offset 2432. -/
def used (j : Nat) := 316 ≤ j ∧ (j < 2368 ∨ 2432 ≤ j)

def atByte (x j : Nat) : Location := (some 1,.byte "__dynamic_shmem__0" (some (x,none)) j)

def place (pc j : Nat) :=
  (2165 ≤ pc ∧ pc < 3318 ∧ j < 2368) ∨ (3321 ≤ pc ∧ pc < 5307 ∧ 2432 ≤ j)

def covers (pc low high n : Nat) :=
  (Nat.ble 2165 pc && Nat.blt pc 3318 && Nat.ble (high+n) 3392) ||
  (Nat.ble 3321 pc && Nat.blt pc 5307 && Nat.ble 3456 low) ||
  (Nat.ble 3408 low && Nat.ble (high+n) 3424)

def site (T : List Live) (pc n : Nat) (d : Src Reg) :=
  match d with
  | .disp r 32 (.ofNat j) =>
    match Band.region r with
    | some b => covers pc (Band.lo b+j) (Band.hi b+j) n &&
      Nat.blt (Band.hi b+j) (2^32) &&
      T.any fun d => Nat.beq d.reg r && d.on pc
    | none => false
  | _ => false

noncomputable def belongs (pc n : Nat) (d : Src Reg) :=
  (fixedAt pc d).any (fun a => covers pc a a n) ||
    site SoftRegs.rows pc n d || site Epilogue.rows pc n d

noncomputable def inspectSite (pc : Nat) : Instr Reg → Bool
  | .st .weak (.sp .shared) k d xs => belongs pc (k*xs.length) d
  | _ => true

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4500000 in
theorem stores :
    (List.range 5309).all (fun pc => inspectSite pc (lineAt pc).2) = true := by
  decide +kernel

def Located (pc addr n : Nat) :=
  ∀ ⦃j⦄, used j → addr ≤ 1024+j → 1024+j < addr+n → place pc j

theorem located {pc low high addr n : Nat} (ok : covers pc low high n) (L : low ≤ addr)
    (R : addr ≤ high) : Located pc addr n := by
  intro j yes left right
  simp only [covers,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at ok
  unfold used at yes
  unfold place
  omega

private theorem resolve {e : Env Reg Location} {T : List Live} {x : Nat}
    (known : Live.Known T x s) (good : Band.Good T x) (ok : site T s.pc n a') :
    ∃ b, s.val e a' = some b ∧ Located s.pc b n := by
  unfold site at ok
  split at ok
  · rename_i r j
    cases eq : Band.region r with
    | none => rw [eq] at ok; contradiction
    | some b =>
      rw [eq] at ok
      simp only [Bool.and_eq_true,Nat.blt_eq,List.any_eq_true,Nat.beq_eq] at ok
      obtain ⟨⟨yes,cap⟩,d,hd,rfl,active⟩ := ok
      have bound := good _ hd
      simp only [Band.ok,eq,Bool.and_eq_true,Nat.ble_eq] at bound
      refine ⟨d.value x+j,?_,located yes (by omega) (by omega)⟩
      rw [TState.val,known _ hd active]
      exact congrArg some (ofInt_add (w:=32) (a:=d.value x) (j:=(j : Int)) (by simp) (by omega))
  contradiction

theorem address (H : History c S p f a) (ht : t.1.val=1) (regs : Addresses s)
    (test : belongs s.pc n a') :
    ∃ b, s.val (S.prog.env t) a' = some b ∧ Located s.pc b n := by
  simp only [belongs,Bool.or_eq_true] at test
  rcases test with (base|soft)|out
  · cases eq : fixedAt s.pc a' with
    | none => rw [eq] at base; contradiction
    | some b =>
      rw [eq] at base
      exact ⟨b,fixed_at H ht regs eq,located base le_rfl le_rfl⟩
  · obtain ⟨x,hx,h⟩ := regs.soft
    exact resolve h (SoftRegs.bands hx) soft
  obtain ⟨x,hx,h⟩ := regs.out
  exact resolve h (Epilogue.bands hx) out

end Lachesis.FA4SplitContext.Corr.Fix.Output

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Output.stores
