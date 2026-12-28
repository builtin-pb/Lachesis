import Kernels.FA4SplitContext.CorrCountdown
import Kernels.FA4SplitContext.CorrSweep
import Kernels.FA4SplitContext.CorrOffsets
import Kernels.FA4SplitContext.CorrVote

/-! # The two possible paths of a correction wakeup
The decision uses all the warp's factors. If taken, even rows voting no
participate in all sixteen tensor operations. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile
open Lachesis.Float (f32)

structure Factors where
  factor : Nat → Nat
  previous : Nat → Nat → Nat
  small : ∀ j < 32, factor j < 2^32
  fit : ∀ i < 8, ∀ j < 16, previous i j < 2^32

def Factors.need (F : Factors) (j : Nat) :=
  (AluOp.fsetp ⟨true,false,false,false⟩ f32 false 1).apply [F.factor j,1065353216]

theorem Factors.bit (F : Factors) (j : Nat) : F.need j = 0 ∨ F.need j = 1 := by
  unfold need
  simp only [AluOp.apply]
  split <;> simp

def Factors.mask (F : Factors) (u : Nat) := votes (3567+232*u) F.need % 2^32
def Factors.meets (F : Factors) (u : Nat) := if F.mask u = 0 then 2 else 20

def shift (tid u : Nat) := 4*(tid%128)+(316+512*u)
def stage (e : Env Reg (Option Nat × Loc)) (B : Nat → Nat → List (Option Nat × Loc))
    (x tid u : Nat) (F : Factors) :=
  Prepare.named e (3564+232*u) (slot tid u) 64 true ::
  read (3565+232*u) (B (shift tid u) 4) (F.factor e.lane) ::
  exchange e (3567+232*u) F.need ::
  (if F.mask u = 0 then [] else sweep e x tid u (F.factor e.lane) F.previous)

def running (i : Nat) (c : FA4SplitContext.Call) (tid x b q h s : Nat) :=
  run (i+1) (base c tid x b q h s)

theorem running_low {i tid x b q h s : Nat} {c : FA4SplitContext.Call} :
    Below 3203 (running i c tid x b q h s) := by
  exact below (ks:=[(3202,2^32-1-(i+1))]) (base_low.grow (by decide)) rfl

private theorem shared_offset {b : Regs} {tid u : Nat} (small : u ≤ 1)
    (line : b.lookup 3194 = some (1024+4*(tid%128))) :
    opd 0 b (.disp 3194 32 (↑(316+512*u : Nat))) = some (1024+shift tid u) := by
  rw [opd,line]
  change some (ofInt 32 ((↑(1024+4*(tid%128) : Nat) : Int) + ↑(316+512*u : Nat))) = _
  congr 1
  rw [show ((↑(1024+4*(tid%128) : Nat) : Int) + ↑(316+512*u : Nat)) = ↑(1024+shift tid u) by
    unfold shift; omega]
  exact ofInt_nat (by unfold shift; omega)

variable {S : Launches} {t : S.Thread} {m n i b q h s : Nat}
  {tail : List (Entry (Option Nat × Loc))} {c : FA4SplitContext.Call}
  {B : Nat → Nat → List (Option Nat × Loc)}
  (ht : t.1.val = 1) (text : OfText (S.prog.env t) forward.line 5309 0)
  (lt : t.2.2.val < 512) (peers : (S.prog.env t).peers full = 32)
include ht text lt peers

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1700000 in
theorem adjust (u : Nat) (unit : u = 0 ∨ u = 1) (F : Factors)
    (mem : (S.prog.env t).bytes (.sp .shared) 4 4 (1024+shift t.2.2.val u) = some (B (shift t.2.2.val u) 4))
    (next : Walk (S.prog.env t) n (3793+232*u) (m+F.meets u)
      (running i c t.2.2.val t.2.1.val b q h s) tail) :
    Walk (S.prog.env t) (n+229) (3564+232*u) m
      (running i c t.2.2.val t.2.1.val b q h s)
      (stage (S.prog.env t) B t.2.1.val t.2.2.val u F ++ tail) := by
  simp only [stage,List.cons_append]
  have live := running_low (c:=c) (i:=i) (tid:=t.2.2.val) (x:=t.2.1.val) (b:=b) (q:=q) (h:=h) (s:=s)
  have offset := shared_offset
    (b:=running i c t.2.2.val t.2.1.val b q h s) (tid:=t.2.2.val) (u:=u) (by omega) rfl
  let k := u
  have pass : k = 0 ∨ k = 1 := unit
  rcases unit with rfl|rfl
  all_goals
    refine syncNamed text peers (slot t.2.2.val k) 64 true rfl rfl rfl (by decide) ?_
    refine get text rfl rfl offset mem (F.small _ (S.prog.env t).lane.isLt) ?_
    refine Go.alu (w:=F.need (S.prog.env t).lane) text rfl rfl rfl rfl rfl rfl ?_
    refine vote text F.need rfl rfl rfl (F.bit _) ?_
    refine Go.alu (w:=ind (F.mask k = 0)) text rfl rfl rfl rfl rfl
      (by rw [a_eq]; rfl) ?_
    by_cases hz : F.mask k = 0
    · rw [if_pos hz,List.nil_append]
      rw [Factors.meets,if_pos hz] at next
      refine Go.taken text rfl rfl rfl (ind_ne.mpr hz) ?_
      exact trim 4 live rfl rfl (Go.mono next (by omega))
    rw [if_neg hz]
    rw [Factors.meets,if_neg hz] at next
    refine Go.past text rfl rfl rfl (ind_zero hz) ?_
    refine trimOne (d:=3203+402*k) (v:=F.factor (S.prog.env t).lane) 4 live rfl rfl rfl ?_
    refine setup_sweep text k pass lt live rfl ?_
    exact all_slabs ht text k pass live F.previous F.fit next

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.adjust
