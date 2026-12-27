import Kernels.SparseAttention.Give

/-! # Two shuffles establish the warp and group -/

namespace Lachesis.SparseAttention.History
open Front Flow

variable {k : KLaunch} {d : KDecoded} (H : History k d) (t : Thread k)

def firstRegs (t : Thread k) : Regs :=
  (6,wp t)::(5,t.2.val)::(4,524288)::(3,262144)::startRegs t

def secondRegs (t : Thread k) : Regs :=
  (10,t.2.val/128)::(9,ln t)::(8,1)::(7,wp t)::firstRegs t

set_option maxHeartbeats 600000
set_option maxRecDepth 4096

theorem first : H.Point t 4 4 0 (firstRegs t) := by
  have warp : AluOp.apply (.shr 32 false) [t.2.val,5] = wp t := by
    rw [a_shr_div (P := 32) rfl,Nat.mod_eq_of_lt ((H.setup.thread t).trans (by decide))]
  have a := (H.origin t).alu rfl rfl rfl rfl rfl (a_mov _)
  have b := a.alu rfl rfl rfl rfl rfl (a_mov _)
  have c := b.alu rfl rfl rfl rfl rfl (a_mov _)
  exact c.alu rfl rfl rfl rfl rfl warp

theorem firstOffers : H.PastOffers t 0 (fun _ o => o = ⟨4,wp t⟩) := by
  refine Point.shflOffers (f := wp) (bs := firstRegs) (i := 4) (fun u _ => H.first u)
    rfl rfl (fun _ => rfl) ?_
  intro u hu
  rw [hu,Nat.mod_eq_of_lt ((H.setup.warp t).trans (by decide))]

theorem second : H.Point t 7 7 1 (secondRegs t) := by
  have group : AluOp.apply (.shr 32 false) [t.2.val,7] = t.2.val/128 := by
    rw [a_shr_div (P := 128) rfl,Nat.mod_eq_of_lt ((H.setup.thread t).trans (by decide))]
  have a := (H.first t).shfl (H.firstOffers t) rfl rfl rfl
  have b := a.alu rfl rfl rfl rfl rfl (a_low (x := t.2.val) (w := 32) (k := 5) (y := 31)
    rfl (by decide))
  exact b.alu rfl rfl rfl rfl rfl group

theorem secondOffers : H.PastOffers t 1 (fun _ o => o = ⟨7,t.2.val/128⟩) := by
  refine Point.shflOffers (f := fun u => u.2.val/128) (bs := secondRegs) (i := 7)
    (fun u _ => H.second u) rfl rfl (fun _ => rfl) ?_
  intro u hu
  have := H.setup.thread u
  unfold wp at hu
  omega

theorem common_at : H.Point t 8 8 2 (common t) := by
  refine ((H.second t).shfl (H.secondOffers t) rfl rfl rfl).sel ?_
  repeat' first | refine And.intro rfl ?_ | exact True.intro

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.History.common_at
