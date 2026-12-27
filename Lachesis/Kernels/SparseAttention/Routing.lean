import Kernels.SparseAttention.StartBar
import Kernels.SparseAttention.Election

/-! # Meeting three in the gather and product warps -/

namespace Lachesis.SparseAttention.History
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} (H : History k d)

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

theorem gatherPoint (le : 4 ≤ wp t) (lt : wp t < 8) :
    H.Point t 17 2152 3 (common t) := by
  have a := (H.start_simple (t := t) (by omega)).alu rfl rfl rfl rfl rfl (a_eq _ _)
  unfold wp at le lt
  refine (a.branch (p := 2152) rfl rfl rfl (by rw [ite_eq_right (ind_ne.mpr (by omega))])).sel ?_
  repeat' first | refine And.intro rfl ?_ | exact True.intro

theorem gatherOffers (le : 4 ≤ wp t) (lt : wp t < 8) :
    H.PastOffers t 3 (fun _ o => o = ⟨2152,wp t⟩) := by
  refine Point.shflOffers (f := wp) (bs := common) (i := 17) (fun u e =>
    H.gatherPoint (by omega) (by omega)) rfl rfl (fun _ => rfl) ?_
  intro u hu
  rw [hu,Nat.mod_eq_of_lt (by omega)]

def voter (t : Thread k) : Regs := (2696,full)::common t

theorem productPoint (hw : wp t = 8) : H.Point t 26 2430 3 (voter t) := by
  have wg : t.2.val/128 = 2 := by unfold wp at hw; omega
  have a := (H.start_simple (t := t) (by omega)).alu rfl rfl rfl rfl rfl (a_eq _ _)
  have b := a.branch (p := 128) rfl rfl rfl (by rw [ite_eq_left (ind_eq.mpr (by omega))])
  have c := b.alu rfl rfl rfl rfl rfl (a_ne _ _)
  have d := c.branch (p := 2423) rfl rfl rfl (by rw [ite_eq_right (ind_ne.mpr (by omega))])
  have e := d.alu rfl rfl rfl rfl rfl (a_eq _ _)
  have f := e.branch (p := 2425) rfl rfl rfl (by rw [ite_eq_left (ind_eq.mpr (by omega))])
  have g := f.alu rfl rfl rfl rfl rfl (a_ne _ _)
  have h := g.branch (p := 2427) rfl rfl rfl (by rw [ite_eq_left (ind_eq.mpr (by omega))])
  have i := h.alu rfl rfl rfl rfl rfl (a_mov _)
  have j := i.alu rfl rfl rfl rfl rfl (a_mov _)
  refine (j.alu rfl rfl rfl rfl rfl (a_mov _)).sel ?_
  repeat' first | refine And.intro rfl ?_ | exact True.intro

theorem productOffers (hw : wp t = 8) : H.PastOffers t 3 (fun _ o => o = ⟨2430,0⟩) :=
  Point.electOffers (bs := voter) (i := 26) (fun _ e => H.productPoint (e.trans hw))
    rfl rfl (fun _ => rfl)

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.History.productOffers
