import Kernels.FA4SplitContext.CorrProductLane

/-! # The order of a lane's own transfers
A visited sweep occupies 25 script entries. The earlier lower bound of
five entries also covers a skipped sweep. The cursor is monotone through
both kinds, so gaps in the sequence of accesses cause no problem. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile Exec
variable {c : FA4SplitContext.Call} {S : Launches} {p f f₀ : Launched}
  {H : History c S p f f₀} {B : Block c} {t : S.Thread}
  {i j k d u : Nat} {w r z : H.E} {L : Lane H B t} {a b : Bool}

private noncomputable def spot (H : History c S p f f₀) (B : Block c) (t : S.Thread)
    (u d j : Nat) (store : Bool) :=
  if j<turns c B.b B.s then sliceAt H B t j u (d/16)+store.toNat
  else finalAt H B t u (d/8)

theorem Transfer.bound (A : Transfer L u d j a w) :
    j≤turns c B.b B.s ∧ (a=true → j<turns c B.b B.s ∧ sweeping H B t u j) := by
  cases A with
  | store hj run _ _ _ => exact ⟨hj.le,fun _ => ⟨hj,run⟩⟩
  | load hj _ _ _ _ => exact ⟨hj.le,by nofun⟩
  | last _ _ _ => exact ⟨le_rfl,by nofun⟩

theorem Transfer.active (A : Transfer L u d j a w) (lt : j<turns c B.b B.s) :
    sweeping H B t u j := by
  cases A with
  | load _ h _ _ _ | store _ h _ _ _ => exact h
  | last _ _ _ => exact (lt_irrefl _ lt).elim

private theorem Transfer.position (A : Transfer L u d j a w) (hu : u<2) (hd : d<128) :
    ∃ i x q b, Combine.Point L.path i (spot H B t u d j a) ∧
      UnitAt L.path i x b ∧ H.X.ev q=.own t (t,i) 0 x ∧ H.X.ev w=.unit q b := by
  cases A with
  | load hj run pt ev unit =>
    rw [spot,if_pos hj]
    exact ⟨_,_,_,_,pt,.load hj hu hd run pt _,ev,unit⟩
  | store hj run pt ev unit =>
    rw [spot,if_pos hj]
    exact ⟨_,_,_,_,pt,.store hj hu hd run pt,ev,unit⟩
  | last pt ev unit =>
    rw [spot,if_neg (lt_irrefl _)]
    exact ⟨_,_,_,_,pt,.final hu hd pt _,ev,unit⟩

private theorem Transfer.earlier (A : Transfer L u d j a w) (Z : Transfer L u d k b r)
    (hu : u<2) (hd : d<128) (lt : j<k ∨ j=k ∧ a=false ∧ b=true) :
    spot H B t u d j a < spot H B t u d k b := by
  rcases lt with before|⟨rfl,rfl,rfl⟩
  · have hj := before.trans_le Z.bound.1
    have last := (close_get H B t hj hu (A.active hj) false).2.2
    rw [lowerAt,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel] at last
    have ha : a.toNat ≤ 1 := by cases a <;> decide
    rw [spot,if_pos hj,sliceAt,spot]
    split
    · have mono : cursor H B (2*j+u+1) t ≤ cursor H B (2*k+u) t :=
        cursor_mono H B t (by omega)
      unfold sliceAt
      omega
    have mono : cursor H B (2*j+u+1) t ≤ cursor H B (2*turns c B.b B.s) t :=
      cursor_mono H B t (by omega)
    have lo := out_begin H B t
    have hi := out_step H B t
    unfold finalAt
    interval_cases u <;> omega
  have hj := (Z.bound.2 rfl).1
  rw [spot,spot,if_pos hj,if_pos hj]
  exact Nat.lt_succ_self _

theorem Transfer.serial (A : Transfer L u d j a w) (Z : Transfer L u d k b r)
    (hu : u<2) (hd : d<128) (lt : j<k ∨ j=k ∧ a=false ∧ b=true)
    (writes : H.X.Writes w ∨ H.X.Writes r) : H.X.BasePath w r := by
  obtain ⟨_,_,_,_,pa,ua,ia,wa⟩ := A.position hu hd
  obtain ⟨_,_,_,_,pb,ub,ib,wb⟩ := Z.position hu hd
  exact ua.pipeline ub ia ib wa wb ((pa.order pb).mpr (A.earlier Z hu hd lt)) writes

end Lachesis.FA4SplitContext.Corr.Fix.Block
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.Transfer.serial
