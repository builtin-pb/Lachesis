import Kernels.FA4SplitContext.CopyProgressPayment
import Kernels.FA4SplitContext.CopyProgressFinish
import Kernels.FA4SplitContext.MatrixRingOrder

/-! # Progress through a sequence of alternating transfers
Just the four oldest outstanding transfers have to be returned. The
two Q stages occupy eight extra elections between K0 and V0. -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Progress
open Front Flow Prepare Exec
open Corr.Fix (Block)
open Matrix (Reader)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {σ : Stall c S p f a} {t v l : S.Thread} {B : Block c} {R : Runner σ.H B t}
  {M : Reader σ.H B l} {j k m n : Nat}

def Start (σ : Stall c S p f a) (R : Runner σ.H B t) :=
  ∀ ⦃u⦄, u<2 → Ceiling R (base B+ask u) →
    ∀ ⦃v⦄, InWarp R v → ∀ ⦃sel : Bool⦄ ⦃i b⦄, σ.Waiting v b →
      Soft.Testing σ v b i (shared v.2.1.val (if sel then 8*u else 16+8*u) 8) true → False

theorem space (lt : j<k) : turn j+(Index.parts j+1) ≤ turn k := by
  unfold turn Index.parts
  split_ifs <;> omega

theorem room (hk : k<2*n) : turn k+(Index.parts k+1) ≤ endAt n := by
  have h := space hk
  have eq : turn (2*n)=endAt n := by unfold turn endAt;split <;> omega
  rw [eq] at h
  omega

private theorem absent (bound : Ceiling R (base B+turn k)) (hk : k<2*Soft.size B) :
    ¬ ∃ e, R.Payment k 0 e := by
  rintro ⟨e,charge⟩
  have hit := charge.at_
  rw [if_pos rfl] at hit
  obtain ⟨_,_,pt,act⟩ := hit
  have le := bound pt act.event
  rw [(payment_rank R hk (Nat.zero_le _)).eq] at le
  omega

theorem advance (rnd : σ.Round 1) (U : σ.H.Units) (ready : Ready σ R M)
    (q : Start σ R) (bound : m ≤ base B+endAt (Soft.size B))
    (available : ∀ k<2*Soft.size B, base B+turn k < m → 4≤k → ∃ e, M.Gave (k-4) e) :
    Clear σ R m := by
  intro d lt
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have clear : Clear σ R d := fun j small => ih j small (small.trans lt)
    rintro ⟨top,v,i,b,fp,odd,lane,test,wait,read⟩
    cases test with
    | @enter k hk sel =>
      refine ready (by omega : k<2*Soft.size B+4) ?_ (available k hk lt)
        (absent top hk) lane.launch lane.cta lane.warp (sel:=sel) (fun _ => hk) wait read
      exact fun _ early hj => clear.paid rnd U hj (Nat.add_le_add_left (space early) _)
    | query hu sel => exact q hu top lane (sel:=sel) wait read
    | drain => omega
    | finish => omega

theorem payments (rnd : σ.Round 1) (U : σ.H.Units) (ready : Ready σ R M)
    (q : Start σ R) (hk : k<2*Soft.size B) (returned : 4≤k → ∃ e, M.Gave (k-4) e) :
    Paid R k := by
  refine (advance rnd U ready q (Nat.add_le_add_left (room hk) _) ?_).paid rnd U hk le_rfl
  intro j hj before large
  have le : j≤k := by
    by_contra! lt
    have := space lt
    omega
  rcases le.eq_or_lt with rfl|lt
  · exact returned large
  obtain ⟨_,gave⟩ := returned (by omega)
  exact gave.previous U (by omega) (by omega)

theorem through_queries (rnd : σ.Round 1) (U : σ.H.Units) (ready : Ready σ R M)
    (q : Start σ R) : Clear σ R (base B+12) := by
  apply advance rnd U ready q
  · have := (Soft.extent B σ.H.contract).1
    unfold endAt
    omega
  intro j _ small late
  unfold turn at small
  split at small <;> omega

end Lachesis.FA4SplitContext.Tile.Loader.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Progress.payments
