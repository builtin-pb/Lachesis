import Kernels.FA4SplitContext.SoftFeedPlan

/-! # The preceding generation has been received before each reuse

The next score commit follows the two preceding matrix waits.
Conversely a new probability release follows receipt of its own score,
which traces back to that commit. In the first direction just one of
the 128 softmax arrivals suffices. -/
namespace Lachesis.FA4SplitContext.Soft.Feed
open Front Flow Tile Exec Ring2
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x u j i k m n o d : Nat}
  {e q : H.E} {w : Port}

structure Driver (H : History c S p f a) (x u : Nat) : Prop where
  prior : ∀ ⦃j e⦄, Commit H x u (j+1) e → ∀ w : Port, w ≠ .score →
    ∃ q, Received H x u w j q ∧ H.X.Before q e
  floor : ∀ ⦃w j q⦄, w ≠ .score → Received H x u w (j+1) q →
    ∃ r, Received H x u w j r ∧ H.X.po r q

def Recycled (H : History c S p f a) (x u : Nat) :=
  ∀ ⦃t j e⦄, Link.Lane x 2 t → CorrPost H t u (j+1) e → (plan H x u).Earlier H.X e →
    ∃ q, Received H x u .lower j q ∧ H.X.Before q e

variable (C : Certified H) (hu : u < 2) (M : Driver H x u)
include C hu M

private theorem backward (lane : Link.Lane x u t) (ne : w ≠ .score)
    (which : Probability f t o k) (sent : Post H t o (j+1) e)
    (past : (plan H x u).Earlier H.X e) :
    ∃ q, Take H x u (j+1) q w ∧ H.X.Before q e := by
  have hw : t.2.2.val<256 := by have := lane.group; omega
  obtain ⟨q,h,_,edge⟩ := sent.earlier C lane.launch hw which
  have got : Take H x u (j+2) q .score := .soft lane rfl h
  obtain ⟨r,s,prev,_⟩ := past .score (j+2) q got edge (j+1) (Nat.lt_succ_self _) 0
    (by rw [Port.slots]; exact Nat.zero_lt_succ 0)
  change Offer _ _ _ _ _ _ _ at s
  cases s with
  | commit _ update =>
    obtain ⟨a,heard,before⟩ := M.prior update w ne
    exact ⟨a,.matrix ne rfl heard,before.trans (prev.trans edge)⟩

theorem reuse (R : Recycled H x u) (arr : Offer H x u (j+1) d e w)
    (past : (plan H x u).Earlier H.X e) :
    ∃ q, Take H x u (j+1) q w ∧ H.X.Before q e := by
  cases arr with
  | commit _ update =>
    obtain ⟨q,received,before⟩ := M.prior update .lower (by intro h; cases h)
    have got : Take H x u (j+1) q .lower := .matrix (by intro h; cases h) rfl received
    obtain ⟨r,s,prev,_⟩ := past .lower (j+1) q got before j (Nat.lt_succ_self _) 0
      (by rw [Port.slots]; change 0<256; decide)
    change Offer _ _ _ _ _ _ _ at s
    cases s with
    | @low t lane _ sent =>
      have hw : t.2.2.val<256 := by have := lane.group; omega
      obtain ⟨a,heard,_,edge⟩ := sent.earlier C lane.launch hw
        (k:=11) (.inl ⟨rfl,rfl⟩)
      exact ⟨a,.soft lane rfl heard,edge.trans (prev.trans before)⟩
    | corrected _ seat _ => omega
  | low lane _ sent =>
    exact backward C hu M lane (by intro h; cases h) (k:=11) (.inl ⟨rfl,rfl⟩) sent past
  | high lane _ won sent =>
    exact backward C hu M lane (by intro h; cases h) (k:=17) (.inr ⟨rfl,rfl,won⟩) sent past
  | corrected lane _ sent =>
    obtain ⟨a,received,before⟩ := R lane sent past
    exact ⟨a,.matrix (by intro h; cases h) rfl received,before⟩

theorem floor (h : Take H x u (j+2) e w) :
    ∃ q, Take H x u (j+1) q w ∧ H.X.po q e := by
  cases h with
  | @soft t i lane next heard =>
    obtain rfl : i=j+1 := (Nat.succ.inj next).symm
    have hw : t.2.2.val<256 := by have := lane.group; omega
    obtain ⟨r,prior,po⟩ := heard.previous C lane.launch hw
    exact ⟨r,.soft lane rfl prior,po⟩
  | @matrix w i port next got =>
    obtain rfl : i=j+1 := (Nat.succ.inj next).symm
    obtain ⟨r,prior,po⟩ := M.floor port got
    exact ⟨r,.matrix port rfl prior,po⟩

end Lachesis.FA4SplitContext.Soft.Feed
#print axioms Lachesis.FA4SplitContext.Soft.Feed.reuse
