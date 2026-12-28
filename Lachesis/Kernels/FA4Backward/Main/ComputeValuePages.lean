import Kernels.FA4Backward.Main.ComputeValueElected
import Kernels.FA4Backward.Main.PulseSite

/-! # Aligning MMA publication with the ordinal of its last multiply

An elected lane has 53 initial actions counting the key-transpose
test. The steady iterations have 98 actions each. The drain starts
on a new page even when there are no steady iterations. -/

namespace Lachesis.Backward.Main.Issuer
open Front Setup Load Pulse

set_option maxHeartbeats 1300000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {t : S.Thread} {i j k p r : Nat}
  {H : History S} {pos : Nat → Nat}

theorem start_site (D : Setup S) (t : S.Thread) :
    (mmaBook D t).baseAt 0 = site D t 0 := by
  simp [Book.baseAt,Book.page,mmaBook,site,lead,Nat.add_comm]

theorem page_site (he : lane t = leader D t) (hi : i < work D t) :
    (mmaBook D t).baseAt (i+1) = site D t (53+98*i) := by
  have step (k : Nat) : (mmaBook D t).baseAt (k+1) = (mmaBook D t).baseAt k + ((mmaBook D t).turn k).length := by
    unfold Book.baseAt Book.page
    rw [← List.range'_append_1]
    simp [List.flatMap_append,Nat.add_assoc]
  induction i with
  | zero =>
    rw [step,start_site]
    have len : ((mmaBook D t).turn 0).length = 53 := by
      change (warm D t ++ [waitAt t 320 0]).length = 53
      rw [List.length_append,(warm_sites he).1]; rfl
    rw [len]
    unfold site
    omega
  | succ i ih =>
    have len : ((mmaBook D t).turn (i+1)).length = 98 := by
      simp only [mmaBook,Book.sandwich,ite_eq_left (show i < work D t-1 by omega)]
      exact (turn_sites he i).1
    rw [step,len,ih (by omega)]
    unfold site
    omega

def Completion (D : Setup S) (t : S.Thread) (k p i : Nat) : Prop :=
  site D t k < sendAt D t p i 0 ∧
    (Main.actions D t)[sendAt D t p i 0]? = some (.commitBoth t p)

theorem Elected.completion (h : Elected D H t pos)
    (eq : sendAt D t p i 0 = (mmaBook D t).baseAt j+r)
    (hj : j ≤ work D t)
    (lt : site D t k < (mmaBook D t).baseAt j+r)
    (atR : ((mmaBook D t).turn j)[r]? = some (.commitBoth t p)) :
    Completion D t k p i := by
  unfold Completion
  rw [eq]
  exact ⟨lt,(mma_exact D h.role h.even).get (show j < work D t-1+2 by omega) atR⟩

theorem drain_at_work (h : 0 < work D t) :
    (mmaBook D t).turn (work D t) = a1446 D t (work D t-1) := by
  unfold mmaBook
  dsimp only
  conv => lhs; arg 5; rw [show work D t = work D t-1+1 by omega]
  rw [Book.sandwich,ite_eq_right (lt_irrefl _)]

end Lachesis.Backward.Main.Issuer
#print axioms Lachesis.Backward.Main.Issuer.page_site
