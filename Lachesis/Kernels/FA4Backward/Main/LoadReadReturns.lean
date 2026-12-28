import Kernels.FA4Backward.Main.LoadReadSelected
import Kernels.FA4Backward.Main.LoadReadWordSites

/-! # Returning an operand page

The paired commit at the end of the last shared read supplies
both CTAs with one receive on their local return word. -/

namespace Lachesis.Backward.Main.Issuer
open Front Setup Load

set_option maxHeartbeats 300000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {i j k s q : Nat} {z : Feed} {b : Nat → Nat} {a : Act}


theorem front_act (h : Selected D t) (hit : (warm D t)[k]? = some a) :
    (Main.actions D t)[site D t k]? = some a := by
  have w : ((mmaBook D t).turn 0)[k]? = some a := by
    change (warm D t ++ [waitAt t 320 0])[k]? = _
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1,hit]
  have actual := (mma_exact D h.role h.even).get (by simp [mmaBook]) w
  rw [start_site] at actual
  simpa only [site,Nat.add_assoc,Nat.zero_add] using actual

theorem next_act (h : Selected D t) (hs : s+1 < work D t)
    (hit : (turn D t s)[k]? = some a) :
    (Main.actions D t)[site D t (53+98*s+k)]? = some a := by
  have w : ((mmaBook D t).turn (s+1))[k]? = some a := by
    simp only [mmaBook,Book.sandwich,ite_eq_left (show s < work D t-1 by omega)]
    exact hit
  have actual := (mma_exact D h.role h.even).get (show s+1 < work D t-1+2 by omega) w
  rw [page_site h.elect (show s < work D t by omega)] at actual
  simpa only [site,Nat.add_assoc] using actual

theorem last_act (h : Selected D t) (hs : s+1 = work D t)
    (hit : (a1446 D t s)[k]? = some a) :
    (Main.actions D t)[site D t (53+98*s+k)]? = some a := by
  have w : ((mmaBook D t).turn (s+1))[k]? = some a := by
    rw [hs,drain_at_work (by omega),show work D t-1 = s by omega]
    exact hit
  have actual := (mma_exact D h.role h.even).get (show s+1 < work D t-1+2 by omega) w
  rw [page_site h.elect (show s < work D t by omega)] at actual
  simpa only [site,Nat.add_assoc] using actual

theorem Selected.returns (h : Selected D t) (hi : i+1 < work D t)
    (tile : z = .q ∨ z = .g ∨ z = .qt) :
    (Main.actions D t)[z.sendAt false D t i 0]? = some (.commitBoth t (z.ready+8)) := by
  rcases tile with rfl|rfl|rfl
  · cases i with
    | zero =>
      rw [(head_words h.elect h.even).2.2.2.1]
      exact front_act h (front_windows h.elect).2.1
    | succ s =>
      have low : s+1 < work D t := by omega
      rw [(next_words h.elect h.even low).2.2.2.1]
      exact next_act h low (next_windows h.elect s).2.2.2.1
  · cases i with
    | zero =>
      rw [(head_words h.elect h.even).2.2.2.2]
      exact front_act h (front_windows h.elect).2.2.2.2
    | succ s =>
      have low : s+1 < work D t := by omega
      rw [(next_words h.elect h.even low).2.2.2.2.1]
      exact next_act h low (next_windows h.elect s).2.2.2.2.2.2
  rw [(next_words h.elect h.even hi).2.2.2.2.2]
  exact next_act h hi (next_windows h.elect i).2.2.2.2.1

end Lachesis.Backward.Main.Issuer
#print axioms Lachesis.Backward.Main.Issuer.Selected.returns
