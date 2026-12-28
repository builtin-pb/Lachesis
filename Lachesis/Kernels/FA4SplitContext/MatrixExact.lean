import Kernels.FA4SplitContext.MatrixPlan
import Kernels.FA4SplitContext.W15Reached

/-! # W12 at every visible cut, conditional on the CTA handle read

Each peer has the same table. The peer may be stopped earlier, and
its list of issued instructions may omit all the guarded operations.
The induction is on meeting ordinal, shared across those variants. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare
open W15 (Script Role Table OfferAt)
open Dispatch (Location)

variable {S : Launches} {t : S.Thread} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {u v : List OfferAt} {es xs : List (Entry Location)}
  {pc x i b m : Nat} {K : Table} {value : Nat → Nat} {winner : Fin 32}

def Handle (H : History c S p f a) (x : Nat) : Prop :=
  ∀ t : S.Thread, t.1.val = 1 → t.2.1.val = x → t.2.2.val/32 = 12 →
    H.Forced t (read 1364 (shared t.2.1.val 312 4) 0)

variable {z : State}
  (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val = 1 → Corr.Receipt H t)
  (ht : t.1.val = 1) (warp : t.2.2.val/32 = 12)
  (zero : Handle H t.2.1.val)

include F D ht warp zero

theorem exact_idle (stop : c.tickets c.batch ≤ t.2.1.val)
    (P : Combine.Path H t (resting c p t) z 201) : W15.Exact P := by
  refine W15.complete F P ht trivial (idle_plan F D ht (zero _ ht rfl warp)) ?_
  rw [warp]
  intro u hu ux uw
  obtain ⟨s,run⟩ := H.issued.1 u
  exact ⟨_,_,s,_,List.prefix_refl _,trivial,idle_plan F D hu (zero _ hu ux uw),
    segment (issued_idle H hu uw (by rw [ux]; exact stop)) run⟩

include G R

theorem exact_live (hb : b < c.batch) (lo : c.tickets b ≤ t.2.1.val)
    (hi : t.2.1.val < c.tickets (b+1)) (P : Combine.Path H t (working c p f t b) z
      (108+259*iterations c t.2.1.val b+455)) : W15.Exact P := by
  refine W15.complete F P ht received (live_plan F D G R ht (zero _ ht rfl warp) hb hi) ?_
  rw [warp]
  intro u hu ux uw
  obtain ⟨s,run⟩ := H.issued.1 u
  have lo' : c.tickets b ≤ u.2.1.val := by rw [ux]; exact lo
  have hi' : u.2.1.val < c.tickets (b+1) := by rw [ux]; exact hi
  rw [← ux]
  exact ⟨_,_,s,_,List.prefix_refl _,received,live_plan F D G R hu (zero _ hu ux uw) hb hi',
    segment (issued_live H hu uw hb lo' hi') run⟩

theorem visible :
    ∃ xs z n, ∃ P : Combine.Path H t xs z n, W15.Exact P ∧
      ((c.tickets c.batch ≤ t.2.1.val ∧ xs = resting c p t) ∨
        ∃ b, b < c.batch ∧ c.tickets b ≤ t.2.1.val ∧ t.2.1.val < c.tickets (b+1) ∧
          xs = working c p f t b) := by
  obtain ⟨z,h⟩ := path H ht warp
  rcases h with ⟨idle,⟨P⟩⟩ | ⟨b,⟨hb,lo,hi,⟨P⟩⟩,_⟩
  · exact ⟨_,_,_,P,exact_idle F D ht warp zero idle P,.inl ⟨idle,rfl⟩⟩
  exact ⟨_,_,_,P,exact_live F D G R ht warp zero hb lo hi P,.inr ⟨_,hb,lo,hi,rfl⟩⟩

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.visible
