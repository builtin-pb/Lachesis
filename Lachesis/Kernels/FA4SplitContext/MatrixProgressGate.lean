import Kernels.FA4SplitContext.MatrixProgressSlots
import Kernels.FA4SplitContext.SoftDeadline
import Kernels.FA4SplitContext.SoftFeedReady
import Kernels.FA4SplitContext.MatrixReserveJoin

/-! # The partner warp and the 32 correction lanes fill one phase -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Soft (Pulse Prefix Missing)
open Soft.Link (Lane)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {σ : Stall c S p f a} {t u : S.Thread}
  {xs : List (Entry Location)} {xs' : S.Thread → List (Entry Location)} {group : S.Thread → Prop}
  {i j k m n x d : Nat} {lo hi : S.Thread → Nat} {y : Entry Location}
open Corr.Fix (Block turns)
open Soft.Link
variable {B : Block c} {h : Nat}

def Sent (H : History c S p f a) (x h j : Nat) :=
  ∀ (g : Fin 4) (d : Nat), d<32 → ∃ e, arrives H x h g j d e

theorem fill (H : History c S p f a) (ht : t.1.val=1)
    (left : Sent H t.2.1.val h j)
    (right : ∀ ⦃v⦄, Lane t.2.1.val 2 v → Arrival H v j h) (g : Fin 4) :
    (plan H t.2.1.val h).Filled (some g) j := by
  intro l bound
  change l<64 at bound
  rcases lt_or_ge l 32 with lo|hi
  · exact left g l lo
  obtain ⟨v,hv,hx,tid⟩ := W15.at_lane H ht (l:=256+32*g.val+(l-32)) (by omega)
  have hw : v.2.2.val/128=2 := by omega
  obtain ⟨e,seen⟩ := right (v:=v) ⟨hv,hx,hw⟩
  have eq : sub v=g := by apply Fin.ext; unfold sub;simp only;omega
  have pos : seat v=l := by rw [seat,if_pos hw];omega
  rw [eq,pos,hx] at seen
  exact ⟨e,seen⟩

theorem gate (C : Soft.Certified σ.H) (K : Corr.Fix.Certified σ.H) (ht : t.1.val=1)
    (T : Team σ (Lane t.2.1.val 2) (B.itinerary σ.H))
    (hj : j< turns c B.b B.s+2) (hu : h<2) (sent : Sent σ.H t.2.1.val h j)
    (R : Reached σ (Lane t.2.1.val 2) (B.itinerary σ.H)
      (fun v => B.slotAt σ.H v j h)) :
    Reached σ (Lane t.2.1.val 2) (B.itinerary σ.H) (fun v => B.slotAt σ.H v j h+1) := by
  refine R.bar T (pc:=B.namedPC j h) (n:=64) (id:=fun v => Corr.Fix.slot v.2.2.val h)
    (post:=fun v => Arrival σ.H v j h)
    (full_:=∀ g, (plan σ.H t.2.1.val h).Filled (some g) j)
    (fun v _ => B.slot_get σ.H v hj hu) ?_ ?_ (fill σ.H ht sent)
  · intro v k lane lt pre
    exact arrival lane.launch lane.group hj hu pre lt
  intro v lane pend
  obtain ⟨met,missing|⟨arr,absent⟩⟩ := gap C K T.rnd lane.launch lane.group hj hu pend
  · exact ⟨met,.inl missing⟩
  rw [lane.cta] at absent
  exact ⟨met,.inr ⟨arr,fun full => absent (full _)⟩⟩

end Lachesis.FA4SplitContext.Tile.Matrix.Progress
