import Kernels.FA4SplitContext.CopyProgressCut

/-! # Following the lane missing from a loader election terminates
A blocked peer has already posted at its own meeting. A missing peer
can thus be waiting only at a test or at a strictly earlier meeting. -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Progress
open Front Flow Prepare Exec
open Dispatch (Location)
open Corr.Fix (Block)
open Matrix.Progress (Pending)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {σ : Stall c S p f a} {t v : S.Thread} {B : Block c} {R : Runner σ.H B t}
  {j i k m n d l : Nat} {pc : Nat} {odd : Bool} {fp : List Location}

theorem InWarp.pulses (h : InWarp R v) :
    ∀ y ∈ (active c p f v B.b).drop (startup c f v (v.2.2.val/32)).length,
      Soft.Pulse (S.prog.env v) y := by
  intro y hy
  obtain ⟨_,get⟩ := List.mem_iff_getElem?.mp hy
  rw [List.getElem?_drop] at get
  exact (h.step (Nat.le_add_right _ _) get).pulse

private theorem earlier (rnd : σ.Round 1) (h : InWarp R v) (u : S.Thread)
    (hu : InWarp R u) (pend : Pending σ v (active c p f v B.b) j)
    (absent : ¬W15.Joined σ.H u (meetings ((active c p f v B.b).take j)))
    (bound : meetings ((active c p f v B.b).take j) < meetings (active c p f v B.b)) :
    ∃ k, Pending σ u (active c p f u B.b) k ∧
      meetings ((active c p f u B.b).take k) ≤ meetings ((active c p f v B.b).take j) := by
  have T := team R rnd
  have start := T.start (fun _ lane => lane.on_start)
  have lo := Soft.meetings_mono (active c p f v B.b) pend.1
  rw [←start.aligned hu h (hu.cta.trans h.cta.symm) (hu.warp.trans h.warp.symm)] at lo
  rcases T.lanes hu with ⟨_,pre⟩|⟨k,wait⟩
  · apply False.elim
    apply absent
    apply pre.joined hu.pulses σ.clean (start.bound hu) lo
    have tot (s) (hs : InWarp R s) :
        meetings (active c p f s B.b)=total c t.2.1.val B.b := by
      have := hs.script.total
      rwa [Nat.zero_add,hs.cta] at this
    rw [List.take_length,tot u hu,←tot v h]
    exact bound
  refine ⟨k,wait,?_⟩
  by_contra! lt
  exact absent (wait.2.1.joined hu.pulses σ.clean wait.1 lo lt)

theorem descend (rnd : σ.Round 1) (h : InWarp R v)
    (pending : Pending σ v (active c p f v B.b) j) :
    ∃ m ≤ meetings ((active c p f v B.b).take j), Paused σ R m := by
  generalize eq : meetings ((active c p f v B.b).take j)=n
  induction n using Nat.strong_induction_on generalizing v j with
  | ind n ih =>
    rcases local_or_test rnd h pending with done|⟨posted,⟨u,hu,hx,hw,miss⟩,bound⟩
    · exact ⟨_,eq.le,done⟩
    have lane : InWarp R u := ⟨hu,hx.trans h.cta,hw.trans h.warp⟩
    obtain ⟨k,wait,le⟩ := earlier rnd h u lane pending miss bound
    rcases local_or_test rnd lane wait with done|⟨joined,_⟩
    · exact ⟨_,le.trans eq.le,done⟩
    have lt := lt_of_le_of_ne le (by intro same;rw [same] at joined;exact miss joined)
    obtain ⟨d,hd,stuck⟩ := ih _ (lt.trans_eq eq) lane wait rfl
    exact ⟨_,hd.trans (le.trans eq.le),stuck⟩

end Lachesis.FA4SplitContext.Tile.Loader.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Progress.descend
