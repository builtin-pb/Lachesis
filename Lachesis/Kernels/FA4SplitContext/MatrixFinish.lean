import Kernels.FA4SplitContext.MatrixFinishNeed

/-! # A stalled warp 12 must be waiting on a parity source or a consumer

First fill the rendezvous through the final named barrier.  The
arrival of all consumers lets the warp reach its very last rendezvous,
the free.  The proof does not require the same leader on all calls. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {H : History c S p f a} {σ : Stall c S p f a} {b : σ.E}
  {r : Record} {pc i j k l m n u x : Nat} {o : Access Location Empty .thread}
  {xs : List (Entry Location)} {y : Entry Location}


namespace Finish

def Cohort (σ : Stall c S p f a) (x n : Nat) :=
  ∀ t : S.Thread, t.1.val=1 → t.2.1.val=x → t.2.2.val/32=12 →
    (σ.Finished t ∧ Ahead σ.H t n ∧ Retired σ.H t) ∨ Peer σ.H t n ∨ Closing σ.H t n

theorem settled (family : Family σ.H x n) (rnd : σ.Round 1)
    (initial : (Gate.phases σ.H).Filled x 0)
    (clear : ∀ t : S.Thread, t.1.val=1 → t.2.1.val=x → t.2.2.val/32=12 →
      ∀ xs, Route σ.H t xs n → ¬Parity σ t xs) : Cohort σ x n := by
  intro u hu hx hw
  obtain ⟨xs,route⟩ := family u hu hx hw
  rcases rnd.peers u hu with fin|⟨b,wait⟩
  · exact .inl ⟨fin,passed hu route fin⟩
  rcases halt rnd hu hw (hx.symm ▸ initial) route wait with peer|slow|late
  · exact .inr (.inl peer)
  · exact .inr (.inr slow)
  exact (clear u hu hx hw xs route late).elim

theorem Cohort.through (A : Cohort σ x n)
    (phase : (Gate.phases σ.H).Filled x 1 ∨ k≤n-1) (high : k≤n)
    (ht : t.1.val=1) (hx : t.2.1.val=x) (hw : t.2.2.val/32=12) : Ahead σ.H t k := by
  intro m lo hi
  induction m using Nat.strong_induction_on generalizing t with
  | ind m ih =>
    rcases A t ht hx hw with ⟨_,ahead,_⟩|⟨j,low,_,ahead,⟨v,hv,vx,vw,miss⟩,_⟩|⟨ahead,_,gap⟩
    · exact ahead m lo (hi.trans_le high)
    · rcases lt_or_ge j m with early|later
      · exact (miss (ih j early hv (vx.trans hx) (vw.trans hw) low (early.trans hi))).elim
      exact ahead m lo (by omega)
    rw [hx] at gap
    exact ahead m lo (hi.trans_le (phase.resolve_left gap))

theorem Cohort.arr (A : Cohort σ x n)
    (ht : t.1.val=1) (hx : t.2.1.val=x) (hw : t.2.2.val/32=12) : Retired σ.H t := by
  rcases A t ht hx hw with ⟨_,_,ret⟩|⟨j,lo,_,_,⟨v,hv,vx,vw,miss⟩,ret⟩|⟨_,ret,_⟩
  · exact ret
  · apply ret
    by_contra! lt
    exact miss (A.through (k:=n-1) (.inr le_rfl) (Nat.sub_le _ _) hv (vx.trans hx)
      (vw.trans hw) j lo (by omega))
  exact ret

theorem Cohort.finished (A : Cohort σ x n) (done : (Gate.phases σ.H).Filled x 1)
    (ht : t.1.val=1) (hx : t.2.1.val=x) (hw : t.2.2.val/32=12) : σ.Finished t := by
  rcases A t ht hx hw with ⟨fin,_⟩|⟨j,lo,hi,_,⟨v,hv,vx,vw,miss⟩,_⟩|⟨_,_,gap⟩
  · exact fin
  · exact (miss (A.through (.inl done) le_rfl hv (vx.trans hx) (vw.trans hw) j lo hi)).elim
  rw [hx] at gap
  exact (gap done).elim

end Finish
end Lachesis.FA4SplitContext.Tile.Matrix
