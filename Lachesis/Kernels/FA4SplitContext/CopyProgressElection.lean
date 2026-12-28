import Kernels.FA4SplitContext.CopyProgressSites
import Kernels.FA4SplitContext.CopyProgressWalk

/-! # Election numbers in the actual loader script -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Progress
open Front Flow Prepare
open Dispatch (Location)
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c}
  {u j d k m : Nat}

variable (R : Runner H B t)
include R

theorem site (rank : Rank (Runner.body c p f t B) j m) :
    Rank (active c p f t B.b) (Runner.base c p f t B.b+j) (base B+m) := by
  let back := finish c (S.prog.env t) (S.prog.env t).lane t.2.1.val
    (2+2*(Partial.high c B.b B.s-1-Partial.low c B.b B.s))
  have parts : active c p f t B.b = front c p f t B.b ++ (Runner.body c p f t B ++ back) := by
    have ticket := H.contract.decode_owner B.hb B.hm B.hh B.hs
    dsimp only at ticket
    rw [R.owner] at ticket
    obtain ⟨_,_,pair,head,split⟩ := ticket
    rw [show 256*B.m/256=B.m by omega] at pair
    have win := R.lane.editor
    simp only [active,pair,head,split,loadTile,win.2.2.1,win.2.2.2,segment,
      front,back,Runner.body,List.append_assoc,List.cons_append,List.nil_append]
    rfl
  rw [parts]
  exact rank.append.add (front_length R)
    (front_rank R.lane.frame R.lane.inputs R.lane.editor.1 B.hb)

theorem payment_rank (hk : k<2*Soft.size B) (hd : d≤Index.parts k) :
    Rank (active c p f t B.b) (Runner.base c p f t B.b+Runner.payAt k d)
      (base B+(turn k+(d+1))) := by
  apply site R
  obtain ⟨j,rfl|rfl⟩ : ∃ j, k=2*j ∨ k=2*j+1 := ⟨k/2,by omega⟩
  · rw [Runner.payAt,Index.even]
    exact k_rank R.ordinary (Runner.rounds (by omega)) (by unfold Index.parts at hd;split at hd <;> omega)
  rw [Runner.payAt,Index.odd]
  exact v_rank R.ordinary (Runner.rounds (by omega))
    (by unfold Index.parts at hd;split at hd <;> omega)

theorem query_rank (hu : u<2) (hd : d≤3) :
    Rank (active c p f t B.b) (Runner.base c p f t B.b+(Index.query u+(3+2*d)))
      (base B+(ask u+(d+1))) :=
  site R (q_rank hu hd)

end Lachesis.FA4SplitContext.Tile.Loader.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Progress.payment_rank
