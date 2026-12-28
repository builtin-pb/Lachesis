import Kernels.FA4SplitContext.MatrixFollowCount
import Kernels.FA4SplitContext.MatrixFollowAnchor

/-! # The lane and its peer predict the same wait

The lane's first wait fixes both the number and the site. The peer
need only have reached this meeting number. It may be the very last
event in its issued prefix. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {s z : State} {r : Record}
  {i j k m n q pc : Nat} {o : Offer} {ins : Offers}

namespace Follow

private theorem populated (hr : (H.runs t)[i]? = some r) (h : Load r) : ¬End H t i := by
  obtain ⟨us,hu,_⟩ := h
  rintro ⟨s,u,_,yes|no⟩
  · cases Option.some.inj (hr.symm.trans yes)
    contradiction
  cases Option.some.inj (hr.symm.trans no)
  contradiction

theorem same (C : Follow H) (F : Frame H) (all : ∀ t, H.Present t) : SameWait H := by
  intro t u ht hu _ _ i j v w m n k l d h pc addr endPC ins ys zs qs o r
    hr load mark mate lt first line here there
  have mlt := Combine.ordered H mark here lt
  have peerlt := prior H mate there mlt
  obtain ⟨_,issuedAll⟩ := H.issued.1 t
  obtain ⟨_,_,_,next,_⟩ := Dispatch.issues_at issuedAll hr
  have meet : Warp.MeetR r ((S.prog.env t).meet full m) ⟨pc,addr⟩ ins :=
    ⟨1,0,by rw [ownAt,hr] at mark; exact mark⟩
  obtain ⟨hot,early,classed⟩ := entered H ht load next meet
  have used := noisy H ht classed hr meet
  obtain ⟨s,z,p,b,active,site,num,run⟩ := C.anchor F all ht mark hr used hot early
  have result := C.onward ht here run p b active lt.le (by
    intro q iq qj ended
    rcases iq.eq_or_lt with rfl|iq
    · exact (populated hr load ended).elim
    exact (first q iq qj ended).elim)
  have done : stop (lineAt endPC) := by rw [line]; rfl
  have count := result.1.mpr done
  have endSite := result.2 done
  rw [num,site] at count
  rw [site] at endSite
  obtain ⟨r',hr',raw⟩ := Option.bind_eq_some_iff.mp mate
  have met : Warp.MeetR r' ((S.prog.env u).meet full m) ⟨pc,addr⟩ ys := ⟨k,l,raw⟩
  obtain ⟨a,z',pa,ba,on_,site',num',run'⟩ :=
    C.anchor F all hu mate hr' (noisy H hu classed hr' met) hot early
  have eq : n = a.meets + C.remaining a.pc := by rw [num',site']; exact count
  have prediction := C.onward hu there run' pa ba on_ peerlt.le (fun _ _ _ _ => eq)
  have actual := prediction.2 (prediction.1.mp eq)
  rw [site'] at actual
  exact actual.trans endSite.symm

end Follow
end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Follow.same
