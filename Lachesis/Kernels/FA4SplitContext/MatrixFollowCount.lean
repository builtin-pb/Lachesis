import Kernels.FA4SplitContext.MatrixFollowReach

/-! # The first wait is determined by its meeting number and site

An earlier wait would itself contribute a meeting. Hence the prefix
can be followed as long as it contains no earlier wait, or when its
last meeting number equals the predicted number of the first wait. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {s z : State} {r : Record}
  {i j k m n q pc : Nat} {o : Offer} {ins : Offers}

namespace Follow

private theorem intervening (H : History c S p f a) (ht : t.1.val = 1)
    (step : Next (S.prog.env t) s r z) (hr : (H.runs t)[i]? = some r)
    (atWait : stop (lineAt s.pc)) (lt : i < j)
    (last : ownAt H.runs t j k q = some (.meet ((S.prog.env t).meet full n) o ins)) :
    End H t i ∧ s.meets < n := by
  have done := (leave ht step hr atWait).1
  have first : ∃ m x ys, ownAt H.runs t i 0 0 = some (.meet ((S.prog.env t).meet full m) x ys) := by
    rcases done with ⟨a,u,_,yes|no⟩
    · exact ⟨a.meets,⟨a.pc,0⟩,u.ins,by rw [ownAt,yes]; rfl⟩
    exact ⟨a.meets,⟨a.pc,0⟩,u.ins,by rw [ownAt,no]; rfl⟩
  obtain ⟨m,x,ys,raw⟩ := first
  have before := Combine.ordered H raw last lt
  rw [ownAt,hr] at raw
  have eq := numbered step (o:=x) (ins:=ys) (m:=m) ⟨0,0,raw⟩
  exact ⟨done,by rw [eq]; exact before⟩

theorem onward (C : Follow H) (ht : t.1.val = 1)
    (last : ownAt H.runs t j k q = some (.meet ((S.prog.env t).meet full n) o ins))
    {s z : State} {i : Nat}
    (run : Issues (S.prog.env t) s ((H.runs t).drop i) z)
    (p : C.P t s) (b : body s.pc) (active : C.active s) (le : i ≤ j)
    (guard : ∀ d, i ≤ d → d < j → End H t d → n = s.meets + C.remaining s.pc) :
    (n = s.meets + C.remaining s.pc ↔ stop (lineAt o.site)) ∧
      (stop (lineAt o.site) → o.site = C.ending s.pc) := by
  obtain ⟨r,hr,raw⟩ := Option.bind_eq_some_iff.mp last
  have len := (List.getElem?_eq_some_iff.mp hr).1
  have within := le.trans_lt len
  have at_ := List.getElem?_eq_getElem within
  rw [List.drop_eq_getElem_cons within] at run
  obtain ⟨u,next,rest⟩ := run
  rcases le.eq_or_lt with rfl|lt
  · have meet : Warp.MeetR r ((S.prog.env t).meet full n) o ins := ⟨k,q,raw⟩
    cases Option.some.inj (hr.symm.trans at_)
    have same := (issued H ht next meet).1
    have eq := numbered next meet
    rw [← same]
    by_cases done : stop (lineAt s.pc)
    · obtain ⟨zero,site⟩ := C.atEnd active done
      exact ⟨⟨fun _ => done,fun _ => by omega⟩,fun _ => site.symm⟩
    have positive := (C.walk p ht b next active done).2 _ _ _ meet
    exact ⟨⟨fun _ => by omega,fun h => (done h).elim⟩,fun h => (done h).elim⟩
  have open_ : ¬stop (lineAt s.pc) := by
    intro reached
    obtain ⟨ended,before⟩ := intervening H ht next at_ reached lt last
    have eq := guard i le_rfl lt ended
    have zero := (C.atEnd active reached).1
    omega
  have top := small H ht b next rest (Nat.lt_of_le_of_lt lt len)
  obtain ⟨on_,count,site⟩ := (C.walk p ht b next active open_).1 top
  rw [← count,← site]
  refine onward C ht last rest (C.step p ht b next top) (inside H ht next b) on_ lt ?_
  intro d ge dj hit
  rw [count]
  exact guard d (by omega) dj hit
termination_by j-i

end Follow
end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Follow.onward
