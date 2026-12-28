import Kernels.FA4SplitContext.MatrixFollowOffer

/-! # Reach an issued offer from the end of the common startup -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {s z : State} {r : Record}
  {i j k m n q pc : Nat} {o : Offer} {ins : Offers}

namespace Follow

theorem small (H : History c S p f a) (ht : t.1.val = 1)
    (b : body s.pc) (step : Next (S.prog.env t) s r z)
    {v : State} (run : Issues (S.prog.env t) z ((H.runs t).drop (i+1)) v)
    (more : i+1 < (H.runs t).length) : z.pc < 5309 := by
  rw [List.drop_eq_getElem_cons more] at run
  obtain ⟨_,h,_⟩ := run
  exact Gate.limit (inside H ht step b) H ht h

private theorem locate (C : Follow H) (ht : t.1.val = 1)
    (hr : (H.runs t)[i]? = some r) {s z : State} {j : Nat}
    (run : Issues (S.prog.env t) s ((H.runs t).drop j) z)
    (p : C.P t s) (b : body s.pc) (le : j ≤ i) :
    ∃ a d, C.P t a ∧ body a.pc ∧ Next (S.prog.env t) a r d ∧
      Issues (S.prog.env t) a ((H.runs t).drop i) z := by
  have len := (List.getElem?_eq_some_iff.mp hr).1
  have within := le.trans_lt len
  have copy := run
  rw [List.drop_eq_getElem_cons within] at run
  obtain ⟨u,next,rest⟩ := run
  rcases le.eq_or_lt with rfl|lt
  · cases Option.some.inj ((List.getElem?_eq_getElem within).symm.trans hr)
    exact ⟨_,_,p,b,next,copy⟩
  have top := small H ht b next rest (Nat.lt_of_le_of_lt lt len)
  exact locate C ht hr rest (C.step p ht b next top) (inside H ht next b) lt
termination_by i-j

theorem anchor (C : Follow H) (F : Frame H) (all : ∀ t, H.Present t)
    (ht : t.1.val = 1)
    (mark : ownAt H.runs t i k q = some (.meet ((S.prog.env t).meet full m) o ins))
    (hr : (H.runs t)[i]? = some r) (use : ¬Seed.Quiet r)
    (hot : running o.site) (early : ¬stop (lineAt o.site)) :
    ∃ s z, C.P t s ∧ body s.pc ∧ C.active s ∧ s.pc = o.site ∧ s.meets = m ∧
      Issues (S.prog.env t) s ((H.runs t).drop i) z := by
  obtain ⟨_,ev⟩ := all t mark
  obtain ⟨v,z,state,le,run⟩ := Seed.boot F ht ev (by
    intro r' hr'
    cases Option.some.inj (hr.symm.trans hr')
    exact use)
  obtain ⟨s,d,p,b,next,tail⟩ := locate C ht hr run (C.seed ht state.pc state.kn)
    (by rw [state.pc]; rfl) le
  have meet : Warp.MeetR r ((S.prog.env t).meet full m) o ins :=
    ⟨k,q,by rw [ownAt,hr] at mark; exact mark⟩
  have eq := (issued H ht next meet).1
  refine ⟨s,z,p,b,C.start p ht b next meet ?_ ?_,eq,numbered next meet,tail⟩
  · rwa [eq]
  rwa [eq]

end Follow
end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Follow.anchor
