import Kernels.DeepSeekRouter.Cluster.Discard

/-! # Frame for the padding loops -/

namespace Lachesis.Router.Cluster.Segment
open Front Flow

variable {e : Env Reg Location} {good : Record → Prop} {T : Track e good}
    {i j pc m c limit : Nat} {b r : Regs} {rs : Events}

theorem frame (p : Segment T i j pc m c r rs) (d : Regs) (n : Nat)
    (low : Below limit b) (high : Above limit (r.take n) = true)
    (tail : r.drop n = b) (known : Keeps r d) :
    Segment T i j pc m c (d ++ b) rs := by
  refine ⟨⟨p.path,p.here.pc,p.here.mt,?_,trivial⟩,p.phase⟩
  intro a y ha
  apply p.here.kn
  rw [List.lookup_append,Option.or_eq_some_iff] at ha
  rcases ha with h | ⟨_,h⟩
  · exact known.lookup h
  have mem : (a,y) ∈ b := by
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp h
    rw [eq]; simp
  exact lookup_below (low _ mem) high (by rw [tail]; exact h)

end Lachesis.Router.Cluster.Segment
