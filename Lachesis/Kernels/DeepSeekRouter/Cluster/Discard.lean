import Kernels.DeepSeekRouter.Cluster.Rules

/-! # Reusing a block of temporary registers -/

namespace Lachesis.Router.Cluster.Segment
open Front Flow

def Above (limit : Nat) (b : Regs) := b.all (fun a => limit ≤ a.1)
def Below (limit : Nat) (b : Regs) := ∀ a ∈ b, a.1 < limit

theorem lookup_below {n limit x y : Nat} {b : Regs}
    (lo : x < limit) (hi : Above limit (b.take n) = true)
    (hv : (b.drop n).lookup x = some y) : b.lookup x = some y := by
  induction n generalizing b with
  | zero => exact hv
  | succ n ih =>
    cases b with
    | nil => exact hv
    | cons a b =>
      obtain ⟨d,v⟩ := a
      simp only [Above,List.take_succ_cons,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hi
      rw [List.lookup_cons,show (x == d) = false by simpa using (show x ≠ d by omega)]
      exact ih hi.2 hv

theorem discard {e : Env Reg Location} {good : Record → Prop} {T : Track e good}
    {i j pc m c x v limit : Nat} {b r : Regs} {rs : Events}
    (p : Segment T i j pc m c ((x,v)::r) rs) (n : Nat)
    (low : Below limit b) (high : Above limit (r.take n) = true) (tail : r.drop n = b) :
    Segment T i j pc m c ((x,v)::b) rs := by
  refine ⟨⟨p.path,p.here.pc,p.here.mt,?_,trivial⟩,p.phase⟩
  intro a y ha
  apply p.here.kn
  rw [List.lookup_cons] at ha ⊢
  split at ha
  next eq => exact ha
  next ne =>
    have mem : (a,y) ∈ b := by
      obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp ha
      rw [eq]; simp
    exact lookup_below (low _ mem) high (by rw [tail]; exact ha)

end Lachesis.Router.Cluster.Segment
