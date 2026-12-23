import Proofs.Snapshot.Shared.Project.Simple
import Proofs.Snapshot.Shared.Project.Passage

/-! # Skip an entire region with no collective or blocking access -/
namespace Lachesis.Project
open Flow Front

/-- No control-flow assumptions. Both exits and waits have to be
excluded at the cursor. An exit instruction itself is nonblocking. -/
def free (a b : Nat) (code : List Flow.Line) : Bool :=
  decide (b ≤ code.length) && code.zipIdx.all fun ⟨(_,op),p⟩ =>
    if a ≤ p ∧ p < b then warpOnly op && op.mask.isNone else true

variable {Th Cta Clu : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [Inhabited Cta] [Inhabited Clu]
  {P : Prog Th Cta Clu Loc Nat} {c : Stall P} {t : Th} {i j k a b : Nat}
  {x : Trace (P.env t) (c.runs t)}

theorem Stall.Cursor.outside (p : c.Cursor t k) (actual : x.st = (c.tape t).st)
    (region : free a b (P.env t).code)
    (lo : a ≤ (x.st k).pc) (hi : (x.st k).pc < b) : False := by
  rw [actual] at lo hi
  obtain ⟨size,ok⟩ := Bool.and_eq_true_iff.mp region
  rcases p.why with wait|⟨rfl,endAt⟩
  · have row := List.getElem?_eq_getElem (c.record wait)
    have step := (c.tape t).step row
    obtain ⟨_,g,i,site,_⟩ := Warp.stepFacts step
    have check := List.all_eq_true.mp ok ((g,i),_) (List.mk_mem_zipIdx_iff_getElem?.2 site)
    simp only [lo,hi,and_self,↓reduceIte,Bool.and_eq_true,Option.isNone_iff_eq_none] at check
    cases Simple.valid site check.1 step with
    | silent h => exact h (c.blocks wait row)
    | meeting _ _ _ _ _ mask =>
      rw [check.2] at mask
      contradiction
  exact (hi.trans_le (of_decide_eq_true size)).not_ge (List.getElem?_eq_none_iff.mp endAt)

theorem Stall.Cursor.skip (p : c.Cursor t k) (actual : x.st = (c.tape t).st)
    (region : free a b (P.env t).code) (path : x.Passage i j a b) (le : i ≤ k) : j ≤ k := by
  by_contra! short
  exact p.outside actual region (path.inside le short p.bound).1 (path.inside le short p.bound).2

theorem Stall.Cursor.through (p : c.Cursor t k) (actual : x.st = (c.tape t).st)
    (region : free a (b+1) (P.env t).code) (path : x.Passage i j a b) (le : i ≤ k) : j < k := by
  rcases lt_trichotomy j k with lt|eq|gt
  · exact lt
  · subst j
    exact False.elim (p.outside actual region (by rw [path.endAt p.bound]; exact path.ordered)
      (by rw [path.endAt p.bound]; omega))
  obtain ⟨lo,hi⟩ := path.inside le gt p.bound
  exact False.elim (p.outside actual region lo (lt_trans hi (Nat.lt_succ_self b)))

end Lachesis.Project
