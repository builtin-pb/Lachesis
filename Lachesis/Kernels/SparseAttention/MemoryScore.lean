import Kernels.SparseAttention.MemoryAccum

/-! # The score accumulator and the two score loads -/

namespace Lachesis.SparseAttention.Memory
open Front Progress

inductive ScoreCell {k : KLaunch} {d : KDecoded} (H : History k d) (c h z : Nat) :
    H.E → Nat → Prop
  | step {e t i w p I j a x b} (hw : Issuer t) (hj : j < tiles k w) (hi : a < 18)
      (role : D (a != 0) x b)
      (use : Use H c h z e t i w p I (scorePos (I+j) a) (.mma 400 (64,128) true) x b) :
      ScoreCell H c h z e (2*(19*(I+j)+a)+b.toNat)
  | fetch {e t i w p I j v} (hw : wp t < 4) (hj : j < tiles k w)
      (use : Use H c h z e t i w p I (block (229576+8*((I+j)%3)) ((I+j)/3+1) v)
        .tcLd (some .tmem) false) : ScoreCell H c h z e (38*(I+j)+36)

namespace ScoreCell

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c h z m n : Nat} {e f : H.E}

theorem here (x : ScoreCell H c h z e m) : Here H c h z e := by
  cases x with | step _ _ _ _ a | fetch _ _ a => exact a.toHere

theorem cover (clock : Bank.Clock H) (box : 400 ≤ z ∧ z < 464) (site : Here H c h z e)
    (issued : H.X.issueOf e ≠ none) : ∃ m, ScoreCell H c h z e m := by
  obtain ⟨_,_,_,_,_,_,_,_,_,a⟩ := site.read issued clock
  cases a.site with
  | copy _ hi _ | query _ _ hi _ => have := Layout.q_range hi; omega
  | score hw hj hi _ role => exact ⟨_,.step hw hj hi role a⟩
  | fetch hw _ hj _ _ => exact ⟨_,.fetch hw hj a⟩
  | _ => omega

theorem alone (clock : Bank.Clock H)
    (left : ScoreCell H c h z e m) (right : ScoreCell H c h z f n)
    (eq : m=n) (wr : H.X.Writes e) : e = f := by
  cases left with
  | fetch _ _ a => cases a.body.writes.mp wr
  | @step _ _ _ _ I j i _ b hs hj hi _ a =>
    obtain rfl := a.body.writes.mp wr
    cases right with
    | fetch => simp only [Bool.toNat_true] at eq;omega
    | @step _ _ _ _ J k' i' _ b' ht hk hi' _ g =>
      obtain rfl := a.elected g hs ht
      obtain rfl : b' = true := by (cases b' <;> simp at eq ⊢);omega
      simp only [Bool.toNat_true] at eq
      obtain rfl : i = i' := by omega
      have same : I+j = J+k' := by omega
      rw [same] at a
      exact a.alone clock g wr (g.body.writes.mpr rfl)

private theorem order {i j a b : Nat} (ha : a < 18) (hb : b < 18)
    (lt : 19*i+a < 19*j+b) : scoreTime i a < scoreTime j b ∨
    ((scorePos i a).mark = (scorePos j b).mark ∧ (scorePos i a).issues < (scorePos j b).issues) := by
  by_cases eq : i = j
  · subst j
    have ab : a < b := by omega
    unfold scoreTime scorePos
    by_cases hb : b < 2
    · right; rw [ite_eq_left (by omega : a < 2),ite_eq_left hb]
      exact ⟨rfl,ab⟩
    by_cases ha : a < 2
    · left; rw [ite_eq_left ha,ite_eq_right hb];omega
    by_cases hh : (a-2)/8 = (b-2)/8
    · right
      rw [ite_eq_right ha,ite_eq_right hb,hh]
      exact ⟨rfl,show (a-2)%8 < (b-2)%8 by omega⟩
    · left
      rw [ite_eq_right ha,ite_eq_right hb];omega
  have := score_time (I := i) ha
  have := score_time (I := j) hb
  left
  unfold time at *
  omega

theorem earlier (O : Order H) (left : ScoreCell H c h z e m) (right : ScoreCell H c h z f n)
    (writes : H.X.Writes e ∨ H.X.Writes f) (lt : m < n) (ext : External H e f) :
    H.X.Cause e f := by
  cases left with
  | @step _ _ _ _ I j i _ b hs hj hi d a =>
    cases right with
    | @step _ _ _ _ J l i' _ b' ht hl hi' d' g =>
      obtain rfl := a.elected g hs ht
      refine a.accum g d d' writes ext lt ?_ ?_
      · intro low
        rcases order hi hi' low with sep|⟨same,less⟩
        · exact Stamp.before O.clock (.score hs a.visit hj hi) (.score ht g.visit hl hi')
            a.prior g.prior sep
        · exact a.toTensor.before O.clock g.toTensor same less
      · intro same
        obtain rfl : i = i' := by omega
        have tile : I+j = J+l := by omega
        rw [tile] at a
        exact a.toTensor.same O.clock g.toTensor
    | @fetch _ _ _ _ J l _ ht hl g =>
      have tile : I+j ≤ J+l := by omega
      have bound := score_time (I := I+j) hi
      have route := a.route
      rw [a.cta_eq g] at route
      refine a.toTensor.bridge O (a.cta_eq g) g.toTensor a.hit g.hit rfl
        (.score hs a.visit hj hi) (.fetch ht g.visit hl) ?_
        a.route (.scoreFull hs hj) route (.scores ht hj) ?_ ?_ ?_
      all_goals (simp only [time] at bound ⊢;omega)
  | @fetch _ _ _ _ I j _ hs hj a =>
    cases right with
    | fetch _ _ g =>
      rcases writes with wr|wr
      · cases a.body.writes.mp wr
      · cases g.body.writes.mp wr
    | @step t _ r' p' J l i _ b ht hl hi _ g =>
      have sep : I+j < J+l := by cases b <;> simp at lt <;> omega
      have bound := score_time (I := J+l) hi
      obtain ⟨r,q,L,u,v,hu,eq⟩ := g.visit.priorTile (i := J+l-1) (Nat.zero_le _) (by omega)
      rw [← a.cta_eq g] at v
      have next : L+u+1 = J+l := by omega
      have wait : Pulse t (⟨r',p',J⟩ : Job) (Progress.wait (time (J+l)+135) 229544 (L+u+1)) := by
        rw [next];exact .scoreFree ht hl
      refine Tensor.returned (st := false) O (a.cta_eq g) hs ht.1 a.toTensor g.toTensor a.hit g.hit
        (.fetch hs a.visit hj) (.score ht g.visit hl hi) (by decide)
        (on_route v) (.scored hs hu) g.route wait ?_ ?_
      all_goals (simp only [time] at bound ⊢;omega)

def ranked (O : Order H) (life : Lifetime H) (box : 400 ≤ z ∧ z < 464) :
    Mma.Ranked H.X (.cell c h z) where
  uses := ScoreCell H c h z
  present {_ _} a := ⟨a.here.mem,a.here.hit,a.here.ni⟩
  cover e mem hit ni := by
    by_cases issued : H.X.issueOf e = none
    · exact .inl (life mem hit ni issued)
    · exact .inr (cover O.clock box ⟨mem,hit,ni⟩ issued)
  alone {_ _ _} a b := alone O.clock a b rfl
  earlier {_ _ _ _} a b wr lt ext := earlier O a b wr lt ext

end ScoreCell
end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.ScoreCell.ranked
