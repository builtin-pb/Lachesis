import Kernels.SparseAttention.CancelClock

/-! # Every preceding action has a unique record

Number the seven actions of one scheduler round from zero. A reader
other than the scheduler participates from the fifth action. -/

namespace Lachesis.SparseAttention.CLC
open Front Shield

variable {k : KLaunch} {d : KDecoded} {t u : Thread k} {H : History k d}
    {start : Thread k → Nat} {i j n p : Nat} {r : Rec}

def chair (t : Thread k) : Nat :=
  if wp t < 8 then t.2 else if wp t = 8 then 256 else
    if wp t = 9 then 257 + ln t else 266 + (t.2.val - 320)

theorem chair_bound (h : Reader t) : chair t < 330 := by
  unfold chair
  unfold Reader wp ln at *
  split_ifs <;> omega

theorem chair_unique (ht : Reader t) (hu : Reader u) (hc : t.1 = u.1)
    (hs : chair t = chair u) : t = u := by
  have hv : wp t = 8 → wp u = 8 → ln t = ln u := by
    intro hw hx
    have he : elected t := by
      rcases ht with h | h | h | h <;> first | exact h.2 | omega
    have he' : elected u := by
      rcases hu with h | h | h | h <;> first | exact h.2 | omega
    unfold elected at he he'
    rw [hc,hw] at he
    rw [hx] at he'
    exact he.symm.trans he'
  apply Prod.ext hc
  apply Fin.ext
  unfold chair at hs
  unfold Reader wp ln at *
  split_ifs at hs <;> omega

inductive Mark (t : Thread k) (n : Nat) : Nat → Rec → Prop
  | ready {u v} (hw : t.2.val = 296) : Mark t n 0 (waitRec t.1 229632 n u v)
  | fence (hw : t.2.val = 296) : Mark t n 1 fenceRec
  | ask {raw u} (hw : t.2.val = 296) : Mark t n 2 (askRec t.1 raw u)
  | pledge {v} (hw : t.2.val = 296) : Mark t n 3 (arriveRec t.1 229624 16 v)
  | wait {u v} (ht : Reader t) : Mark t n 4 (waitRec t.1 229624 (n+1) u v)
  | told {v} (ht : Reader t) : Mark t n 5 (toldRec t.1 v)
  | note {v} (ht : Reader t) : Mark t n 6 (arriveRec t.1 229632 0 v)

namespace Clock
variable {C : Clock H start}

structure Hit (C : Clock H start) (t : Thread k) (i n p : Nat) : Prop extends C.Site t i where
  low : 7*n ≤ C.now t i
  high : C.now t i ≤ 7*n+p
  last : p ≠ 4 → C.now t i = 7*n+p
  next : C.now t (i+1) = 7*n+p+1
  rec_ : ∃ r, (H.runs t)[i]? = some r ∧ Mark t n p r

theorem Hit.unique (hi : C.Hit t i n p) (hj : C.Hit t j n p) : i = j := by
  have no {i j} (hi : C.Hit t i n p) (hj : C.Hit t j n p) : ¬i < j := by
    intro lt
    have h := hj.toSite.mono (i := j) (j := i+1) (by have := hi.le; omega) lt
    rw [hi.next] at h
    exact Nat.not_succ_le_self _ (h.trans hj.high)
  exact le_antisymm (not_lt.mp (no hj hi)) (not_lt.mp (no hi hj))

private theorem classify {x y z w : Nat} (h : Letter t x y r z w) :
    (Clear r ∧ r.NoCancel ∧ 7*x+y = 7*z+w) ∨
    ∃ p, p < 7 ∧ Mark t x p r ∧ 7*x+y ≤ 7*x+p ∧ (p ≠ 4 → 7*x+y = 7*x+p) ∧
      7*z+w = 7*x+p+1 ∧ (t.2.val = 296 → 7*x+y = 7*x+p) := by
  cases h with
  | other hc hn => exact .inl ⟨hc,hn,rfl⟩
  | ready hw => exact .inr ⟨0,by decide,.ready hw,le_rfl,fun _ => rfl,rfl,fun _ => rfl⟩
  | fence hw => exact .inr ⟨1,by decide,.fence hw,le_rfl,fun _ => rfl,rfl,fun _ => rfl⟩
  | ask hw => exact .inr ⟨2,by decide,.ask hw,le_rfl,fun _ => rfl,rfl,fun _ => rfl⟩
  | pledge hw => exact .inr ⟨3,by decide,.pledge hw,le_rfl,fun _ => rfl,rfl,fun _ => rfl⟩
  | wait ht hp =>
    exact .inr ⟨4,by decide,.wait ht,by split_ifs at hp <;> omega,fun h => (h rfl).elim,
      rfl,fun hw => by rw [hp,ite_eq_left hw]⟩
  | told ht => exact .inr ⟨5,by decide,.told ht,le_rfl,fun _ => rfl,rfl,fun _ => rfl⟩
  | note ht => exact .inr ⟨6,by decide,.note ht,le_rfl,fun _ => rfl,by omega,fun _ => rfl⟩

theorem Site.classified (h : C.Site t i) (hr : (H.runs t)[i]? = some r) :
    (Clear r ∧ r.NoCancel ∧ C.now t i = C.now t (i+1)) ∨
    ∃ n p, p < 7 ∧ C.Hit t i n p ∧ Mark t n p r ∧ (t.2.val = 296 → C.now t i = 7*n+p) := by
  rcases classify (h.step hr) with ho|⟨p,hp,hm,hh,hl,hn,hs⟩
  · exact .inl ho
  exact .inr ⟨_,p,hp,⟨h,Nat.le_add_right ..,hh,hl,hn,_,hr,hm⟩,hm,hs⟩

theorem Site.previous (h : C.Site t i) (hp : p < 7) (hw : 4 ≤ p ∨ t.2.val = 296)
    (lt : 7*n+p < C.now t i) : ∃ j, j < i ∧ C.Hit t j n p := by
  obtain ⟨j,hj,hs,hu,hv⟩ := h.cross _ lt
  obtain ⟨r,hr⟩ := hs.rec_
  rcases hs.classified hr with ⟨_,_,he⟩|⟨m,q,hq,hj',_,he⟩
  · omega
  have := hj'.next
  have := hj'.low
  have := hj'.last
  obtain ⟨rfl,rfl⟩ : m = n ∧ q = p := by omega
  exact ⟨j,hj,hj'⟩

end Clock
end Lachesis.SparseAttention.CLC
