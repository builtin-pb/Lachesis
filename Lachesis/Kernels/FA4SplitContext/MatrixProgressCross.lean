import Kernels.FA4SplitContext.MatrixProgress

/-! # Only peers are needed through a stretch of local actions

A peer with no arrival at the current ordinal must have stopped at
a strictly earlier ordinal.  The start and end ranks of the stretch
agree across the warp, even when lane-local command counts differ. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Soft (Pulse Prefix Missing)
open Soft.Link (Lane)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {σ : Stall c S p f a} {t u : S.Thread}
  {xs : List (Entry Location)} {xs' : S.Thread → List (Entry Location)} {group : S.Thread → Prop}
  {i j k m n x d : Nat} {lo hi : S.Thread → Nat} {y : Entry Location}

variable {ys : S.Thread → List (Entry Location)}

theorem tally (R : Reached σ group xs' lo) (ht : group t)
    (sp : ys t <+: (xs' t).drop (lo t))
    (len : hi t=lo t+(ys t).length) :
    hi t ≤ (xs' t).length ∧ meetings ((xs' t).take (hi t)) =
      meetings ((xs' t).take (lo t)) + meetings (ys t) := by
  have ok := R.bound ht
  have le := sp.length_le
  rw [List.length_drop] at le
  refine ⟨by omega,?_⟩
  obtain ⟨tail,eq⟩ := sp
  rw [len,List.take_add,←eq,List.take_left,W15.meetings_append]

theorem through (pre : Prefix σ.H t xs j)
    (small : ∀ ⦃i y⦄, k≤ i → i< j → xs[i]?=some y → Pulse (S.prog.env t) y)
    (prior : k≤ j) (low : meetings (xs.take k)≤ m)
    (lt : m < meetings (xs.take j)) : W15.Joined σ.H t m := by
  rw [← Nat.add_sub_of_le prior,List.take_add,W15.meetings_append] at lt
  have diff : m - meetings (xs.take k) < meetings ((xs.drop k).take (j-k)) := by omega
  obtain ⟨d,x,hx,eq,one⟩ := W15.ordinal (fun x h => by
    obtain ⟨q,get⟩ := List.mem_iff_getElem?.mp h
    have bound : q< j-k := (List.getElem?_eq_some_iff.mp get).1.trans_le (by simp)
    rw [List.getElem?_take_of_lt bound,List.getElem?_drop] at get
    exact (small (Nat.le_add_right _ _) (by omega) get).unit) diff
  have bound : d < j-k := (List.getElem?_eq_some_iff.mp hx).1.trans_le (by simp)
  rw [List.getElem?_take_of_lt bound,List.getElem?_drop] at hx
  rw [List.take_take,Nat.min_eq_left bound.le] at eq
  obtain ⟨_,_,_,_,_,_,_,shape,_,vis⟩ := pre.entry (by omega) hx
  rw [List.take_add,W15.meetings_append,eq,Nat.add_sub_of_le low] at shape
  exact (small (Nat.le_add_right _ _) (by omega) hx).joined σ.clean shape one vis

theorem Reached.cross (R : Reached σ group xs' lo) (T : Team σ group xs')
    (upper : ∀ ⦃t⦄, group t → hi t ≤ (xs' t).length)
    (common : ∀ ⦃t u : S.Thread⦄, group t → group u → t.2.1.val=u.2.1.val →
      t.2.2.val/32=u.2.2.val/32 →
      meetings ((xs' t).take (hi t)) = meetings ((xs' u).take (hi u)))
    (small : ∀ ⦃t j y⦄, group t → lo t≤ j → j< hi t → (xs' t)[j]?=some y → Pulse (S.prog.env t) y)
    (only : ∀ ⦃t j⦄, group t → lo t≤ j → j< hi t → Pending σ t (xs' t) j →
      W15.Joined σ.H t (meetings ((xs' t).take j)) ∧
        Missing σ.H t (meetings ((xs' t).take j)) ∧
        meetings ((xs' t).take j)< meetings ((xs' t).take (hi t))) :
    Reached σ group xs' hi := by
  refine ⟨upper,common,?_⟩
  intro t j ht stop
  by_contra! early
  generalize eq : meetings ((xs' t).take j)=m
  induction m using Nat.strong_induction_on generalizing t j with
  | ind m ih =>
    have start := R.runs ht stop
    obtain ⟨posted,⟨v,hv,vx,vw,missing⟩,bound⟩ := only ht start early stop
    have lane := T.warp ht hv vx vw
    have low := Soft.meetings_mono (xs' t) start
    rw [← R.aligned lane ht vx vw] at low
    rw [← common lane ht vx vw] at bound
    have prior (k) (pre : Prefix σ.H v (xs' v) k) (le : lo v ≤ k) :
        meetings ((xs' v).take (min k (hi v))) ≤ meetings ((xs' t).take j) := by
      by_contra! lt
      rcases le_total k (hi v) with short|long
      · rw [Nat.min_eq_left short] at lt
        exact missing (through pre (fun _ _ a b => small lane a (b.trans_le short)) le low lt)
      rw [Nat.min_eq_right long] at lt
      obtain ⟨_,_,P,i,till,vis⟩ := pre
      have upto : Prefix σ.H v (xs' v) (hi v) :=
        ⟨_,_,P,i,⟨long.trans till.1,fun q h => till.2 q (h.trans_le long)⟩,vis⟩
      exact missing (through upto (fun _ _ => small lane) (by
        by_contra! back
        exact lt.not_ge (le_trans (Soft.meetings_mono (xs' v) back.le) low)) low lt)
    rcases T.lanes lane with ⟨_,fin⟩|⟨k,held⟩
    · have le := prior _ fin (R.bound lane)
      rw [Nat.min_eq_right (upper lane)] at le
      exact bound.not_ge le
    have front := R.runs lane held
    have le := prior _ held.2.1 front
    have earlier : k< hi v := by
      by_contra! no
      rw [Nat.min_eq_right no] at le
      exact bound.not_ge le
    rw [Nat.min_eq_left earlier.le] at le
    have lt := lt_of_le_of_ne le (by intro he; exact missing (he ▸ (only lane front earlier held).1))
    exact ih _ (lt.trans_eq eq) lane held earlier rfl

end Lachesis.FA4SplitContext.Tile.Matrix.Progress
