import Kernels.FA4SplitContext.SoftFeedDriver

/-! # Counting the inspected records along a matrix path

Entry lists omit silent records. Neither counter changes between the
positions selected by a path, including its last, possibly incomplete
instruction. -/

namespace Lachesis.FA4SplitContext.Soft.Feed
open Front Flow Prepare Tile Combine
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x u j i k m n l : Nat}
  {w : Port} {r : Record} {b : Entry Location} {es ys : List (Entry Location)}
  {z : State} {P : Path H t es z n} {d g h : Count}

def increment (x u : Nat) (w : Port) (d : Count) (r : Record) : Count :=
  (d.1 + if Link.mark 1 (w.fp x u) r then 1 else 0,
   d.2 + if commits (Port.score.fp x u) r then 1 else 0)

def Step (x u l : Nat) (w : Port) (d g : Count) (b : Entry Location) : Prop :=
  ∀ ⦃m r⦄, b.shape m r → Timely x u l w d r ∧ increment x u w d r = g

inductive Track (x u l : Nat) (w : Port) : Count → List (Entry Location) → Count → Prop
  | nil {d : Count} : Track x u l w d [] d
  | cons {d g h : Count} {b : Entry Location} {es : List (Entry Location)} (step : Step x u l w d g b) (later : Track x u l w g es h) :
      Track x u l w d (b::es) h

theorem Track.append (s : Track x u l w d es g) (v : Track x u l w g ys h) :
    Track x u l w d (es ++ ys) h := by
  induction s with
  | nil => exact v
  | cons step _ ih => exact .cons step (ih v)

theorem Track.point (s : Track x u l w d es g) (hb : es[j]?=some b)
    (sh : b.shape m r) (fn : Nat → Count) (start : fn 0 = d)
    (next : ∀ ⦃k⦄, k < j → ∀ ⦃y⦄, es[k]? = some y →
      ∃ m q, y.shape m q ∧ fn (k+1) = increment x u w (fn k) q) :
    Timely x u l w (fn j) r := by
  induction s generalizing j fn with
  | nil => simp at hb
  | @cons d g h y es step _ ih =>
    cases j with
    | zero =>
      cases Option.some.inj hb
      rw [start]
      exact (step sh).1
    | succ j =>
      obtain ⟨_,q,shape,eq⟩ := next (Nat.zero_lt_succ _) rfl
      rw [start,(step shape).2] at eq
      exact ih hb (fun i => fn (i+1)) eq (fun _ lt _ hx => next (Nat.succ_lt_succ lt) hx)

private theorem bump (hr : (H.runs t)[i]?=some r) :
    count H t x u w (i+1) = increment x u w (count H t x u w i) r := by
  simp [count,increment,Link.next_sequence,number,List.take_add_one,hr,List.countP_append,
    List.countP_cons]

private theorem still (le : i ≤ j)
    (empty : ∀ k, i ≤ k → k < j → ∀ r, (H.runs t)[k]? = some r → r=⟨[],[]⟩) :
    count H t x u w j = count H t x u w i := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero le]
  | succ j ih =>
    rcases le.eq_or_lt with rfl|lt
    · rfl
    refine Eq.trans ?_ (ih (by omega) (fun k hk h => empty k hk (by omega)))
    have small : j < j+1 := by omega
    cases hr : (H.runs t)[j]? with
    | none =>
      simp [count,number,Link.next_sequence,List.take_add_one,hr]
    | some r =>
      rw [bump hr,empty j (by omega) small r hr]
      rfl

theorem Track.timely (s : Track x u l w (0,0) es g)
    (pt : Point P i j) (hb : es[j]?=some b) (sh : b.shape m r) :
    Timely x u l w (count H t x u w i) r := by
  let pos := fun k => if k<j then P.along.pos k else i
  have point (k : Nat) (le : k≤j) : Point P (pos k) k := by
    rcases le.eq_or_lt with rfl|lt
    · simpa [pos] using pt
    simpa [pos,lt] using Link.prior_step pt lt
  have eq : pos j=i := by simp [pos]
  rw [← eq]
  apply s.point hb sh (fun k => count H t x u w (pos k))
  · refine Eq.trans (still (Nat.zero_le _) ?_) rfl
    intro k _ lt q hq
    have p0 := point 0 (Nat.zero_le _)
    by_contra nonempty
    obtain ⟨l,_,pk,_⟩ := at_point P (lt.le.trans p0.upper) hq nonempty
    exact Nat.not_lt_zero l ((pk.order p0).mp lt)
  intro k lt y hy
  have pk := point k lt.le
  have pk' := point (k+1) lt
  have next := (pk.order pk').mpr (Nat.lt_succ_self _)
  obtain ⟨_,q,hq,shape,_⟩ := pt.prior lt hy
  have hq' : (H.runs t)[pos k]? = some q := by simpa [pos,lt] using hq
  refine ⟨_,q,shape,Eq.trans (still next ?_) (bump hq')⟩
  intro a ge hi q hq
  by_contra nonempty
  obtain ⟨l,_,pa,_⟩ := at_point P (hi.le.trans pk'.upper) hq nonempty
  have lo := (pk.order pa).mp ge
  have high := (pa.order pk').mp hi
  omega

private theorem Track.end_count (s : Track x u l w d es g)
    (fn : Nat → Count) (start : fn 0 = d)
    (next : ∀ ⦃k y⦄, es[k]? = some y →
      ∃ m q, y.shape m q ∧ fn (k+1) = increment x u w (fn k) q) :
    fn es.length = g := by
  induction s generalizing fn with
  | nil => exact start
  | cons step _ ih =>
    obtain ⟨_,q,shape,eq⟩ := next (k:=0) rfl
    rw [start,(step shape).2] at eq
    exact ih (fun k => fn (k+1)) eq (fun k _ hx => next (k:=k+1) hx)

theorem Track.total (s : Track x u l w (0,0) es g) (A : Along 0 es (H.runs t)) :
    count H t x u w (A.pos es.length) = g := by
  apply s.end_count (fun k => count H t x u w (A.pos k))
  · refine Eq.trans (still (Nat.zero_le _) ?_) rfl
    intro k _ lt q hq
    by_contra ne
    obtain ⟨j,_,_,rfl⟩ := A.cover hq ne
    exact (Nat.not_lt_zero j) (A.strict.lt_iff_lt.mp lt)
  intro k y hy
  obtain ⟨q,hq,shape,_⟩ := A.visit hy
  refine ⟨_,q,shape,Eq.trans (still (A.strict (Nat.lt_succ_self k)) ?_) (bump hq)⟩
  intro i ge lt r hr
  by_contra ne
  obtain ⟨j,_,_,rfl⟩ := A.cover hr ne
  have less := A.strict.lt_iff_lt.mp lt
  have more := A.strict.lt_iff_lt.mp (show A.pos k < A.pos j from ge)
  omega

end Lachesis.FA4SplitContext.Soft.Feed
#print axioms Lachesis.FA4SplitContext.Soft.Feed.Track.timely
