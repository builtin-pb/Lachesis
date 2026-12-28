import Kernels.FA4SplitContext.SoftFeedReuse

/-! # Matrix-side order inferred from the two running counts

For a fixed probability word, count earlier waits and earlier commits
to the matching score word. A new score commit has at most as many
predecessors as there are waits. This formulation also applies before
a lane has returned from all its waits. -/

namespace Lachesis.FA4SplitContext.Soft.Feed
open Front Flow Prepare Tile Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x u j i k m n : Nat}
  {e q : H.E} {w : Port} {r : Record}

abbrev Count := Nat × Nat

def count (H : History c S p f a) (t : S.Thread) (x u : Nat) (w : Port) (i : Nat) : Count :=
  (Link.sequence H t 1 (w.fp x u) i,number H t (Port.score.fp x u) i)

structure Timely (x u limit : Nat) (w : Port) (d : Count) (r : Record) : Prop where
  wait : Link.mark 1 (w.fp x u) r = true →
    ∃ v, r.own[1]? = some [.acc ⟨w.fp x u,Link.listen (d.1+1) v⟩]
  commit : commits (Port.score.fp x u) r = true → d.2 ≤ d.1
  terminal : commits (shared x (160+8*u) 8) r = true → d.1=limit

def Schedule (H : History c S p f a) (x u : Nat) (w : Port) : Prop :=
  ∀ ⦃t : S.Thread⦄, MatrixLane x t → ∀ ⦃e i k y⦄, H.X.ev e = .own t (t,i) k y →
    ∀ ⦃m⦄, m ≤ i → ∀ ⦃r⦄, (H.runs t)[m]?=some r → r ≠ ⟨[],[]⟩ →
      ∃ l, Timely x u l w (count H t x u w m) r ∧
        ∀ B : Corr.Fix.Block c, c.owner B.b (256*B.m) B.h B.s=x →
          l=Corr.Fix.turns c B.b B.s+1

theorem counted {fp : List Location} (lt : j < Link.sequence H t 1 fp i) :
    ∃ m < i, Link.sequence H t 1 fp m = j ∧ ∃ r, (H.runs t)[m]?=some r ∧
      Link.mark 1 fp r = true := by
  induction i with
  | zero => simp [Link.sequence] at lt
  | succ i ih =>
    rcases lt_or_ge j (Link.sequence H t 1 fp i) with h|h
    · obtain ⟨m,hm,a⟩ := ih h
      exact ⟨m,by omega,a⟩
    rw [Link.next_sequence] at lt
    split at lt
    · rename_i hit
      cases hr : (H.runs t)[i]? with
      | none => simp [hr] at hit
      | some r => exact ⟨i,Nat.lt_succ_self _,by omega,r,hr,by simpa [hr] using hit⟩
    omega

theorem Schedule.received {y : Ev Location} (A : Schedule H x u w) (lane : MatrixLane x t)
    (ev : H.X.ev e = .own t (t,i) k y)
    (lt : j < Link.sequence H t 1 (w.fp x u) i) :
    ∃ d, Received H x u w j d ∧ H.X.po d e ∧ H.X.Before d e := by
  obtain ⟨m,hm,num,r,hr,hit⟩ := counted lt
  obtain ⟨v,one⟩ := (A lane ev hm.le hr (Link.marked_nonempty hit)).choose_spec.1.wait hit
  simp only [count,num] at one
  obtain ⟨d,st⟩ := Link.earlier_stage ev (.inl hm) hr one
  exact ⟨d,⟨t,m,v,lane,num,st⟩,H.po st.event ev (.inl hm),Link.earlier_wait ev hm st⟩

theorem driver (A : ∀ w : Port, w ≠ .score → Schedule H x u w) : Driver H x u := by
  constructor
  · rintro j e ⟨t,i,v,q,lane,_,num,a⟩ w hw
    have le := ((A w hw) lane a.issuer le_rfl a.source (by simp)).choose_spec.1.commit
      (by simp [commits,Port.fp,Port.base,Access.signal])
    change number H t (shared x (96+8*u) 8) i ≤ Link.sequence H t 1 (w.fp x u) i at le
    rw [num] at le
    obtain ⟨d,h,_,edge⟩ := (A w hw).received lane a.issuer le
    exact ⟨d,h,edge.tail (.inl (.inr (.inl (by rw [issueOf,a.event]))))⟩
  rintro w j q hw ⟨t,i,v,lane,num,a⟩
  obtain ⟨d,h,po,_⟩ := (A w hw).received lane a.event
    (j:=j) (by rw [num]; omega)
  exact ⟨d,h,po⟩

end Lachesis.FA4SplitContext.Soft.Feed
#print axioms Lachesis.FA4SplitContext.Soft.Feed.driver
