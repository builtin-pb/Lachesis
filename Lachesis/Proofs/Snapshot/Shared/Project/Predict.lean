import Proofs.Snapshot.Shared.Project.Scan
import Proofs.Snapshot.Shared.Project.Divergence

/-! # Use a predicted meeting word on an issued trace -/

namespace Lachesis.Project.Trace
open Flow Warp

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)}
  {x : Trace e rs} {a b c i j k m n p : Nat} {w v : List Nat}

variable {A : Nat → Offer → Prop} {P : Offer → Prop}

/-- Check the advance and the input of the actual masked line. The
meeting itself may fail, provided some input broke the prediction. -/
structure Responds (x : Trace e rs) (i : Nat) (P : Offer → Prop) : Prop where
  advance : (x.st (i+1)).fault = false → x.Tick i
  answer : ∀ ⦃r o ins⦄, rs[i]? = some r → MeetR r (e.meet (x.st i).meets) o ins →
    P o ∧ ((∀ msg ys, MeetR r (e.meet (x.st i).meets) msg ys → ∀ l o, ys l = some o → P o) → (x.st (i+1)).fault = false)

/-- A lane at the `n`-th meeting of the word from `a`, having passed those before it, offers what `A n` says. A loop's
meetings repeat the same lines, but an operand may turn with the loop, as an address in a ring does. -/
def Timed (x : Trace e rs) (a : Nat) (w : List Nat) (A : Nat → Offer → Prop) : Prop :=
  ∀ ⦃i n⦄, a ≤ i → i < rs.length → (x.st i).fault = false → x.Ticks a i → (x.st i).meets = (x.st a).meets + n →
    w[n]? = some (x.st i).pc → x.Responds i (A n)

variable [DecidableEq L]

theorem Tick.quiet (live : i < rs.length) (clean : (x.st i).fault = false)
    (post : (x.st (i+1)).fault = false)
    (quiet : meeting e.code (x.st i).pc = false) : x.Tick i := by
  simp only [Tick,quiet,Bool.toNat_false,Nat.add_zero,Bool.false_eq_true,false_implies,
    and_true]
  rcases x.step (List.getElem?_eq_getElem live) with valid|⟨_,_,past⟩
  · obtain ⟨_,g,o,site,ok⟩ := stepFacts valid
    simp only [meeting,site,Option.any_some] at quiet
    simp [ok.meets post,quiet]
  rw [past.1]
  simp [TState.clearFault,clean]

omit [DecidableEq L] in
private theorem since (f : Frontier x a p m c) (live : i < rs.length) (lo : a ≤ i)
    (regular : x.Ticks a i) (prior : x.Prior m i) :
    (x.st i).fault = false ∧ m ≤ (x.st i).meets := by
  induction i,lo using Nat.le_induction with
  | base =>
    have h := (f.active live).2
    exact ⟨h.clean,h.word.ge⟩
  | succ i ge ih =>
    have ll := ih (by omega) (fun _ l h => regular l (by omega))
      (fun _ h => prior (by omega))
    exact ⟨prior (Nat.lt_succ_self _) ll.2,by rw [(regular ge (Nat.lt_succ_self _)).1]; omega⟩

theorem Score.regular (score : x.Score a b w) (f : Frontier x a p m c)
    (play : x.Timed a w A) (limit : i ≤ b) (live : i ≤ rs.length)
    (prior : x.Prior m i) : x.Ticks a i := by
  induction i with
  | zero => intro j _ lt; omega
  | succ i ih =>
    have past := ih (by omega) (by omega) (fun _ hi => prior (by omega))
    intro j ge lt
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ lt) with earlier | eq
    · exact past ge earlier
    subst j
    obtain ⟨clean,bnd⟩ := since f live ge past (fun _ h => prior (by omega))
    have post := prior (Nat.lt_succ_self _) bnd
    cases hit : meeting e.code (x.st i).pc with
    | false => exact Tick.quiet live clean post hit
    | true =>
      obtain ⟨n,clock,entry⟩ := score.predict ge limit live past hit
      exact (play ge live clean past clock entry).advance post

theorem frontier_offer {r o ins} (f : Frontier x a p m c)
    (row : rs[i]? = some r) (lo : m ≤ (x.st i).meets)
    (offer : MeetR r (e.meet (x.st i).meets) o ins) :
    a ≤ i ∧ (x.st i).fault = false ∧ meeting e.code (x.st i).pc := by
  have live := (List.getElem?_eq_some_iff.mp row).choose
  have valid : Valid e (x.st i) r (x.st (i+1)) := by
    rcases x.step row with v|⟨_,empty,_⟩
    · exact v
    obtain ⟨k,j,msg⟩ := offer
    simp [empty] at msg
  have used : m < x.issuedCount (i+1) := lo.trans_lt ((valid_meets valid).2 _ _ _ offer).2
  have entered : a ≤ i := by
    by_contra! late
    rcases le_or_gt rs.length a with done|active
    · exact used.not_ge ((counts live le_rfl).trans (f.stopped done))
    have tick := counts (x := x) (i := i+1) late active.le
    have start := (f.active active).2
    unfold issuedCount at tick
    rw [start.clean,start.word,Bool.toNat_false,Nat.add_zero] at tick
    exact used.not_ge tick
  obtain ⟨clean,g,z,site,facts⟩ := stepFacts valid
  have hit := (facts.meet _ _ _ offer).1
  have meetingAt : meeting e.code (x.st i).pc := by simp [meeting,site,hit]
  exact ⟨entered,clean,meetingAt⟩

/-- Beyond the common word, the warp may enter a different protocol.
A later fault cannot participate at any earlier meeting. -/
theorem Score.predicts {required : Nat → Prop} (score : x.Score a b w) (f : Frontier x a p m c)
    (endAt : b < rs.length → ∀ n, required n → n < w.length)
    (play : x.Timed a w A) : x.Predicts m A required := by
  intro i r o ins row lo prior offer need
  have live := (List.getElem?_eq_some_iff.mp row).choose
  obtain ⟨entered,clean,meetingAt⟩ := frontier_offer f row lo offer
  have lt : i < b := by
    by_contra! le
    have reached := le.trans live.le
    have pre : x.Prior m b := fun _ l => prior (l.trans_le le)
    have step := score.regular f play le_rfl reached pre
    have h := score.finish reached step
    have base := (f.active (entered.trans_lt live)).2.word
    have high := counts (x := x) le live.le
    rw [issuedCount,issuedCount,h,base,clean,Bool.toNat_false] at high
    have := endAt (le.trans_lt live) _ need
    omega
  have past := score.regular f play lt.le live.le prior
  obtain ⟨n,pos,s⟩ := score.predict entered lt live past meetingAt
  have eq := pos
  rw [(f.active (entered.trans_lt live)).2.word] at eq
  rw [show (x.st i).meets-m = n by omega]
  exact (play entered live clean past pos s).answer row offer

/-- It suffices to justify the meetings in this segment. We prove that
a first failure inside the segment would be at one of those ordinals. -/
theorem Score.noFault (score : x.Score a b w) (f : Frontier x a p m c)
    (play : x.Timed a w A)
    (safe : ∀ ⦃j⦄, j < rs.length → m ≤ (x.st j).meets → (x.st j).meets - m < w.length →
      (x.st (j+1)).fault = false)
    (limit : i ≤ b) (live : i ≤ rs.length) : x.Prior m i := by
  induction i with
  | zero => exact fun _ lt => (Nat.not_lt_zero _ lt).elim
  | succ i ih =>
    have pre := ih (by omega) (by omega)
    intro j lt lo
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ lt) with less|eq
    · exact pre less lo
    subst i
    cases fault : (x.st (j+1)).fault with
    | false => rfl
    | true =>
      have row := List.getElem?_eq_getElem (show j < rs.length from live)
      obtain ⟨_,o,r,msg⟩ := failed (x := x) row fault
      obtain ⟨le,_,hit⟩ := frontier_offer f row lo msg
      have past := score.regular f play (by omega) (by omega) pre
      obtain ⟨n,pos,h⟩ := score.predict le limit live past hit
      rw [(f.active (le.trans_lt live)).2.word] at pos
      have := (List.getElem?_eq_some_iff.mp h).choose
      exact fault.symm.trans (safe live lo (by omega))

end Lachesis.Project.Trace
