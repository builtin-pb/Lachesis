import Proofs.Snapshot.Shared.Project.Passage
import Proofs.Snapshot.Shared.Project.Shuffle

/-!
# A cut at the next meeting

The lanes can arrive after different numbers of records. Each cut
gives an upper bound on the meeting words of a lane that has stopped
and the exact incoming state of a lane that can make another offer.
An offer past a failure still counts. No assumption about what is
executed after this cut is needed.
-/
namespace Lachesis.Project
open Warp Flow Front

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)} {x : Trace e rs}
  {p q m c i j : Nat}

theorem Trace.runBy (x : Trace e rs) : RunBy (Issued e) (x.st 0) rs (x.st rs.length) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    let tail : Trace e rs := ⟨fun i => x.st (i+1),fun _ _ hit => x.step (i := _+1) hit⟩
    exact ⟨x.st 1,x.step (i := 0) rfl,ih tail⟩

structure Clock (s : State) (m c : Nat) : Prop where
  clean : s.fault = false
  word : s.meets = m
  round : s.clu = c
  eligible : ∃ n < 32, s.elected = none ∨ s.elected = some n

structure Frontier (x : Trace e rs) (i p m c : Nat) : Prop where
  before : ∀ ⦃j⦄, j < i → j ≤ rs.length → (x.st j).pc < p
  last : i = rs.length → (x.st i).pc ≤ p
  stopped : rs.length ≤ i → (x.st rs.length).meets + (x.st rs.length).fault.toNat ≤ m
  active : i < rs.length → (x.st i).pc = p ∧ Clock (x.st i) m c

namespace Frontier

theorem first (start : x.st 0 = e.start) (entry : e.entry = 0) :
    Frontier x 0 0 0 0 := by
  refine ⟨by omega,fun _ => ?_,fun h => ?_,fun _ => ?_⟩
  · rw [start]; exact entry.le
  · rw [Nat.eq_zero_of_le_zero h,start]; exact le_rfl
  rw [start]
  exact ⟨entry,rfl,rfl,rfl,0,by decide,.inl rfl⟩

theorem passed (f : Frontier x i p m c) (le : j ≤ rs.length) (high : p < (x.st j).pc) :
    i < j := by
  by_contra! ge
  rcases ge.eq_or_lt with rfl | strict
  · rcases le.eq_or_lt with eq | lt
    · exact high.not_ge (f.last eq)
    exact high.ne (f.active lt).1.symm
  exact high.asymm (f.before strict le)

theorem live [DecidableEq L] {o : Offer} {ins : Offers} (f : Frontier x i p m c)
    (event : MeetIn rs (e.meet m) o ins) (inj : Function.Injective e.meet) : i < rs.length := by
  obtain ⟨n,_,lt,eq⟩ := (later_meets x.runBy).2 _ _ _ event
  obtain rfl := inj eq
  exact lt_of_not_ge fun h => lt.not_ge (f.stopped h)

/-- A jump can skip an entire interval, including meetings for other
warps. A stopped lane can have a fault at the current site. -/
theorem advance {n d : Nat} (f : Frontier x i p m c) (pq : p < q) (mon : m ≤ n)
    (exitAt : i < rs.length → (x.st (i+1)).pc ≤ q ∧
      (x.st (i+1)).meets + (x.st (i+1)).fault.toNat ≤ n)
    (continueAt : i+1 < rs.length → (x.st (i+1)).pc = q ∧ Clock (x.st (i+1)) n d) :
    Frontier x (i+1) q n d := by
  refine ⟨?_,fun eq => (exitAt (by omega)).1,?_,continueAt⟩
  · intro j lt le
    rcases (show j ≤ i by omega).eq_or_lt with rfl | lt'
    · rcases le.eq_or_lt with eq | live
      · exact (f.last eq).trans_lt pq
      rw [(f.active live).1]
      exact pq
    exact (f.before lt' le).trans pq
  intro le
  by_cases done : rs.length ≤ i
  · exact (f.stopped done).trans mon
  have b := (exitAt (by omega)).2
  rwa [show rs.length = i+1 by omega]

theorem next {n d : Nat} (f : Frontier x i p m c) (pq : p < q) (mon : m ≤ n)
    (moves : i < rs.length → (x.st (i+1)).pc = q ∧ Clock (x.st (i+1)) n d) :
    Frontier x (i+1) q n d := by
  refine f.advance pq mon (fun lt => ?_) (fun lt => moves (by omega))
  obtain ⟨atQ,clock⟩ := moves lt
  exact ⟨atQ.le,by simp [clock.clean,clock.word]⟩

end Frontier
end Lachesis.Project
