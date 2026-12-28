import Kernels.MegaMhc.Flows
import Kernels.MegaMhc.Uses

/-! # The lines of a leg that hand on or take over: its fences, its waits for its own units, its warp's barriers

`Tag.has t b o` says that leg `t` has a line of kind `b` at its step `o`; `Ways.lit` gives the event. -/

namespace Lachesis.MegaMhc
open Front Flow Exec

/-- The kinds of these lines. -/
inductive Beacon
  /-- `fence.proxy.async.shared::cta`, and `tcgen05`'s fences. -/
  | proxy | before | after
  /-- The commit of a group of bulk copies, and the wait for all of them. -/
  | group | done
  /-- The wait for the thread's stores to the Tensor Memory (`true`), or its loads. -/
  | tc (st : Bool)
  /-- The warp's barrier. -/
  | pull
  deriving DecidableEq, Repr

/-- The event that such a line makes, and its place in the step. -/
def Beacon.event : Beacon → Option (Nat × Ev Loc)
  | proxy => some (0, .fence (.proxy (.sp .shared)))
  | before => some (0, .fence .tcBefore)
  | after => some (0, .fence .tcAfter)
  | group => some (0, .commitGroup true)
  | done => some (0, .asyncWait (.group true 0))
  | tc st => some (2, .asyncWait (.tc st))
  | pull => none

noncomputable def Item.is (it : Item) (b : Beacon) : Bool := it.on.isNone && match b, (lines it.pc).2 with
  | .proxy, .fence (.proxy (.sp .shared)) => true
  | .before, .fence .tcBefore => true
  | .after, .fence .tcAfter => true
  | .group, .groupCommit true => true
  | .done, .asyncWait (.group true 0) => true
  | .tc st, .tcWait st' => st == st'
  | .pull, .barWarp _ => true
  | _, _ => false

noncomputable def Tag.has (t : Tag) (b : Beacon) (o : Nat) : Bool := t.log.items.any fun it => Nat.beq it.o o && it.is b

theorem Tag.has_item {t : Tag} {b : Beacon} {o : Nat} (h : t.has b o = true) : ∃ it ∈ t.log.items, it.o = o ∧ it.is b = true := by
  obtain ⟨it, h1, h2⟩ := List.any_eq_true.1 h
  rw [Bool.and_eq_true, Nat.beq_eq] at h2
  exact ⟨it, h1, h2.1, h2.2⟩

namespace Ways
variable {S : Launches} {X : Run S} (W : Ways X)

/-- **A line's event**, where the execution has its step. -/
theorem lit {u : Threads S} {j : Nat} {x : Tag × Spot} (hx : W.tag u j = some x) {b : Beacon} {o k : Nat} {z : Ev Loc} (h0 : x.1.has b o = true) (hb : b.event = some (k, z)) (hi : W.base u j + o < (X.all u).length) (hh : X.Here u (W.base u j + o + 1)) :
    ∃ e, X.H.ev e = .own u (u, W.base u j + o) k z := by
  obtain ⟨it, hit, rfl, h⟩ := Tag.has_item h0
  have K := W.leg u hx (m := it.o) (by omega) (W.paid u _ hi.le (hh.mono (Nat.le_succ _)))
  have I := K.item it hit le_rfl hi
  unfold Item.is at h
  rw [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨hon, h⟩ := h
  have A := I.at_ (W.coded u) (W.next u hi) hon
  have get : ∀ {r : List (List (Ev Loc))}, (X.all u)[W.base u j + it.o].own = r → (r[k]?).bind (·[0]?) = some z → ∃ e, X.H.ev e = .own u (u, W.base u j + it.o) k z := fun h1 h2 => Guide.own_ev hh (j := 0) (by rw [Guide.own_rec hi, h1]; exact h2)
  split at h <;> first | (cases h; done) | skip
  all_goals (rename_i hl; rw [hl] at A; cases hb)
  · exact get (congrArg _ A.fence) rfl
  · exact get (congrArg _ A.fence) rfl
  · exact get (congrArg _ A.fence) rfl
  · exact get (congrArg _ A.groupCommit) rfl
  · exact get (congrArg _ A.asyncWait) rfl
  · obtain rfl := eq_of_beq h
    obtain ⟨ins, a, c, rest, h1, rfl⟩ := Guide.goes_well (W := W.toGuide) hi hh (W.paid u _ hi.le (hh.mono (Nat.le_succ _))) (fun v _ i' hi' hh _ => W.paid v i' hi'.le hh) (A.tcWait (X.setup u.1)) nofun
    exact get (congrArg _ h1) rfl
end Ways
end Lachesis.MegaMhc
