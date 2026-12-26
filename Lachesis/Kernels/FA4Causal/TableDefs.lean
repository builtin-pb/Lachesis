import Kernels.FA4Causal.RulesMeet

/-! # What a thread does with the scheduler's words, whatever it is told

A thread that was told a wrong answer goes on, and what it does then may be what another was told. So here is what holds of any thread in any state, also behind a line that failed: once it has heard, in its first three meetings, where the shared array lies and which warp it is in, its accesses to the two barriers `answered` and `noted` and to the answer itself follow one another in one way only, and only their number hangs on what it is told.
-/

namespace Lachesis.FA4Causal
open Front Flow

/-- The bytes of the scheduler's words, and the block's barrier 0. -/
def Talk (c : Nat) (l : Loc) : Prop := (∃ p, 2336 ≤ p ∧ p < 2368 ∧ l = sm c p) ∨ l = .bar c 0
/-- The record has an access there; of a unit only writes count, since a product whose descriptor was heard wrongly reads anywhere. -/
def Touches (c : Nat) (r : Rec) : Prop := (∃ st ∈ r.own, ∃ a, Ev.acc a ∈ st ∧ ∃ l ∈ a.fp, Talk c l) ∨ ∃ u ∈ r.unit, ∃ a ∈ u, a.op.writes = true ∧ ∃ l ∈ a.fp, Talk c l

/-- A wait for `m` phases of the barrier at `o`. -/
def waitRec (c o m : Nat) (v u : Val) : Rec := ⟨[[.acc ⟨mb c o, .read (.strong .relaxed .cta) (.test (.parity (odd m))) v⟩], [.acc ⟨mb c o, .read (.strong .acquire .cta) (.wait (.parity (odd m))) u⟩]], []⟩
def arriveRec (c o tx : Nat) (v : Val) : Rec := ⟨[[.acc ⟨mb c o, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 (tx : Nat)) (some .ret) v⟩]], []⟩
def askRec (c r : Nat) (u : Val) : Rec := ⟨[[.issue (.tryCancel r)]], [[⟨by_ c answerAt 16, .write .weak r⟩, .signal (mb c answered) (.mb 0 (-16)) u]]⟩
def toldRec (c : Nat) (v v' : Val) : Rec := ⟨[[.acc ⟨by_ c answerAt 8, .read .weak .ret v⟩, .acc ⟨by_ c (answerAt + 8) 8, .read .weak .ret v'⟩]], []⟩

/-- The fence between the generic proxy and the asynchronous one, which writes the answers. -/
def fenceRec : Rec := ⟨[[.fence (.proxy (.sp .shared))]], []⟩

/-- **What comes next**: in round `n` (the thread has noted `n` answers) and part `p` of it, record `r` leads to round `n'` and part `p'`. Warp 14 first waits until `n` answers are noted by all; then its lane 0 may arrive for the answer, once, and a lane may ask, once; every warp waits for the round's answer, reads it, and notes it behind a proxy fence. -/
inductive Letter (c w l : Nat) : Nat → Nat → Rec → Nat → Nat → Prop
  | ready {n v u} (hw : w = 14) : Letter c w l n 0 (waitRec c noted n v u) n 1
  | pledge {n v} (hw : w = 14) (hl : l = 0) : Letter c w l n 1 (arriveRec c answered 16 v) n 2
  | ask {n p r u} (hw : w = 14) (hp : p = 1 ∨ p = 2) : Letter c w l n p (askRec c r u) n 3
  | wait {n p v u} (hp : if w = 14 then 1 ≤ p ∧ p ≤ 3 else p = 0) : Letter c w l n p (waitRec c answered (n + 1) v u) n 4
  | told {n v v'} : Letter c w l n 4 (toldRec c v v') n 4
  | fence {n} : Letter c w l n 4 fenceRec n 5
  | note {n v} : Letter c w l n 5 (arriveRec c noted 0 v) (n + 1) 0
  | other {n p r} (h : ¬Touches c r) : Letter c w l n p r n p

/-- Record after record, from round `n`, part `p`. -/
inductive Letters (c w l : Nat) : Nat → Nat → List Rec → Prop
  | nil {n p} : Letters c w l n p []
  | cons {n p r n' p' rs} (h : Letter c w l n p r n' p') (hs : Letters c w l n' p' rs) : Letters c w l n p (r :: rs)

/-- The records of the first lines: the two words are set up, and barrier 0 is met. -/
def Early (c : Nat) (r : Rec) : Prop :=
  ¬Touches c r ∨ (∃ n : MbCount, (n.1 = 1 ∧ r = ⟨[[.acc ⟨mb c answered, .fresh n⟩]], []⟩) ∨ (n.1 = 512 ∧ r = ⟨[[.acc ⟨mb c noted, .fresh n⟩]], []⟩)) ∨
    ∃ rest u v, r.unit = [] ∧ r.own = rest ++ [[.acc ⟨[.bar c 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 512 1) none u⟩], [.acc ⟨[.bar c 0], .read (.strong .acquire .cta) (.wait (.past u.phase)) v⟩]] ∧
      ∀ st ∈ rest, ∀ a, Ev.acc a ∈ st → ∀ l ∈ a.fp, ¬Talk c l
/-- The record meets barrier 0. -/
def Bar0 (c : Nat) (r : Rec) : Prop := ∃ st ∈ r.own, ∃ a, Ev.acc a ∈ st ∧ .bar c 0 ∈ a.fp ∧ a.op.writes = true

variable {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k}

/-- The thread heard in its first three meetings, but for one that its last record is of, what the first lane there offers by the text, from its own line. -/
def Begun (t : Thread k) (rs : List Rec) : Prop := ∀ (i m : Nat) (r : Rec) (j j' : Nat) (o : Offer) (ins : Offers), m < 3 → i + 1 < rs.length → rs[i]? = some r → (r.own[j]?).bind (·[j']?) = some (.meet (.meet t.1 (wp t) full m) o ins) →
  (∃ o', ins 0 = some o' ∧ o'.arg = if m = 0 then adr 0 else wp t) ∧ ∀ p o2, ins p = some o2 → o2.site = o.site

/-! ## The barrier of the first thirteen warps, and the handle -/

/-- The record arrives at barrier `b`, for `n` threads as the text has it, and waits there. -/
def Crosses (c : Nat) (b : BarId) (n n' : Nat) (waits : Bool) (r : Rec) : Prop := ∃ (rest : List (List (Ev Loc))) (u v : Val), r.unit = [] ∧ (∀ st ∈ rest, ∀ a, Ev.acc a ∈ st → .bar c b ∉ a.fp) ∧
  r.own = rest ++ [[.acc ⟨[.bar c b], .rmw (.strong (.relaxed, .release) .cta) (.bar (n, none) 0 n' 1) none u⟩]] ++ if waits then [[.acc ⟨[.bar c b], .read (.strong .acquire .cta) (.wait (.past u.phase)) v⟩]] else []
/-- It has an access there. -/
def AtBar (c : Nat) (b : BarId) (r : Rec) : Prop := ∃ st ∈ r.own, ∃ a, Ev.acc a ∈ st ∧ .bar c b ∈ a.fp

end Lachesis.FA4Causal
