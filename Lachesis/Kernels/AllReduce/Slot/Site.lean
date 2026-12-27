import Kernels.AllReduce.Poll.Component
import Kernels.AllReduce.Slot.Trace
import Kernels.AllReduce.Slot.Label
import Kernels.AllReduce.Clear.UseWords
import Kernels.AllReduce.Ring.Route

/-! # The instruction responsible for a slot access

An access carries the precise instruction and component numbers so
that distinct events at one writer can be ruled out. In particular the
component number of the multicast ranges over 32, not four.
-/

namespace Lachesis.AllReduce.History
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {A : H.Control}

namespace Buffers
variable (B : Buffers A)

def rows (C : Calls) (t : S.Thread) : Nat := C.rows.getD (t.1.val/16) 0

def row (C : Calls) (t : S.Thread) : Nat := t.2.1.val % rows (S:=S) C t

def lane (C : Calls) (t : S.Thread) : Nat := 128*(t.2.1.val / rows (S:=S) C t) + t.2.2.val

def worker (t : S.Thread) (hp : t.1.val%16 < 8) : Clear.Lane :=
  ⟨C,t.1.val%8,rows (S:=S) C t,row (S:=S) C t,t.2.1.val / rows (S:=S) C t,t.2.2.val,
    (B.plan t hp).w⟩

def sweep (t : S.Thread) (hp : t.1.val%16 < 8) (part : Bool) : Actions :=
  if part then (B.plan t hp).clr' else (B.plan t hp).clr

theorem swept (t : S.Thread) (hp : t.1.val%16 < 8) (part : Bool) :
    (B.worker t hp).Swept t.1.val part (B.sweep t hp part) := by
  cases part
  · exact (B.plan t hp).cleared
  · exact (B.plan t hp).cleared'

/-- The index within an action identifies the word inside the slot. -/
inductive StoreAt (B : Buffers A) (t : S.Thread) (hp : t.1.val%16 < 8)
    (i d r b a : Nat) : Prop where
  | shard :
    i = (B.plan t hp).z+15 → d < 4 → r = row (S:=S) C t % 8 → a = r →
    b = C.shardSlot (t.1.val/16) (row (S:=S) C t) (t.1.val%8) (lane (S:=S) C t) + 4*d →
    StoreAt B t hp i d r b a
  | sum {w : Nat} :
    (∃ rec, (B.plan t hp).sums.getLast? = some (i,rec)) → d = 4*r+w → w < 4 →
    row (S:=S) C t % 8 = t.1.val%8 → a = 14+r →
    b = C.sumSlot (t.1.val/16) (row (S:=S) C t) (lane (S:=S) C t) + 4*w →
    StoreAt B t hp i d r b a

inductive Use (B : Buffers A) (t : S.Thread) (i k d : Nat) (x : Ev Location) : Prop where
  | store {r b a v} (hp : t.1.val%16 < 8) :
    r < 8 → entry t.1.val + 11 < i → k = 0 → StoreAt B t hp i d r b a →
    x = .acc ⟨heapBytes t.1.val a b 4,.write (.strong .relaxed .sys) v⟩ →
    v < 2^32 → v ≠ 2^31 → Use B t i k d x
  | read {r b s a use v} :
    r < 8 → Route C (t.1.val/16) r b s a t.1.val →
    (t.1.val%16 < 8 → entry t.1.val + 11 < i) →
    x = .acc ⟨heapBytes t.1.val r b 4,.read (.strong .relaxed .sys) use v⟩ →
    (use = .ret ∨ use = .test Poll.marker ∨ use = .wait Poll.marker) → Use B t i k d x
  | clear {r b v} (hp : t.1.val%16 < 8) (part : Bool) :
    r = t.1.val%8 → entry t.1.val + 11 < i → k = 0 → d = 0 →
    (B.worker t hp).Given (t.1.val/16) →
    (i,Clear.erase t.1.val r b v) ∈ B.sweep t hp part →
    x = .acc ⟨heapBytes t.1.val r b 4,.rmw (.strong (.relaxed,.relaxed) .sys)
      (.atom (.alu (.min 32 true)) [2^31] 4) (some .ret) v⟩ → Use B t i k d x

/-- Every event in this record is an ordinary slot operation. -/
def Only (t : S.Thread) (i : Nat) (rc : Record) : Prop :=
  rc.unit = [] ∧ ∀ ⦃k d : Nat⦄ ⦃x⦄, (rc.own[k]?).bind (·[d]?) = some x → B.Use t i k d x

variable {t : S.Thread}

theorem dims (H : History S C) (hp : t.1.val%16 < 8) :
    row (S:=S) C t < rows (S:=S) C t ∧ row (S:=S) C t < 2048 ∧
    t.2.1.val / rows (S:=S) C t < 7 ∧ t.2.2.val < 128 ∧ lane (S:=S) C t < 896 := by
  obtain ⟨nb,na⟩ := H.push_dims t hp
  have := (H.contract.rows _ (List.mem_of_getElem? (H.contract.row_at t.1))).2
  obtain ⟨hx,hl⟩ := push_lane nb na
  have pos : 0 < C.rows.getD (t.1.val/16) 0 := by omega
  exact ⟨hx,hx.trans_le this,(Nat.div_lt_iff_lt_mul pos).mpr (by rwa [Nat.mul_comm]),na,hl⟩

theorem StoreAt.route {B : Buffers A} {hp : t.1.val%16 < 8} {i d r b a : Nat}
    (h : StoreAt B t hp i d r b a) :
    ∃ l, Route C (t.1.val/16) r b (t.1.val%8) a l := by
  obtain ⟨hx,_,_,_,hl⟩ := dims H hp
  cases h with
  | shard _ hd own eq off =>
    subst a
    exact ⟨_,.shard hx (Nat.mod_lt _ (by decide)) hl hd own.symm off⟩
  | sum _ _ hd own eq off =>
    subst a
    exact ⟨_,own ▸ Route.sum hx hl hd off⟩

end Buffers
end Lachesis.AllReduce.History
