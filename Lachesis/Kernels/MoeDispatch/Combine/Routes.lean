import Kernels.MoeDispatch.Combine.Bounds
import Kernels.MoeDispatch.Ballot

/-! # Map order and prefix counts

A route is absent, or names a target rank and a ticket. The active
lanes publish the corresponding pointers in order. Their destination
index is the number of set bits strictly below their own lane. -/

namespace Lachesis.Dispatch.Combine
open Front

structure Routes where
  get : Nat → Option (Nat × Nat)

def invalid := 2^32 - 1

namespace Routes

def Valid (a : Routes) (m : Nat) : Prop :=
  ∀ u < 8, ∀ q s, a.get u = some (q,s) → q < 8 ∧ s < m

def active (a : Routes) (u : Nat) : Bool := decide (u < 8) && (a.get u).isSome

def ticket (a : Routes) (u : Nat) :=
  if u < 8 then ((a.get u).map Prod.snd).getD invalid else invalid

def rank (a : Routes) (u : Nat) := ((a.get u).map Prod.fst).getD invalid

def ptr (a : Routes) (C : Calls) (j r u : Nat) :=
  C.buffer r (a.rank u) + (At.contributions C.capacity + returnRow C j r (a.ticket u))

def order (a : Routes) := (List.range 8).filter a.active

def compact (a : Routes) : Rows :=
  ⟨a.order.length,fun k => a.rank (a.order.getD k 0),fun k => a.ticket (a.order.getD k 0)⟩

variable {a : Routes} {m u : Nat}

theorem live_lane (h : a.active u) : u < 8 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).1

theorem used (h : a.Valid m) (ha : a.active u) :
    a.rank u < 8 ∧ a.ticket u < m := by
  have lane := live_lane ha
  cases he : a.get u with
  | none => simp [active,he] at ha
  | some e =>
    obtain ⟨q,s⟩ := e
    simpa [rank,ticket,he,lane] using h u lane q s he

theorem unused (ha : ¬a.active u) : a.ticket u = invalid := by
  by_cases hu : u < 8
  · have no : a.get u = none := by simpa [active,hu] using ha
    simp [ticket,no]
  simp [ticket,hu]

theorem ticket_lt (h : a.Valid m) (hm : m ≤ 16384) (u : Nat) : a.ticket u < 2^32 := by
  by_cases live : a.active u
  · have := (used h live).2; omega
  rw [unused live]; decide

theorem compact_valid (h : a.Valid m) : a.compact.Valid m := by
  constructor
  · exact (List.length_filter_le _ _).trans (List.length_range (n:=8)).le
  intro k hk
  change k < a.order.length at hk
  have yes : a.active (a.order.getD k 0) := by
    apply (List.mem_filter.mp (show a.order.getD k 0 ∈ a.order from ?_)).2
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk]
    exact List.getElem_mem _
  exact used h yes

end Routes

def mask (v : Told) := voteOf .ballot v.ins

def number (v : Told) := AluOp.apply (.popc 32) [mask v]

def place (v : Told) (u : Nat) := AluOp.apply (.popc 32) [mask v % 2^u]

theorem place_eq (v : Told) {u : Nat} (hu : u ≤ 32) :
    place v u = ((List.range u).filter (mask v).testBit).length := by
  change ((List.range 32).filter (mask v % 2^u).testBit).length = _
  rw [show 32 = u+(32-u) by omega,List.range_add,List.filter_append]
  have left : (List.range u).filter (mask v % 2^u).testBit =
      (List.range u).filter (mask v).testBit := by
    apply List.filter_congr
    intro k hk
    simp [Nat.testBit_mod_two_pow,List.mem_range.mp hk]
  have right : ((List.range (32-u)).map (u+·)).filter (mask v % 2^u).testBit = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro k hk
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hk
    have lo := Nat.le_add_right u x
    simp [Nat.testBit_mod_two_pow,Nat.not_lt.mpr lo]
  rw [left,right,List.append_nil]

theorem place_lt (v : Told) {u : Nat} (hu : u < 8) : place v u < 8 := by
  rw [place_eq v (by omega)]
  exact (List.length_filter_le _ _).trans_lt (by simpa using hu)

theorem prefix_mask {u : Nat} (hu : u < 8) :
    AluOp.apply (.not 32) [AluOp.apply (.shl 32) [invalid,u]] = 2^u - 1 := by
  interval_cases u <;> rfl

end Lachesis.Dispatch.Combine
