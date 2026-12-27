import Kernels.AllReduce.Ring.Slots

/-! # Every use of a physical word has the same sender and allocation -/

namespace Lachesis.AllReduce.Route
open Front

variable {C : Calls} {S : Launches} {ds : List KDecoded}
  {j k r b s a l s' a' l' : Nat} (u : Route C j r b s a l)

include u

theorem source : s < 8 := by cases u <;> omega

theorem receiver : l = push j r ∨ l = norm j r := by cases u <;> simp

theorem allocation : a = r ∨ a = 14+r := by cases u <;> simp

theorem unicast (hr : r < 8) (h : l%16 < 8) : a = r := by
  cases u
  · rfl
  · unfold norm at h
    omega

theorem active : C.rows[j]? = some (C.rows.getD j 0) := by
  have pos : 0 < C.rows.getD j 0 := by cases u <;> omega
  rw [List.getD_eq_getElem?_getD] at pos ⊢
  cases eq : C.rows[j]? <;> simp [eq] at *

theorem due : Due (C.prior (j+1)) b := by
  have row := u.active
  cases u with
  | shard h hs hl hw _ eq => rw [eq]; exact C.shard_due row h hs hl hw
  | sum h hl hw eq => rw [eq]; exact C.sum_due row h hl hw

theorem phase (hc : Contract C S ds) : j%3 = C.phase b := by
  have := (hc.rows _ (List.mem_of_getElem? u.active)).2
  cases u with
  | shard h hs hl hw _ eq =>
    rw [eq]
    exact hc.slot_phase _ (by decide) (by omega) hl hw
  | sum h hl hw eq =>
    rw [eq]
    exact hc.slot_phase _ (by decide) (by omega) hl hw

/-- Changing the number of rows can suppress a use but cannot change
the sender. A shard and a sum are always in different halves. -/
theorem unique (hc : Contract C S ds) (v : Route C k r b s' a' l') :
    s = s' ∧ a = a' := by
  have := (hc.rows _ (List.mem_of_getElem? u.active)).2
  have := (hc.rows _ (List.mem_of_getElem? v.active)).2
  cases u with
  | shard h hs hl hw own eq =>
    cases v with
    | shard h' hs' hl' hw' own' eq' =>
      have same := hc.shard_unique (by omega) hs hl hw (by omega) hs' hl' hw'
        (own.trans own'.symm) (eq.symm.trans eq')
      exact ⟨same.1,rfl⟩
    | sum h' hl' hw' eq' =>
      have same := hc.slot_unique (by decide) (by omega) hl hw (by decide) (by omega) hl' hw'
        (eq.symm.trans eq')
      cases same.1
  | sum h hl hw eq =>
    cases v with
    | shard h' hs' hl' hw' _ eq' =>
      have same := hc.slot_unique (by decide) (by omega) hl hw (by decide) (by omega) hl' hw'
        (eq.symm.trans eq')
      cases same.1
    | sum h' hl' hw' eq' =>
      have same := hc.slot_unique (by decide) (by omega) hl hw (by decide) (by omega) hl' hw'
        (eq.symm.trans eq')
      exact ⟨congrArg (·%8) same.2.1, rfl⟩

end Lachesis.AllReduce.Route
