import Kernels.MoeDispatch.Maps.Line
import Kernels.MoeDispatch.Ticket.Round

/-! # The compacting warp sees just the booked destinations

A prefix may stop before a visiting token requests its ticket. That
pair can be omitted since a map load requires exit of local dispatch.
In a complete run every visit has its ticket. -/

namespace Lachesis.Dispatch
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} {j r z u q o : Nat}

theorem owner_lt (own : owner C j r z u = some q) : q < 8 := by
  unfold owner at own
  dsimp only at own
  split at own
  · cases own; omega
  contradiction

namespace History
open Classical in
noncomputable def route (H : History S C) : Combine.Router :=
  fun j r z => ⟨fun u =>
    if Dispatch.first C j r z u then
      (owner C j r z u).bind fun q =>
        if H.slot j r q z < H.count j r q then some (q,H.slot j r q z) else none
    else none⟩

noncomputable def field (H : History S C) (j r z u o : Nat) : Nat :=
  if o=At.ranks then (H.route j r z).rank u else (H.route j r z).ticket u

namespace Sends.Counter
variable {D : H.Sends} (B : D.Counter) (ids : H.IDReads) (hj : j < C.count) (hr : r < 8)
include B ids
include hj hr in
theorem route_valid (z : Nat) : (H.route j r z).Valid (C.slots j) := by
  intro u _ q s eq
  simp only [route] at eq
  split at eq
  · cases own : owner C j r z u with
    | none => simp [own] at eq
    | some a =>
      have lt := owner_lt own
      rw [own,Option.bind_some] at eq
      split at eq
      · cases eq
        exact ⟨lt,lt_of_lt_of_le (by assumption) (B.fits ids hr lt hj).1⟩
      contradiction
  contradiction

include hj hr in
theorem matches_route
    (exits : ∀ t : S.Thread, t.1.val = Dispatch.launch j 1 r → ∃ q k e, H.X.ev e = .own t q k .exit)
    (hz : z < C.rows j r) : (H.route j r z).Matches C j r z (H.slot j) := by
  intro u hu
  by_cases first : Dispatch.first C j r z u
  · obtain ⟨q,own⟩ := Option.isSome_iff_exists.mp first.1
    have won := B.into ids hj hr (owner_lt own) exits hz ⟨u,hu,own⟩
    simp [route,first,own,won]
  simp [route,first]

theorem written {t : S.Thread} {ht : t.1.val/8%6=1}
    (hn : C.rows (t.1.val/48) (t.1.val%8) ≠ 0)
    (hu : t.2.2.val < 8) {e : H.E} (ev : D.Recorded t ht o e) :
    (D.plan t ht).mapped o%2^32 = H.field (t.1.val/48) (t.1.val%8) t.2.1.val t.2.2.val o ∧
    H.field (t.1.val/48) (t.1.val%8) t.2.1.val t.2.2.val o < 2^32 := by
  let p := D.plan t ht
  obtain ⟨yes,no⟩ := B.values ids ht hn hu ev (p.line_bounds hu o).1.le
  by_cases fst : Dispatch.first C (t.1.val/48) (t.1.val%8) t.2.1.val t.2.2.val
  · obtain ⟨q,own,peer,ticket,lt⟩ := yes fst
    have hq := owner_lt own
    have bound := lt.trans (B.fits ids (by omega : t.1.val%8 < 8) hq (H.contract.bound t.1)).2
    have small : q < 2^32 := by omega
    simp only [Send.Plan.mapped,field,Combine.Routes.rank,Combine.Routes.ticket,route,
      fst,hu,own,lt,peer,ticket,↓reduceIte,Option.bind_some,Option.map_some,Option.getD_some]
    split <;> exact ⟨Nat.mod_eq_of_lt (by assumption),by assumption⟩
  obtain ⟨peer,ticket⟩ := no fst
  simp only [Send.Plan.mapped,field,Combine.Routes.rank,Combine.Routes.ticket,route,
    fst,hu,peer,ticket,↓reduceIte,Option.map_none,Option.getD_none,ite_self]
  decide

end Sends.Counter
end History
end Lachesis.Dispatch
#print axioms Lachesis.Dispatch.History.Sends.Counter.written
