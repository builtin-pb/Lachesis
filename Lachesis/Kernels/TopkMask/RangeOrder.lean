import Kernels.TopkMask.Terminal
import Kernels.TopkMask.Cells

/-! # Complete traces up to each started launch

The predecessor of a launch with an event has completed. Iterate
this observation, choosing the full script for each thread in the
history which has supplied an exit. -/

namespace Lachesis.TopkMask.History
open Front Exec
set_option Elab.async false
variable {S : Launches} {t : S.Thread} (H : History S)

private theorem begun {e : H.E} (ht : H.X.thOf e = some t) (hp : 0 < t.1.val) :
    ∃ w, H.X.ev w = .own t (t,0) 0 (.asyncWait .start) := by
  have ni : ¬H.X.IsInit e := by
    rintro ⟨_,_,he⟩
    simp [thOf,he] at ht
  obtain ⟨v,i,k,x,he⟩ := H.participant ni
  obtain rfl : v = t := by simpa [thOf,he] using ht
  obtain ⟨j,l,q,h⟩ := H.own he
  have eq : i = j := (Prod.mk.inj q).2
  subst j
  obtain ⟨r,hr,own⟩ := Option.bind_eq_some_iff.mp h
  rcases Nat.eq_zero_or_pos i with rfl|pos
  · obtain rfl := H.first hp hr
    cases k <;> cases l <;> simp at own
    subst x
    exact ⟨e,he⟩
  · have len := List.getElem?_eq_getElem (pos.trans (List.getElem?_eq_some_iff.mp hr).1)
    exact H.earlier he (.inl pos) (m := 0) (n := 0) (j := 0)
      (by rw [ownAt,len,H.first hp len]; rfl)

private theorem preceded (n : Nat) {t : S.Thread} {e : H.E}
    (hn : t.1.val = n) (ht : H.X.thOf e = some t) :
    ∀ u : S.Thread, u.1.val < n → ∃ e i k, H.X.ev e = .own u (u,i) k .exit := by
  induction n generalizing t e with
  | zero => intro _ _; omega
  | succ n ih =>
    intro u hu
    obtain ⟨w,hw⟩ := H.begun ht (by omega)
    by_cases h : u.1.val = n
    · obtain ⟨_,k,a,ha⟩ := H.exited (H.waits (u := u) hw (by omega))
      obtain ⟨i,_,rfl,_⟩ := H.own ha
      exact ⟨a,i,k,ha⟩
    have bound : n < S.launches.length := by have := t.1.isLt; omega
    obtain ⟨v,hv⟩ := H.threadExists ⟨n,bound⟩
    have eq : v.1.val = n := congrArg Fin.val hv
    obtain ⟨_,_,a,ha⟩ := H.exited (H.waits (u := v) hw (by omega))
    exact ih (e := a) eq (by simp [thOf,ha]) u (by omega)

theorem ordered (clean : ¬H.X.Failed) :
    ∃ T : ∀ t, H.Trace t, ∀ κ,
      (∃ t : S.Thread, t.1 = κ ∧ ∃ e, H.X.thOf e = some t) →
      ∀ u : S.Thread, u.1.val < κ.val → H.Present u ∧ (T u).path.count = (T u).seq.full.length := by
  have one (u : S.Thread) : ∃ T : H.Trace u,
      (∃ e i k, H.X.ev e = .own u (u,i) k .exit) →
        H.Present u ∧ T.path.count = T.seq.full.length := by
    by_cases h : ∃ e i k, H.X.ev e = .own u (u,i) k .exit
    · obtain ⟨_,_,_,he⟩ := h
      obtain ⟨T,full⟩ := H.terminal clean he
      exact ⟨T,fun _ => ⟨(H.exit_last he).1,full⟩⟩
    obtain ⟨T⟩ := H.trace u
    exact ⟨T,fun ex => (h ex).elim⟩
  choose T h using one
  refine ⟨T,?_⟩
  rintro κ ⟨t,rfl,_,ht⟩ u lt
  exact h u (H.preceded _ rfl ht u lt)

end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.ordered
