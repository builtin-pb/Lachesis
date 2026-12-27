import Kernels.GatedDelta.JournalOfNode

/-! # What is due at each record of a thread

The path of a thread that keeps to what is due gives this at every
record it reaches, and with it the number of the meeting it is at. -/

namespace Lachesis.GatedDelta
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

/-- The meetings ahead. -/
def Due.meets (s : Due) : Nat := s.beats.countP Beat.meets

namespace Action

theorem Keeps.meets {s s' : Due} {a : Action} (h : a.Keeps t s s') : s.meets = a.meets + s'.meets := by
  unfold Due.meets
  cases h with
  | quiet h => rw [h.2.1]; omega
  | fence => simp
  | @meet _ _ _ _ _ x h => rw [h.one]; cases x <;> first | exact h.shape.elim | exact (List.countP_cons_of_pos rfl).trans (Nat.add_comm ..)
  | init h => simp
  | start => exact (List.countP_cons_of_pos rfl).trans (Nat.add_comm ..)
  | wait => rw [Nat.zero_add]; exact List.countP_cons_of_neg Bool.false_ne_true
  | handle => simp [Tree.read]
  | arrive h _ _ last => rw [h.2.1]; rcases last with rfl | ⟨-, rfl⟩ <;> simp [Beat.meets]

theorem Does.good {a : Action} {m : Nat} {u : Told} {p : Pick} {r : Rec} (h : a.effect m u p r) (f : r.fails = false) (c : a.check u p) :
    a.Does m u r := ⟨p, h, .inl ⟨f, c⟩⟩

end Action

namespace Tree

theorem Keeps.along {e : Env Nat Loc} {m n : Nat} {q q' : Tree} {rs : List Rec} {ts : List (Option Item)}
    (p : (plan e).Path m q rs ts n q') : ∀ {s : Due}, Keeps t s q → ∃ S : Nat → Due, S 0 = s ∧ Keeps t (S rs.length) q' ∧
      n + (S rs.length).meets = m + s.meets ∧ ∀ i < rs.length, (ts[i]? = some none ∧ rs[i]? = some ⟨[], []⟩ ∧ S (i+1) = S i) ∨
        ∃ x, ts[i]? = some (some x) ∧ rs[i]? = some x.recd ∧ x.Good ∧ x.act.effect x.m x.told x.pick x.recd ∧
          x.act.Keeps t (S i) (S (i+1)) ∧ x.m + (S i).meets = m + s.meets := by
  induction p with
  | nil => exact fun h => ⟨fun _ => _, rfl, h, rfl, fun i hi => (Nat.not_lt_zero _ hi).elim⟩
  | skip h _ _ => exact h.elim
  | @does m q r tg l u rs ts n q' h _ ih =>
    intro s hs
    cases tg with
    | none =>
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨S, h0, hl, hm, hS⟩ := ih hs
      refine ⟨fun i => S (i-1), h0, hl, hm, fun i hi => ?_⟩
      cases i with
      | zero => exact .inl ⟨rfl, rfl, rfl⟩
      | succ i => exact hS i (Nat.lt_of_succ_lt_succ hi)
    | some x =>
      obtain ⟨a, next, rfl, ⟨rfl, rfl, rfl, he⟩, good, rfl, rfl⟩ := h
      cases hs with
      | @ask _ s' _ _ h sub =>
        obtain ⟨S, h0, hl, hm, hS⟩ := ih (sub _ _ good.2)
        have e := h.meets
        refine ⟨fun i => match i with | 0 => s | i+1 => S i, rfl, hl, by simp only [List.length_cons]; omega, fun i hi => ?_⟩
        cases i with
        | zero => exact .inr ⟨x, rfl, rfl, good, he, by simpa only [h0] using h, rfl⟩
        | succ i =>
          rcases hS i (Nat.lt_of_succ_lt_succ hi) with h | ⟨y, h1, h2, h3, h4, h5, h6⟩
          · exact .inl h
          · exact .inr ⟨y, h1, h2, h3, h4, h5, by change _ + (S i).meets = _; omega⟩

end Tree

namespace Paths
variable {P : Paths k d} {H : History k d} {bs : Nat → Nat → List Beat}

/-- What is due to each thread at each of its records, up to the first that the execution has not whole. -/
structure Ledger (h : ∀ t, P.Halt H t) (bs : Nat → Nat → List Beat) where
  due : Thread k → Nat → Due
  first : ∀ t, due t 0 = ⟨some (if wp t = 0 ∧ elected t then seeds else []), bs t.1 (wp t), false, false⟩
  over : ∀ t, (h t).last = .done → (due t (h t).pre.length).beats = []
  step : ∀ {t i r}, (H.runs t)[i]? = some r → i ≤ (h t).pre.length →
    (i < (h t).pre.length ∧ (h t).tags[i]? = some none ∧ r = ⟨[], []⟩ ∧ due t (i+1) = due t i) ∨
      ∃ x : Tree.Item, x.recd = r ∧ x.act.effect x.m x.told x.pick r ∧ x.act.Keeps t (due t i) (due t (i+1)) ∧
        x.m + (due t i).meets = (due t 0).meets ∧
        (i < (h t).pre.length ∧ (h t).tags[i]? = some (some x) ∧ x.Good ∨ i = (h t).pre.length ∧ ¬H.Here t i ∧ ∃ next, (h t).last = .ask x.act next)

theorem Halt.ledger (h : ∀ t, P.Halt H t)
    (kept : ∀ t : Thread k, (P.root t).Keeps t ⟨some (if wp t = 0 ∧ elected t then seeds else []), bs t.1 (wp t), false, false⟩) : Nonempty (Ledger h bs) := by
  classical
  have one : ∀ t : Thread k, ∃ S : Nat → Due, S 0 = ⟨some (if wp t = 0 ∧ elected t then seeds else []), bs t.1 (wp t), false, false⟩ ∧
      ((h t).last = .done → (S (h t).pre.length).beats = []) ∧
      ∀ {i r}, (H.runs t)[i]? = some r → i ≤ (h t).pre.length →
        (i < (h t).pre.length ∧ (h t).tags[i]? = some none ∧ r = ⟨[], []⟩ ∧ S (i+1) = S i) ∨
        ∃ x : Tree.Item, x.recd = r ∧ x.act.effect x.m x.told x.pick r ∧ x.act.Keeps t (S i) (S (i+1)) ∧
          x.m + (S i).meets = (S 0).meets ∧
          (i < (h t).pre.length ∧ (h t).tags[i]? = some (some x) ∧ x.Good ∨ i = (h t).pre.length ∧ ¬H.Here t i ∧ ∃ next, (h t).last = .ask x.act next) := by
    intro t
    obtain ⟨S, h0, hl, hm, hS⟩ := Tree.Keeps.along (h t).path (kept t)
    have front : ∀ {i r}, (H.runs t)[i]? = some r → i < (h t).pre.length → (h t).pre[i]? = some r := fun hr hi => by
      rwa [(h t).runs, List.getElem?_append_left hi] at hr
    rcases (h t).stop with ⟨no, -⟩ | ⟨r', rest, a, next, x, hp, hq, ⟨hx1, hx2, hx3, hx4⟩, out⟩
    · refine ⟨S, h0, fun e => by rw [e] at hl; cases hl; assumption, fun {i r} hr hi => ?_⟩
      have lt : i < (h t).pre.length := by
        have := (List.getElem?_eq_some_iff.1 hr).1
        rwa [(h t).runs, no, List.append_nil] at this
      rcases hS i lt with ⟨h1, h2, h3⟩ | ⟨x, h1, h2, h3, h4, h5, h6⟩
      · exact .inl ⟨lt, h1, Option.some.inj ((front hr lt).symm.trans h2), h3⟩
      · obtain rfl := Option.some.inj ((front hr lt).symm.trans h2)
        exact .inr ⟨x, rfl, h4, h5, by rw [h6, h0, Nat.zero_add], .inl ⟨lt, h1, h3⟩⟩
    · rw [hq] at hl
      cases hl with
      | @ask _ s' _ _ hk sub =>
      refine ⟨fun i => if i ≤ (h t).pre.length then S i else s', by simpa using h0, fun e => (nomatch hq.symm.trans e), fun {i r} hr hi => ?_⟩
      simp only [hi, Nat.zero_le, ite_true]
      rcases Nat.lt_or_eq_of_le hi with lt | rfl
      · simp only [Nat.succ_le_of_lt lt, ite_true]
        rcases hS i lt with ⟨h1, h2, h3⟩ | ⟨x, h1, h2, h3, h4, h5, h6⟩
        · exact .inl ⟨lt, h1, Option.some.inj ((front hr lt).symm.trans h2), h3⟩
        · obtain rfl := Option.some.inj ((front hr lt).symm.trans h2)
          exact .inr ⟨x, rfl, h4, h5, by rw [h6, h0, Nat.zero_add], .inl ⟨lt, h1, h3⟩⟩
      · have er : r = r' := by
          rw [(h t).runs, hp, List.getElem?_append_right le_rfl, Nat.sub_self] at hr
          exact (Option.some.inj hr).symm
        subst er
        rw [ite_eq_right (Nat.not_succ_le_self _)]
        exact .inr ⟨x, hx3, by rw [hx1, hx2]; exact hx4, by rw [hx2]; exact hk, by rw [hx1, hm, h0, Nat.zero_add], .inr ⟨rfl, out, next, by rw [hq, hx2]⟩⟩
  choose S h0 hl hS using one
  exact ⟨⟨S, h0, hl, fun hr hi => hS _ hr hi⟩⟩

end Paths
end Lachesis.GatedDelta
