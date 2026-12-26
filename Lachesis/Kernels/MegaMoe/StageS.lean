import Kernels.MegaMoe.StageE

/-! # The stages' words keep their ring's rules -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

theorem cntL_nth {L : List Nat} {st : Nat → State} {n : Nat} : ∀ {i}, n < cntL L st i → ∃ j < i, (st j).pc ∈ L ∧ cntL L st j = n
  | 0, h => by cases h
  | i + 1, h => by
    by_cases h1 : n < cntL L st i
    · obtain ⟨j, h2, h3⟩ := cntL_nth h1; exact ⟨j, by omega, h3⟩
    · obtain ⟨j, h2, h3, h4⟩ := cntL_last (n := n) (show cntL L st (i + 1) = n + 1 by simp only [cntL] at h ⊢; split at h <;> rename_i hc <;> simp only [hc, ite_true, ite_false] <;> omega)
      exact ⟨j, h2, h3, h4⟩

theorem waits_in {w r : Nat} (hw : 4 ≤ w ∧ w ≤ 6) (hr : r < 2) : ∀ p ∈ stLs w r, ∃ o sc, (p, decide (w = 6), o, sc) ∈ waitL ∧ (p < 5873 → o = .acquire) :=
  of_loops (P := fun w r => ∀ p ∈ stLs w r, ∃ o sc, (p, decide (w = 6), o, sc) ∈ waitL ∧ (p < 5873 → o = .acquire)) (by
    have key : ∀ x ∈ waitL, x.1 < 5873 → x.2.2.1 = .acquire := by decide
    have ex : ∀ (l : List Nat) (b : Bool), (l.all fun p => waitL.any fun x => Nat.beq x.1 p && x.2.1 == b) = true → ∀ p ∈ l, ∃ o sc, (p, b, o, sc) ∈ waitL ∧ (p < 5873 → o = .acquire) := fun l b h p hp => by
      obtain ⟨⟨p', b', o, sc⟩, h1, h2⟩ := List.any_eq_true.1 (List.all_eq_true.1 h p hp)
      simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact ⟨o, sc, h1, fun h => key _ h1 h⟩
    exact ⟨ex _ _ (by decide), ex _ _ (by decide), ex _ _ (by decide), ex _ _ (by decide), ex _ _ (by decide), ex _ _ (by decide)⟩) hw hr

namespace World

theorem wait_full {c s m : Nat} {q : W.E} : (stageP W).wait ⟨true, c, s⟩ m q ↔ s < 5 ∧ ∃ (t : Thread k) (i g : Nat) (o : Rd) (sc : Scope) (v : Val), i < (W.runs t).length ∧ t.1.val = c ∧ W.pc t i ∈ stLs (wp t) (rk t) ∧ stp W t i = g ∧ g % 5 = s ∧
    (wp t = 6 ∧ m = g / 5 + 1) ∧ W.H.ev q = .own t (t, i) 1 (.acc ⟨mb c (205664 + 8 * s), .read (.strong o sc) (.wait (.parity (m % 2 == 0))) v⟩) := by
  simp only [stageP, SW.off, ite_true]
theorem wait_empty {c s m : Nat} {q : W.E} : (stageP W).wait ⟨false, c, s⟩ m q ↔ s < 5 ∧ ∃ (t : Thread k) (i g : Nat) (o : Rd) (sc : Scope) (v : Val), i < (W.runs t).length ∧ t.1.val = c ∧ W.pc t i ∈ stLs (wp t) (rk t) ∧ stp W t i = g ∧ g % 5 = s ∧
    ((wp t = 4 ∨ wp t = 5) ∧ m = g / 5) ∧ W.H.ev q = .own t (t, i) 1 (.acc ⟨mb c (205704 + 8 * s), .read (.strong o sc) (.wait (.parity (m % 2 == 0))) v⟩) := by
  simp only [stageP, SW.off, Bool.false_eq_true, ite_false]

/-- The lap that a warp's wait for step `g` is for: the matrix unit and the relay wait for a full stage. -/
def lapW (w g : Nat) : Nat := if w = 6 then g / 5 + 1 else g / 5

/-- **A lane's `n`-th wait for a stage**, for a lane that has come to more. -/
theorem stage_there (TN : Totals W N) {t : Thread k} {i j n : Nat} {e : W.E} {y : Ev Loc} (hw : 4 ≤ wp t ∧ wp t ≤ 6) (he : W.H.ev e = .own t (t, i) j y) (hn : n < stp W t i) :
    ∃ (jq : Nat) (q : W.E) (o : Rd) (sc : Scope) (v : Val), jq < i ∧ W.pc t jq ∈ stLs (wp t) (rk t) ∧ stp W t jq = n ∧ (W.pc t jq < 5873 → o = .acquire) ∧
      W.H.ev q = .own t (t, jq) 1 (.acc ⟨mb t.1 (SW.off ⟨decide (wp t = 6), t.1, n % 5⟩), .read (.strong o sc) (.wait (.parity (lapW (wp t) n % 2 == 0))) v⟩) ∧ (stageP W).wait ⟨decide (wp t = 6), t.1, n % 5⟩ (lapW (wp t) n) q := by
  have hil : i < (W.runs t).length := by obtain ⟨i', n, rc, h1, h2, -⟩ := own_pos he; cases h1; exact (List.getElem?_eq_some_iff.1 h2).1
  have hp : W.Past t i := past_of he
  obtain ⟨jq, h1, h2, h3⟩ := cntL_nth hn
  have h2 : W.pc t jq ∈ stLs (wp t) (rk t) := h2
  have h3 : stp W t jq = n := h3
  have hjl : jq < (W.runs t).length := by omega
  have hr := List.getElem?_eq_getElem hjl
  obtain ⟨o, sc, h4, h5⟩ := waits_in hw (rk_lt t) _ h2
  obtain ⟨-, u0, u1, h6⟩ := stage_wait h4 hjl (hp.mono h1.le) rfl hr (valid_done TN hjl (hp jq h1))
  rw [h3] at h6
  have e1 : (n / 5 + if decide (wp t = 6) = true then 1 else 0) = lapW (wp t) n := by unfold lapW; split <;> simp_all
  have e2 : (if decide (wp t = 6) = true then 205664 else 205704) + 8 * (n % 5) = SW.off ⟨decide (wp t = 6), t.1, n % 5⟩ := rfl
  rw [e1, e2] at h6
  obtain ⟨q, hq⟩ := hp jq h1 ((own_of hr).2 (by rw [h6]; rfl) : ownAt W.runs t jq 1 0 = some _)
  refine ⟨jq, q, o, sc, u1, h1, h2, h3, h5, hq, ?_⟩
  have hs : n % 5 < 5 := Nat.mod_lt _ (by decide)
  by_cases h : wp t = 6
  · have ed : decide (wp t = 6) = true := decide_eq_true h
    rw [ed] at hq ⊢
    exact wait_full.2 ⟨hs, t, jq, n, o, sc, u1, hjl, rfl, h2, h3, rfl, ⟨h, by simp [lapW, h]⟩, hq⟩
  · have ed : decide (wp t = 6) = false := decide_eq_false h
    rw [ed] at hq ⊢
    exact wait_empty.2 ⟨hs, t, jq, n, o, sc, u1, hjl, rfl, h2, h3, rfl, ⟨by omega, by simp [lapW, h]⟩, hq⟩

/-- A wait holds the updates of later records. -/
theorem hit_held {q a i0 : W.E} {t : Thread k} {i jq jw c o : Nat} {u : Upd} {l : List Loc} {sm : Strength Rd} {cd : Cond} {v : Val} (hq : W.H.ev q = .own t (t, jq) jw (.acc ⟨l, .read sm (.wait cd) v⟩)) (h : Hit W t i c o u a i0) (hlt : jq < i) (hv : ∃ n, (∃ x, W.H.ev i0 = .own t (t, i) n (.issue x)) ∨ a = i0) : W.H.Before q a := by
  obtain ⟨j, y, hroot⟩ := h.root
  rcases h.upd with ⟨rfl, sm', w', v', h6, -⟩ | ⟨v', h6⟩
  · exact holds_ hq h6 hlt (.inl ⟨rfl, _, _, _, _, _, rfl⟩)
  · obtain ⟨n, ⟨x, hx⟩ | rfl⟩ := hv
    · exact holds_ hq hx hlt (.inr ⟨by simp [Exec.issueOf, h6], _, rfl⟩)
    · rw [hroot] at h6; cases h6

/-- The records at a stage's words: one access, or issues with one unit's access at each word. -/
def OneAt (rc : Rec) (c o : Nat) : Prop := (∃ x, rc = ⟨[[.acc x]], []⟩) ∨
  (∀ st ∈ rc.own, ∀ e ∈ st, ∃ x, e = .issue x) ∧ ∀ {n j n' j' : Nat} {a a' : Access Loc Nat .unit}, (rc.unit[n]?).bind (·[j]?) = some a → (rc.unit[n']?).bind (·[j']?) = some a' → a.fp = mb c o → a'.fp = mb c o → a.op.writes = true → a'.op.writes = true → n = n' ∧ j = j'

theorem hit_same {t : Thread k} {i c o : Nat} {u u' : Upd} {a a' i0 i0' : W.E} (h : Hit W t i c o u a i0) (h' : Hit W t i c o u' a' i0') {rc : Rec} (hr : (W.runs t)[i]? = some rc) (one : OneAt rc c o) : a = a' := by
  rcases one with ⟨x, hrc⟩ | ⟨hiss, key⟩
  · have ev : ∀ {a i0 : W.E} {u : Upd}, Hit W t i c o u a i0 → ∃ y, W.H.ev a = .own t (t, i) 0 (.acc y) := fun {a i0 u} h => by
      rcases h.upd with ⟨-, sm, w', v, h6, -⟩ | ⟨v, h6⟩
      · exact ⟨_, h6⟩
      · obtain ⟨-, h7, -⟩ := hit_issue h (e0 := i0) (by simp [Exec.issueOf, h6]) hr
        rw [hrc] at h7; exact absurd rfl h7
    obtain ⟨y, h1⟩ := ev h
    obtain ⟨y', h2⟩ := ev h'
    exact own_one hr (by rw [hrc]; rfl) h1 h2
  · have ev : ∀ {a i0 : W.E} {u : Upd}, Hit W t i c o u a i0 → ∃ v x, W.H.ev a = .unit i0 (.signal (mb c o) u v) ∧ W.H.ev i0 = .own t (t, i) 0 x := fun {a i0 u} h => by
      rcases h.upd with ⟨-, sm, w', v, h6, -⟩ | ⟨v, h6⟩
      · exfalso
        obtain ⟨i', n, rc', h1, h2, h3⟩ := own_pos h6
        cases h1
        obtain rfl := Option.some.inj (hr.symm.trans h2)
        obtain ⟨st, h4, h5⟩ := Option.bind_eq_some_iff.1 h3
        obtain ⟨x, hx⟩ := hiss st (List.mem_of_getElem? h4) _ (List.mem_of_getElem? h5)
        cases hx
      · obtain ⟨-, -, -, n, y, h7, -⟩ := hit_issue h (e0 := i0) (by simp [Exec.issueOf, h6]) hr
        exact ⟨v, y, h6, h7⟩
    obtain ⟨v, x, h1, h2⟩ := ev h
    obtain ⟨v', x', h1', h2'⟩ := ev h'
    refine unit_one h1 h1' h2 h2' hr fun g1 g2 f1 f2 f3 f4 => key g1 g2 f1 f2 (f3.trans rfl) (f4.trans rfl)

theorem hit_shape {t : Thread k} {i c o : Nat} {u : Upd} {a i0 : W.E} (h : Hit W t i c o u a i0) {rc : Rec} (hr : (W.runs t)[i]? = some rc) (one : OneAt rc c o) : ∃ n, (∃ x, W.H.ev i0 = .own t (t, i) n (.issue x)) ∨ a = i0 := by
  rcases h.upd with ⟨rfl, -⟩ | ⟨v, h6⟩
  · exact ⟨0, .inr rfl⟩
  · obtain ⟨-, h7, -, n, y, h8, h9⟩ := hit_issue h (e0 := i0) (by simp [Exec.issueOf, h6]) hr
    rcases one with ⟨x, hrc⟩ | ⟨hiss, -⟩
    · rw [hrc] at h7; exact absurd rfl h7
    · obtain ⟨st, h4, h5⟩ := Option.bind_eq_some_iff.1 h9
      obtain ⟨x, rfl⟩ := hiss st (List.mem_of_getElem? h4) _ (List.mem_of_getElem? h5)
      exact ⟨0, .inl ⟨x, h8⟩⟩

theorem one_full (TN : Totals W N) {j g : Nat} {t : Thread k} {i : Nat} (hx : (W.pc t i, j) ∈ fullL) (hi : i < (W.runs t).length) (hp : W.Past t i) (hg : stp W t i = g + 1) {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1))) {c : Nat} : OneAt rc c (205664 + 8 * (g % 5)) := by
  rcases full_rec TN hx hi hp rfl hg hr hv with ⟨sem, u, -, hrc⟩ | ⟨-, a1, a2, rest, u, hrc, q1, q2, q3, q4⟩
  · exact .inl ⟨_, hrc⟩
  · refine .inr ⟨by rw [hrc]; intro st hst e he; rw [List.mem_singleton.1 hst] at he; exact ⟨_, List.mem_singleton.1 he⟩, ?_⟩
    have key : ∀ {n j : Nat} {a : Access Loc Nat .unit}, (rc.unit[n]?).bind (·[j]?) = some a → a.fp = mb c (205664 + 8 * (g % 5)) → a.op.writes = true → n = 0 ∧ j = 2 := fun {n j a} h1 h2 h3 => by
      have h0 : sm c (205664 + 8 * (g % 5)) ∈ a.fp := by rw [h2]; exact mem_mb.2 ⟨rfl, le_rfl, by omega⟩
      rw [hrc] at h1
      match n, h1 with
      | n + 1, h1 => simp at h1
      | 0, h1 =>
        refine ⟨rfl, ?_⟩
        simp only [List.getElem?_cons_zero, Option.bind_some] at h1
        match j, h1 with
        | 0, h1 => cases h1; rw [q1] at h3; cases h3
        | 1, h1 => cases h1; exact absurd h0 (q4 _ (.inl rfl) _ _ (by omega) (by omega))
        | 2, _ => rfl
        | j + 3, h1 =>
          have : a ∈ rest := List.mem_of_getElem? (i := j) (by simpa using h1)
          exact absurd h0 (q4 _ (.inr this) _ _ (by omega) (by omega))
    intro n j n' j' a a' h1 h2 h3 h4 h5 h6
    obtain ⟨rfl, rfl⟩ := key h1 h3 h5
    obtain ⟨rfl, rfl⟩ := key h2 h4 h6
    exact ⟨rfl, rfl⟩

/-- The matrix unit's signals are one at each block's word. -/
theorem one_signal2 {rc : Rec} {l o c : Nat} {u0 u1 : Val} (hrc : rc = ⟨[[.issue .commit, .issue .commit]], [[.signal (mb (l + 0) o) (.mb 1 0) u0], [.signal (mb (l + 1) o) (.mb 1 0) u1]]⟩) : OneAt rc c o := by
  refine .inr ⟨by rw [hrc]; intro st hst e he; rw [List.mem_singleton.1 hst] at he; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at he; exact ⟨_, he⟩, ?_⟩
  have key : ∀ {n j : Nat} {a : Access Loc Nat .unit}, (rc.unit[n]?).bind (·[j]?) = some a → a.fp = mb c o → c = l + n ∧ j = 0 := fun {n j a} h1 h2 => by
    rw [hrc] at h1
    match n, j, h1 with
    | 0, 0, h1 => cases h1; exact ⟨(mb_inj h2).1.symm, rfl⟩
    | 1, 0, h1 => cases h1; exact ⟨(mb_inj h2).1.symm, rfl⟩
    | 0, j + 1, h1 => simp at h1
    | 1, j + 1, h1 => simp at h1
    | n + 2, _, h1 => simp at h1
  intro n j n' j' a a' h1 h2 h3 h4 _ _
  have k1 := key h1 h3
  have k2 := key h2 h4
  omega

theorem one_empty {j : Nat} {t : Thread k} {i : Nat} (hx : (W.pc t i, j) ∈ emptyL) (hi : i < (W.runs t).length) (hp : W.Past t i) {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1))) {c g : Nat} (hg : stp W t i = g + 1) : OneAt rc c (205704 + 8 * (g % 5)) := by
  obtain ⟨h24, hpl, hw6, hrk, hkind⟩ := empty_role hx hi hp rfl
  rcases hkind with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
  · obtain ⟨-, a0, h3, h4⟩ := place_at hpl hi hp rfl
    simp only [Bool.false_eq_true, ite_false] at h4
    obtain ⟨u0, u1, hrc⟩ := signals (p := W.pc t i) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) hi hp rfl hr hv h3 h4 (by unfold smBytes; omega) (by omega)
    rw [show (stp W t i + 4) % 5 = g % 5 by omega] at hrc
    exact one_signal2 hrc
  · obtain ⟨sem, sp, y', a', tx, vt, u, h5, h6, h7, h8⟩ := stage_arr (List.mem_cons_of_mem _ hk) hi hp rfl hr hv
    exact .inl ⟨_, h8⟩

/-- The updates of both kinds of words, their kinds numbered through. -/
def _root_.Lachesis.MegaMoe.actL : List (Nat × Nat) := fullL ++ emptyL.map fun x => (x.1, x.2 + 7)
theorem _root_.Lachesis.MegaMoe.elects_at : (actL.all fun (p, j) => electL.any fun (p', _) => Nat.beq p' p) = true ∧
    (actL.all fun (p, j) => actL.all fun (p', j') => !Nat.beq j j' || electL.all fun (q, K) => electL.all fun (q', K') => !(Nat.beq q p && Nat.beq q' p' && Nat.beq K K') || Nat.beq p p') = true := by decide +kernel
/-- **An update of one kind in one step is one record's.** -/
theorem act_one {j p p' : Nat} (hx : (p, j) ∈ actL) (hx' : (p', j) ∈ actL) {t u : Thread k} (hm : Mate t u) {i i' : Nat} (hi : i < (W.runs t).length) (hi' : i' < (W.runs u).length) (hp : W.Past t i) (hp' : W.Past u i') (hpc : W.pc t i = p) (hpc' : W.pc u i' = p') (h : stp W t i = stp W u i') : t = u ∧ i = i' := by
  obtain ⟨⟨q, K⟩, h1, h2⟩ := List.any_eq_true.1 (List.all_eq_true.1 elects_at.1 _ hx)
  obtain ⟨⟨q', K'⟩, h1', h2'⟩ := List.any_eq_true.1 (List.all_eq_true.1 elects_at.1 _ hx')
  simp only [Nat.beq_eq] at h2 h2'
  subst h2 h2'
  obtain ⟨rfl, rfl, h3⟩ := solo hm h1 h1' hi hi' hp hp' hpc hpc' h
  have h4 := List.all_eq_true.1 (List.all_eq_true.1 elects_at.2 _ hx) _ hx'
  simp only [Nat.beq_refl, Bool.not_true, Bool.false_or] at h4
  have h5 := List.all_eq_true.1 (List.all_eq_true.1 h4 _ h1) _ h1'
  simp only [Nat.beq_refl, Bool.and_self, Bool.not_true, Bool.false_or, Nat.beq_eq] at h5
  subst h5
  refine ⟨rfl, ?_⟩
  have key : ∀ {i q}, i < (W.runs t).length → W.Past t i → W.pc t i = q → (q, K) ∈ electL → q - K ≤ i ∧ K < q := fun {i q} g1 g2 g3 g4 => by
    have h := List.all_eq_true.1 elects_ok _ g4
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h
    exact ⟨(sole g1 g3 (W.clean g2) h.1.1.1.1).2.1, h.1.1.2⟩
  have := key hi hp hpc h1; have := key hi' hp' hpc' h1'
  omega
end World
end Lachesis.MegaMoe
