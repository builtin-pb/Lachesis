import Kernels.MegaMoeEightGpus.StageR
import Kernels.MegaMoeEightGpus.Waits

/-! # The stages' words keep their ring's rules -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem cntL_nth {L : List Nat} {st : Nat → State} {n : Nat} : ∀ {i}, n < cntL L st i → ∃ j < i, (st j).pc ∈ L ∧ cntL L st j = n
  | 0, h => by cases h
  | i + 1, h => by
    by_cases h1 : n < cntL L st i
    · obtain ⟨j, h2, h3⟩ := cntL_nth h1; exact ⟨j, by omega, h3⟩
    · obtain ⟨j, h2, h3, h4⟩ := cntL_last (n := n) (show cntL L st (i + 1) = n + 1 by simp only [cntL] at h ⊢; split at h <;> rename_i hc <;> simp only [hc, ite_true, ite_false] <;> omega)
      exact ⟨j, h2, h3, h4⟩

theorem waits_in {w r : Nat} (hw : 4 ≤ w ∧ w ≤ 6) (hr : r < 2) : ∀ p ∈ stLs w r, ∃ o sc, (p, decide (w = 6), o, sc) ∈ waitL ∧ (1288 ≤ p → o = .acquire) :=
  of_loops (P := fun w r => ∀ p ∈ stLs w r, ∃ o sc, (p, decide (w = 6), o, sc) ∈ waitL ∧ (1288 ≤ p → o = .acquire)) (by
    have key : ∀ x ∈ waitL, 1288 ≤ x.1 → x.2.2.1 = .acquire := by decide
    have ex : ∀ (l : List Nat) (b : Bool), (l.all fun p => waitL.any fun x => Nat.beq x.1 p && x.2.1 == b) = true → ∀ p ∈ l, ∃ o sc, (p, b, o, sc) ∈ waitL ∧ (1288 ≤ p → o = .acquire) := fun l b h p hp => by
      obtain ⟨⟨p', b', o, sc⟩, h1, h2⟩ := List.any_eq_true.1 (List.all_eq_true.1 h p hp)
      simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact ⟨o, sc, h1, fun h => key _ h1 h⟩
    exact ⟨ex _ _ (by decide), ex _ _ (by decide), ex _ _ (by decide), ex _ _ (by decide), ex _ _ (by decide), ex _ _ (by decide)⟩) hw hr

namespace World

theorem wait_full {c s m : Nat} {q : W.E} : (stageP W).wait ⟨true, c, s⟩ m q ↔ s < 6 ∧ ∃ (t : Thread k) (i g : Nat) (o : Rd) (sc : Scope) (v : Val), i < (W.runs t).length ∧ t.1.val = c ∧ W.pc t i ∈ stLs (wp t) (rk t) ∧ stp W t i = g ∧ g % 6 = s ∧
    (wp t = 6 ∧ m = g / 6 + 1) ∧ W.H.ev q = .own t (t, i) 1 (.acc ⟨mb k c (229472 + 8 * s), .read (.strong o sc) (.wait (.parity (m % 2 == 0))) v⟩) := by
  simp only [stageP, SW.off, ite_true]
theorem wait_empty {c s m : Nat} {q : W.E} : (stageP W).wait ⟨false, c, s⟩ m q ↔ s < 6 ∧ ∃ (t : Thread k) (i g : Nat) (o : Rd) (sc : Scope) (v : Val), i < (W.runs t).length ∧ t.1.val = c ∧ W.pc t i ∈ stLs (wp t) (rk t) ∧ stp W t i = g ∧ g % 6 = s ∧
    ((wp t = 4 ∨ wp t = 5) ∧ m = g / 6) ∧ W.H.ev q = .own t (t, i) 1 (.acc ⟨mb k c (229520 + 8 * s), .read (.strong o sc) (.wait (.parity (m % 2 == 0))) v⟩) := by
  simp only [stageP, SW.off, Bool.false_eq_true, ite_false]

/-- The lap that a warp's wait for step `g` is for: the matrix unit and the relay wait for a full stage. -/
def lapW (w g : Nat) : Nat := if w = 6 then g / 6 + 1 else g / 6

/-- **A lane's `n`-th wait for a stage**, for a lane that has come to more. -/
theorem stage_there (TN : Sums W) {t : Thread k} {i j n : Nat} {e : W.E} {y : Ev Loc} (hw : 4 ≤ wp t ∧ wp t ≤ 6) (he : W.H.ev e = .own t (t, i) j y) (hn : n < stp W t i) :
    ∃ (jq : Nat) (q : W.E) (o : Rd) (sc : Scope) (v : Val), jq < i ∧ W.pc t jq ∈ stLs (wp t) (rk t) ∧ stp W t jq = n ∧ (1288 ≤ W.pc t jq → o = .acquire) ∧
      W.H.ev q = .own t (t, jq) 1 (.acc ⟨mb k t.1 (SW.off ⟨decide (wp t = 6), t.1, n % 6⟩), .read (.strong o sc) (.wait (.parity (lapW (wp t) n % 2 == 0))) v⟩) ∧ (stageP W).wait ⟨decide (wp t = 6), t.1, n % 6⟩ (lapW (wp t) n) q := by
  have hil : i < (W.runs t).length := by obtain ⟨i', n, rc, h1, h2, -⟩ := own_pos he; cases h1; exact (List.getElem?_eq_some_iff.1 h2).1
  have hp : W.Past t i := past_of he
  obtain ⟨jq, h1, h2, h3⟩ := cntL_nth hn
  have h2 : W.pc t jq ∈ stLs (wp t) (rk t) := h2
  have h3 : stp W t jq = n := h3
  have hjl : jq < (W.runs t).length := by omega
  have hr := List.getElem?_eq_getElem hjl
  obtain ⟨o, sc, h4, h5⟩ := waits_in hw (rk_lt t) _ h2
  obtain ⟨-, u0, u1, h6⟩ := stage_wait h4 hjl (hp.mono h1.le) rfl hr (wait_steps h4 hjl (hp.mono h1.le) rfl)
  rw [h3] at h6
  have e1 : (n / 6 + if decide (wp t = 6) = true then 1 else 0) = lapW (wp t) n := by unfold lapW; split <;> simp_all
  have e2 : (if decide (wp t = 6) = true then 229472 else 229520) + 8 * (n % 6) = SW.off ⟨decide (wp t = 6), t.1, n % 6⟩ := rfl
  rw [e1, e2] at h6
  obtain ⟨q, hq⟩ := hp jq h1 ((own_of hr).2 (by rw [h6]; rfl) : ownAt W.X.all t jq 1 0 = some _)
  refine ⟨jq, q, o, sc, u1, h1, h2, h3, h5, hq, ?_⟩
  have hs : n % 6 < 6 := Nat.mod_lt _ (by decide)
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
def OneAt (k : Job) (rc : Rec) (c o : Nat) : Prop := (∃ x, rc = ⟨[[.acc x]], []⟩) ∨
  (∀ st ∈ rc.own, ∀ e ∈ st, ∃ x, e = .issue x) ∧ ∀ {n j n' j' : Nat} {a a' : Access Loc Nat .unit}, (rc.unit[n]?).bind (·[j]?) = some a → (rc.unit[n']?).bind (·[j']?) = some a' → a.fp = mb k c o → a'.fp = mb k c o → a.op.writes = true → a'.op.writes = true → n = n' ∧ j = j'

theorem hit_same {t : Thread k} {i c o : Nat} {u u' : Upd} {a a' i0 i0' : W.E} (h : Hit W t i c o u a i0) (h' : Hit W t i c o u' a' i0') {rc : Rec} (hr : (W.runs t)[i]? = some rc) (one : OneAt k rc c o) : a = a' := by
  rcases one with ⟨x, hrc⟩ | ⟨hiss, key⟩
  · have ev : ∀ {a i0 : W.E} {u : Upd}, Hit W t i c o u a i0 → ∃ y, W.H.ev a = .own t (t, i) 0 (.acc y) := fun {a i0 u} h => by
      rcases h.upd with ⟨-, sm, w', v, h6, -⟩ | ⟨v, h6⟩
      · exact ⟨_, h6⟩
      · obtain ⟨-, h7, -⟩ := hit_issue h (e0 := i0) (by simp [Exec.issueOf, h6]) hr
        rw [hrc] at h7; exact absurd rfl h7
    obtain ⟨y, h1⟩ := ev h
    obtain ⟨y', h2⟩ := ev h'
    exact own_one hr (by rw [hrc]; rfl) h1 h2
  · have ev : ∀ {a i0 : W.E} {u : Upd}, Hit W t i c o u a i0 → ∃ v x, W.H.ev a = .unit i0 (.signal (mb k c o) u v) ∧ W.H.ev i0 = .own t (t, i) 0 x := fun {a i0 u} h => by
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

theorem hit_shape {t : Thread k} {i c o : Nat} {u : Upd} {a i0 : W.E} (h : Hit W t i c o u a i0) {rc : Rec} (hr : (W.runs t)[i]? = some rc) (one : OneAt k rc c o) : ∃ n, (∃ x, W.H.ev i0 = .own t (t, i) n (.issue x)) ∨ a = i0 := by
  rcases h.upd with ⟨rfl, -⟩ | ⟨v, h6⟩
  · exact ⟨0, .inr rfl⟩
  · obtain ⟨-, h7, -, n, y, h8, h9⟩ := hit_issue h (e0 := i0) (by simp [Exec.issueOf, h6]) hr
    rcases one with ⟨x, hrc⟩ | ⟨hiss, -⟩
    · rw [hrc] at h7; exact absurd rfl h7
    · obtain ⟨st, h4, h5⟩ := Option.bind_eq_some_iff.1 h9
      obtain ⟨x, rfl⟩ := hiss st (List.mem_of_getElem? h4) _ (List.mem_of_getElem? h5)
      exact ⟨0, .inl ⟨x, h8⟩⟩

theorem one_full (TN : Sums W) {j g : Nat} {t : Thread k} {i : Nat} (hx : (W.pc t i, j) ∈ fullL) (hi : i < (W.runs t).length) (hp : W.Past t i) (hg : stp W t i = g + 1) {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1))) {c : Nat} : OneAt k rc c (229472 + 8 * (g % 6)) := by
  rcases full_rec TN hx hi hp rfl hg hr hv with ⟨sem, u, -, hrc⟩ | ⟨-, a1, a2, rest, u, hrc, q1, q2, q3, q4⟩
  · exact .inl ⟨_, hrc⟩
  · refine .inr ⟨by rw [hrc]; intro st hst e he; rw [List.mem_singleton.1 hst] at he; exact ⟨_, List.mem_singleton.1 he⟩, ?_⟩
    have key : ∀ {n j : Nat} {a : Access Loc Nat .unit}, (rc.unit[n]?).bind (·[j]?) = some a → a.fp = mb k c (229472 + 8 * (g % 6)) → a.op.writes = true → n = 0 ∧ j = 2 := fun {n j a} h1 h2 h3 => by
      have h0 : sm k c (229472 + 8 * (g % 6)) ∈ a.fp := by rw [h2]; exact mem_mb.2 ⟨rfl, le_rfl, by omega⟩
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
theorem one_signal2 {rc : Rec} {l o c : Nat} {u0 u1 : Val} (hrc : rc = ⟨[[.issue .commit, .issue .commit]], [[.signal (mb k (l + 0) o) (.mb 1 0) u0], [.signal (mb k (l + 1) o) (.mb 1 0) u1]]⟩) : OneAt k rc c o := by
  refine .inr ⟨by rw [hrc]; intro st hst e he; rw [List.mem_singleton.1 hst] at he; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at he; exact ⟨_, he⟩, ?_⟩
  have key : ∀ {n j : Nat} {a : Access Loc Nat .unit}, (rc.unit[n]?).bind (·[j]?) = some a → a.fp = mb k c o → c = l + n ∧ j = 0 := fun {n j a} h1 h2 => by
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

theorem one_empty {j : Nat} {t : Thread k} {i : Nat} (hx : (W.pc t i, j) ∈ emptyL) (hi : i < (W.runs t).length) (hp : W.Past t i) {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1))) {c g : Nat} (hg : stp W t i = g + 1) : OneAt k rc c (229520 + 8 * (g % 6)) := by
  obtain ⟨h24, hpl, hw6, hrk, hkind⟩ := empty_role hx hi hp rfl
  rcases hkind with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
  · obtain ⟨-, a0, h3, h4⟩ := place_at hpl hi hp rfl
    simp only [Bool.false_eq_true, ite_false] at h4
    obtain ⟨u0, u1, hrc⟩ := signals (p := W.pc t i) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) hi hp rfl hr hv h3 h4 (by unfold smBytes; omega) (by omega)
    rw [show (stp W t i + 5) % 6 = g % 6 by omega] at hrc
    exact one_signal2 hrc
  · obtain ⟨sem, sp, y', a', tx, vt, u, h5, h6, h7, h8⟩ := stage_arr (List.mem_cons_of_mem _ hk) hi hp rfl hr hv
    exact .inl ⟨_, h8⟩

/-- The updates of both kinds of words, their kinds numbered through. -/
def _root_.Lachesis.MegaMoeEightGpus.actL : List (Nat × Nat) := fullL ++ emptyL.map fun x => (x.1, x.2 + 7)
/-- The lines that elect the lane of such a line, and a line behind the branch that sends the others away, from which alone a thread comes: the line itself, or the one before its block. -/
def _root_.Lachesis.MegaMoeEightGpus.electL : List (Nat × Nat × Nat) := ([(1413, 1399), (1417, 1399), (1418, 1399), (1731, 1715), (1736, 1715), (1738, 1715), (1791, 1774), (1796, 1774), (1798, 1774), (1852, 1835), (1857, 1835), (1859, 1835),
  (1913, 1896), (1918, 1896), (1920, 1896), (2531, 2523), (2533, 2523), (2558, 2550), (2560, 2550), (2585, 2577), (2587, 2577), (2612, 2604), (2614, 2604), (2255, 2248), (2352, 2345), (2364, 2358), (1442, 1432)].map fun (p, K) => (p, K, p)) ++
  [(1749, 1715, 1720), (1754, 1715, 1720), (1756, 1715, 1720), (1810, 1774, 1779), (1815, 1774, 1779), (1817, 1774, 1779), (1871, 1835, 1840), (1876, 1835, 1840), (1878, 1835, 1840), (1932, 1896, 1901), (1937, 1896, 1901), (1939, 1896, 1901)]
theorem _root_.Lachesis.MegaMoeEightGpus.elects_ok : (electL.all fun (p, K, q) => soleOk K q && Nat.blt p tlen && (Nat.beq p q || (Nat.blt 0 (headOf p) && decide (predT (headOf p) = [q])))) = true ∧ (actL.all fun (p, _) => electL.any fun x => Nat.beq x.1 p) = true := by decide +kernel
theorem sole_at {t : Thread k} {i p K q : Nat} (hx : (p, K, q) ∈ electL) (hi : i < (W.runs t).length) (hpc : W.pc t i = p) : soleOk K q = true ∧ ∃ j ≤ i, W.pc t j = q := by
  have h := List.all_eq_true.1 elects_ok.1 _ hx
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, blt_dec, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, ?_⟩
  rcases h3 with rfl | ⟨h3, h4⟩
  · exact ⟨i, le_rfl, hpc⟩
  · have hle := headOf_le p
    obtain ⟨k1, k2⟩ := (W.way t).stretch hi.le hpc (by unfold tlen at h2; unfold len; omega)
    have k3 : W.pc t (i - (p - headOf p)) = headOf p := by have := k2 _ le_rfl; change (W.st t _).pc = _; rw [this]; omega
    obtain ⟨m, hm⟩ : ∃ m, i - (p - headOf p) = m + 1 := by
      cases h : i - (p - headOf p) with
      | zero => rw [h] at k3; have := (W.way t).pc0; have := (W.way t).code.cases; have k3 : (W.st t 0).pc = headOf p := k3; unfold tlen at h2; omega
      | succ m => exact ⟨m, rfl⟩
    rw [hm] at k3
    have := came_from W (by omega) k3 (by omega) (by omega) (headOf_cut p)
    rw [h4, List.mem_singleton] at this
    exact ⟨m, by omega, this⟩
/-- **One lane of a warp does such work**, always the same. -/
theorem one_lane {t u : Thread k} (hm : Mate t u) {i i' p p' : Nat} (hx : electL.any (fun x => Nat.beq x.1 p) = true) (hx' : electL.any (fun x => Nat.beq x.1 p') = true) (hi : i < (W.runs t).length) (hi' : i' < (W.runs u).length) (hp : W.Past t i) (hp' : W.Past u i') (hpc : W.pc t i = p) (hpc' : W.pc u i' = p') : t = u := by
  obtain ⟨⟨q, K, r⟩, h1, h2⟩ := List.any_eq_true.1 hx
  obtain ⟨⟨q', K', r'⟩, h1', h2'⟩ := List.any_eq_true.1 hx'
  simp only [Nat.beq_eq] at h2 h2'
  subst h2 h2'
  obtain ⟨a1, j, a2, a3⟩ := sole_at h1 hi hpc
  obtain ⟨b1, j', b2, b3⟩ := sole_at h1' hi' hpc'
  exact soles hm (by omega) (by omega) a3 b3 (W.clean (hp.mono a2)) (W.clean (hp'.mono b2)) a1 b1
/-- A step's lines by kind: a thread comes to one of them once before its next wait for a stage. -/
def _root_.Lachesis.MegaMoeEightGpus.onceS : List (Nat × Nat × Nat × List (Nat × Nat)) := [(0, 4, 0, [(1216, 1234), (1288, 1396), (1419, 1450)]), (3, 4, 0, [(1216, 1234), (1288, 1396), (1414, 1450)]), (4, 4, 0, [(1216, 1234), (1288, 1396), (1418, 1450)]),
  (1, 5, 0, [(1450, 1712), (1739, 1740), (1757, 1771), (1799, 1800), (1818, 1832), (1860, 1861), (1879, 1893), (1921, 1922), (1940, 1952), (6483, 6487)]), (5, 5, 0, [(1450, 1712), (1732, 1740), (1750, 1771), (1792, 1800), (1811, 1832), (1853, 1861), (1872, 1893), (1914, 1922), (1933, 1952), (6483, 6487)]),
  (6, 5, 0, [(1450, 1712), (1737, 1740), (1755, 1771), (1797, 1800), (1816, 1832), (1858, 1861), (1877, 1893), (1919, 1922), (1938, 1952), (6483, 6487)]), (2, 6, 1, [(2390, 2520), (2532, 2547), (2559, 2574), (2586, 2601), (2613, 2626), (6486, 6487)]),
  (7, 6, 0, [(1974, 2182), (2256, 2281), (2353, 2394), (6486, 6487)]), (8, 6, 1, [(2390, 2520), (2534, 2547), (2561, 2574), (2588, 2601), (2615, 2626), (6486, 6487)])]
def _root_.Lachesis.MegaMoeEightGpus.kindLs (j : Nat) : List Nat := (actL.filter fun x => Nat.beq x.2 j).map (·.1)
theorem _root_.Lachesis.MegaMoeEightGpus.onceS_ok : (onceS.all fun (j, w, r, S) => onceIn (stLs w r) (kindLs j) S) = true := by decide +kernel
theorem _root_.Lachesis.MegaMoeEightGpus.kind_roles : (actL.all fun (p, j) => Nat.ble 24 p && Nat.blt p 6503 && (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || onceS.any fun x => Nat.beq x.1 j && decide (stLs x.2.1 x.2.2.1 = stLs w r)) = true := by decide +kernel
theorem _root_.Lachesis.MegaMoeEightGpus.turns_cntL {st : Nat → State} {L : List Nat} : ∀ i, turns st L i = cntL L st i
  | 0 => rfl
  | i + 1 => by
    rw [turns_succ, turns_cntL i, any_beq]; simp only [cntL]
    by_cases h : (st i).pc ∈ L <;> simp [h]
/-- **An update of one kind in one step is one record's.** -/
theorem act_one {j p p' : Nat} (hx : (p, j) ∈ actL) (hx' : (p', j) ∈ actL) {t u : Thread k} (hm : Mate t u) {i i' : Nat} (hi : i < (W.runs t).length) (hi' : i' < (W.runs u).length) (hp : W.Past t i) (hp' : W.Past u i') (hpc : W.pc t i = p) (hpc' : W.pc u i' = p') (h : stp W t i = stp W u i') : t = u ∧ i = i' := by
  obtain rfl := one_lane hm (List.all_eq_true.1 elects_ok.2 _ hx) (List.all_eq_true.1 elects_ok.2 _ hx') hi hi' hp hp' hpc hpc'
  refine ⟨rfl, ?_⟩
  have h3 := List.all_eq_true.1 kind_roles _ hx
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h3
  have h4 := List.all_eq_true.1 (List.all_eq_true.1 h3.2 (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
  have h5 := role hi hp (by rw [hpc]; exact h3.1)
  rw [hpc] at h5
  rw [h5, Bool.not_true, Bool.false_or] at h4
  obtain ⟨⟨j', w, r, S⟩, h6, h7⟩ := List.any_eq_true.1 h4
  rw [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at h7
  obtain ⟨rfl, h7⟩ := h7
  have h8 := List.all_eq_true.1 onceS_ok _ h6
  simp only at h7 h8
  rw [h7] at h8
  have mem : ∀ {p}, (p, j') ∈ actL → p ∈ kindLs j' := fun h => List.mem_map.2 ⟨_, List.mem_filter.2 ⟨h, Nat.beq_refl _⟩, rfl⟩
  exact (W.way t).once_turn_eq h8 hi hi' (by rw [show (W.st t i).pc = p from hpc]; exact mem hx) (by rw [show (W.st t i').pc = p' from hpc']; exact mem hx') (by rw [turns_cntL, turns_cntL]; exact h)
end World
end Lachesis.MegaMoeEightGpus
