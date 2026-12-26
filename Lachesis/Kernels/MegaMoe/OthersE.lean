import Kernels.MegaMoe.OthersD

/-! # Nobody halts at the allocation -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u v : Thread k} {i j K n : Nat} {a : Access Loc Empty .thread} {rc : Rec}

theorem cmp_eq0 : (Cond.cmp .eq 8 false 0 false).eval (.num 0) = some true ∧ (Cond.cmp .ne 8 false 0 false).eval (.num 1) = some true ∧ (Cond.cmp .ne 8 false 0 false).eval (.num 0) = some false := by decide

namespace World
theorem hand_init {w : W.E} {c : Nat} (hi : W.H.IsInit w) (hl : W.H.In w (.hand c)) : W.H.fp w = [.hand c] ∧ W.H.wv w = .num 0 := by
  obtain ⟨l', z, hz⟩ := hi
  obtain rfl : l' = .hand c := by simpa [Exec.In, Exec.fp, hz, eq_comm] using hl
  exact ⟨by simp [Exec.fp, hz], by simp only [Exec.wv, hz, Exec.acc?, W.he.initial_value hz]; rfl⟩
theorem give_is {w : W.E} {c x : Nat} {r : Thread k × Nat} (h : W.H.ev w = .own t r j (.acc (giveA c x))) : W.H.fp w = [.hand c] ∧ W.H.wv w = .num x ∧ W.H.Writes w ∧ W.H.In w (.hand c) ∧ ¬W.H.IsInit w :=
  ⟨by simp [Exec.fp, h, Ev.fp], by simp [Exec.wv, h, Exec.acc?, Op.mapR], by simp [Exec.Writes, Exec.acc?, h, Op.writes, Op.mapR], by simp [Exec.In, Exec.fp, h, Ev.fp], not_init_own h⟩

/-- What a first lane of warp 3 has done of its allocation, up to the stage `N` where it rests, if it does. -/
theorem lead_at (h : W.Comes u 146 0) : ∃ (i : Nat) (rc : Rec) (rest : List (List (Ev Loc))) (N : Nat), i < (W.runs u).length ∧ W.Past u i ∧ W.pc u i = 146 ∧ (W.runs u)[i]? = some rc ∧ AllocRest u (.meet u.1 (wp u) full (W.st u i).meets) rest ∧ (∀ q < rest.length, rc.own[q + 2]? = rest[q]?) ∧
    (∀ {q : Nat} {y : Ev Loc}, q < N → rest[q]? = some [y] → ∃ e, W.H.ev e = .own u (u, i) (q + 2) y) ∧ (rest.length ≤ N ∨ ∃ a, rest[N]? = some [.acc a] ∧ W.Halts u i (N + 2) a ∧ ¬W.AtMeet u i a) := by
  obtain ⟨i, hi, hp, hpc, -, h⟩ := h
  rcases h with hd | ⟨j, a, hh, hno⟩
  · obtain ⟨rc, rest, hr, h1, h2⟩ := alloc_at hi hp hpc (.inl hd)
    refine ⟨i, rc, rest, rest.length, hi, hp, hpc, hr, h1, h2, fun {q y} hq hy => ?_, .inl le_rfl⟩
    exact hd ((own_of hr).2 (by rw [h2 q hq, hy]; rfl) : ownAt W.runs u i (q + 2) 0 = some y)
  · obtain ⟨rc, rest, j', hr, h1, h2, rfl, h3⟩ := hh.alloc hno hpc
    refine ⟨i, rc, rest, j', hi, hp, hpc, hr, h1, h2, fun {q y} hq hy => ?_, .inr ⟨a, h3, hh, hno⟩⟩
    have hq' := (List.getElem?_eq_some_iff.1 hy).1
    exact hh.before (j' := q + 2) (m := 0) (by omega) ((own_of hr).2 (by rw [h2 q hq', hy]; rfl))

theorem read_one {r w : W.E} {c x : Nat} (h : W.H.rf w (.hand c) r) (hr : W.H.fp r = [.hand c]) (hw : W.H.fp w = [.hand c]) (hv : W.H.wv w = .num x) (hx : x < 256) : W.H.rv r = .num x := by
  rw [← hv]
  refine W.ha.rv_eq (W.ha.wf.rf_wf _ _ _ h).2.1 (fun l hl => ?_) (hw.trans hr.symm) (.inr ⟨x, 8, hv, fun l hl => ?_, by rw [hr]; simpa using hx⟩)
  · have : l ∈ W.H.fp r := hl
    rw [hr] at this; rw [List.mem_singleton.1 this]; exact h
  · rw [hr] at hl; rw [List.mem_singleton.1 hl]; exact hand_bits W c

theorem hand_strong {a b : W.E} {t u : Thread k} {r r' : Thread k × Nat} {j j' c : Nat} {x y : Op Empty .thread} (ha : W.H.ev a = .own t r j (.acc ⟨[.hand c], x⟩)) (hb : W.H.ev b = .own u r' j' (.acc ⟨[.hand c], y⟩)) (hx : x.scope? = some .cluster) (hy : y.scope? = some .cluster) (hc : ld t.1 = ld u.1) : W.H.AtomicWith a b := by
  refine .inl (.of_acc ha hb (.inr ⟨?_, ?_⟩) (by rintro v rfl; cases hx) (by rintro v rfl; cases hy))
  · simp [ScopeIncludes, scope?, acc?, ha, hx, clu_own ha, clu_own hb, hc]
  · simp [ScopeIncludes, scope?, acc?, hb, hy, clu_own ha, clu_own hb, hc]

/-- Nobody has been in the pair's part behind the opening, while one of its threads stands in it. -/
theorem no_dawn {e : W.E} {y : Ev Loc} (h : W.Halts t i j a) (hpc : W.pc t i = 146) (he : W.H.ev e = .own u (u, K) n y) (hK : 242 ≤ W.pc u K) (hc : ld t.1 = ld u.1) : False := by
  obtain ⟨a', b', iu, it, v, v', g1, g2, g3, g4, -⟩ := dawned he hK (u := t) hc
  have h1 := h.last g4
  have hp := past_of g4
  have hw := warp146 h.lt h.past hpc
  have hi : iu < i := by
    rcases h1 with h1 | ⟨rfl, -⟩
    · exact h1
    · rw [hpc] at g2; cases g2
  have c1 := cnt_at (a := 1) tab146 (mask146 hw) shuns_nil (show iu < (W.runs t).length by have := h.lt; omega) hp (by rw [g2]; rfl)
  have c2 := cnt_at (a := 0) tab146 (mask146 hw) shuns_nil h.lt h.past (by rw [hpc]; rfl)
  have := (W.way t).cnt_mono (K := 146) hi.le
  omega

/-- **Nobody halts at the grant**: the pair's allocators are empty until it. -/
theorem no_grant (S : W.Stopped) {c b : Nat} {v : Val} (h : W.Halts t i j (grantA c b v)) (hno : ¬W.AtMeet t i (grantA c b v)) (hpc : W.pc t i = 146) : False := by
  obtain ⟨rc, rest, j', hr, hA, hown, rfl, ha⟩ := h.alloc hno hpc
  obtain ⟨rfl, rfl, h0, hr0⟩ : j' = 0 ∧ c = ld t.1 ∧ ln t = 0 ∧ rk t = 0 := by
    cases hA with
    | lane => rcases j' with _ | j' <;> simp at ha
    | odd => rcases odd_at ha with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> cases h
    | even _ _ _ _ _ _ _ _ _ h0 hr _ _ _ hm =>
      rcases even_at hm ha with ⟨h1, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, _, h⟩ | ⟨-, h | ⟨-, h, -⟩⟩ <;> cases h
      exact ⟨h1, rfl, h0, hr⟩
  have hw := warp146 h.lt h.past hpc
  have := h.obj S (v0 := .tmem [.init, .init]) rfl (List.mem_singleton_self _) fun w l hl hw1 => by
    obtain rfl := List.mem_singleton.1 hl
    by_cases hiw : W.H.IsInit w
    · obtain ⟨l', z, hz⟩ := hiw
      obtain rfl : l' = .alloc (ld t.1) 2 := by have := hw1.2.1; simpa [Exec.In, Exec.fp, hz, eq_comm] using this
      simp only [Exec.wv, hz, Exec.acc?, W.he.initial_value hz]; rfl
    · exfalso
      obtain ⟨t', i', j', b', e1, e2, e3, e4, -, rfl, ⟨e5, e6, u', v', rfl⟩ | ⟨e5, -⟩⟩ := alloc_giver hw1.2.1 hiw hw1.1
      · obtain rfl := lead_is (warp146 e2 (past_of e1) e5) hw e3 h0 e4.symm (e6.trans hr0.symm)
        obtain rfl := once146 e2 h.lt (past_of e1) h.past e5 hpc
        exact h.absent hr ((hown 0 (List.getElem?_eq_some_iff.1 ha).1).trans ha) e1
      · exact no_dawn h hpc e1 (by rw [e5]; decide) e4
  have hfit : (Cond.room 16).eval (.tmem [.init, .init]) = some true := by decide
  simp [Op.withVal, Op.answers, hfit] at this

/-- **The pair's first block has handed the place over**, and the second has taken it. -/
theorem handed (S : W.Stopped) (R : ∀ W : World k d C, Totals W (rowsOf C (rows k))) (hw : wp t = 3) (h0 : ln t = 0) (hr0 : rk t = 0) (hw' : wp u = 3) (h0' : ln u = 0) (hr1 : rk u = 1) (hc : ld t.1 = ld u.1) :
    ∃ (i i' : Nat) (e e' : W.E) (j j' : Nat) (v v' : Val), 2 ≤ j ∧ 2 ≤ j' ∧ W.pc t i = 146 ∧ W.pc u i' = 146 ∧ W.H.ev e = .own t (t, i) j (.acc (lastA (.meet t.1 (wp t) full (W.st t i).meets) v)) ∧ W.H.ev e' = .own u (u, i') j' (.acc (lastA (.meet u.1 (wp u) full (W.st u i').meets) v')) ∧
      (∀ rc, (W.runs t)[i]? = some rc → rc.own[j]? = some [.acc (lastA (.meet t.1 (wp t) full (W.st t i).meets) v)]) ∧ (∀ rc, (W.runs u)[i']? = some rc → rc.own[j']? = some [.acc (lastA (.meet u.1 (wp u) full (W.st u i').meets) v')]) := by
  obtain ⟨i, rc, rest, N, hi, hp, hpc, hr, hA, hown, hev, hN⟩ := lead_at (come_146 S R hw)
  obtain ⟨i', rc', rest', N', hi', hp', hpc', hr', hA', hown', hev', hN'⟩ := lead_at (come_146 S R hw')
  obtain ⟨c, hcd⟩ : ∃ c, c = ld t.1 := ⟨_, rfl⟩
  cases hA with
  | lane v h => exact absurd h0 h
  | odd _ _ _ _ _ h => omega
  | even b v0 v2 v3 v4 v5 fp cs m _ _ hfp hcs hfit hm =>
  cases hA' with
  | lane v h => exact absurd h0' h
  | even _ _ _ _ _ _ _ _ _ _ h => omega
  | odd w0 w1 w2 fp' _ _ hfp' =>
  rw [← hc] at hev' hN' hown'
  rw [← hcd] at hev hN hown hev' hN' hown' hm
  have hand8 : (W.H.space (.hand c)).bits = 8 := hand_bits W c
  -- who writes the byte
  have giver : ∀ {w : W.E}, W.H.In w (.hand c) → W.H.Writes w → W.H.IsInit w ∨ W.H.ev w = .own u (u, i') 4 (.acc (giveA c 0)) ∨ ∃ b', W.H.ev w = .own t (t, i) 5 (.acc (giveA c (b' + 1))) := fun {w} hl hw1 => by
    by_cases hiw : W.H.IsInit w
    · exact .inl hiw
    obtain ⟨t', i2, g1, g2, g3, g4, g5, ⟨g6, g7⟩ | ⟨g6, b', g7⟩⟩ := hand_giver hl hiw hw1
    · obtain rfl := lead_is (warp146 g1 g2 g3) hw' g4 h0' (by rw [← g5, hcd, hc]) (g6.trans hr1.symm)
      obtain rfl := once146 g1 hi' g2 hp' g3 hpc'
      exact .inr (.inl g7)
    · obtain rfl := lead_is (warp146 g1 g2 g3) hw g4 h0 (by rw [← g5, hcd]) (g6.trans hr0.symm)
      obtain rfl := once146 g1 hi g2 hp g3 hpc
      exact .inr (.inr ⟨b', g7⟩)
  -- the first block does not halt before it gives
  have hN4 : 3 < N := by
    rcases hN with hN | ⟨a, ha, hh, hno⟩
    · exact lt_of_lt_of_le (by simp) hN
    by_contra hlt
    have hb := hh.blocks
    rcases even_at hm ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, v, rfl⟩ | ⟨h6, -⟩
    · exact no_grant S hh hno hpc
    · cases hb
    · skip
      obtain ⟨w, hw1⟩ := S.last_ (.hand c)
      have zero : W.H.fp w = [.hand c] ∧ W.H.wv w = .num 0 := by
        rcases giver hw1.2.1 hw1.1 with h1 | h1 | ⟨b', h1⟩
        · exact hand_init h1 hw1.2.1
        · exact ⟨(give_is h1).1, (give_is h1).2.1⟩
        · rcases hh.last h1 with h2 | ⟨-, h2⟩ <;> omega
      exact hh.byte S hand8 hw1 zero.1 zero.2 (by decide) cmp_eq0.1
    · cases hb
    · omega
    · omega
    · omega
  -- so it has given, and the place is 0
  obtain ⟨g, hg⟩ := hev hN4 (q := 3) (by rcases hm with rfl | ⟨v, rfl⟩ <;> rfl)
  obtain ⟨g0, hg0⟩ := hev (show 0 < N by omega) (q := 0) (by rcases hm with rfl | ⟨v, rfl⟩ <;> rfl)
  obtain rfl := room_zero hg0 hfit
  have last1 : ∀ {w}, W.LastW w (.hand c) → w ≠ g → W.H.ev w = .own u (u, i') 4 (.acc (giveA c 0)) ∧ W.H.co g w := fun {w} hw1 hne => by
    obtain ⟨g1, g2, g3, g4, g5⟩ := give_is hg
    have hco : W.H.co g w := (W.ha.wf.co_total g w g3 hw1.1 ⟨_, g4, hw1.2.1⟩ (Ne.symm hne)).resolve_right (hw1.2.2 g g3 g4)
    rcases giver hw1.2.1 hw1.1 with h1 | h1 | ⟨b', h1⟩
    · exact absurd h1 (not_init_last hw1 g3 g4 g5)
    · exact ⟨h1, hco⟩
    · exact absurd (own_one hr (by rw [hown 3 (by simp)]; rcases hm with rfl | ⟨v, rfl⟩ <;> rfl) h1 hg) hne
  obtain ⟨w, hw1⟩ := S.last_ (.hand c)
  -- the second block does not halt before it has taken it
  have hN3 : 3 < N' := by
    rcases hN' with hN' | ⟨a, ha, hh, hno⟩
    · exact lt_of_lt_of_le (by simp) hN'
    by_contra hlt
    have hb := hh.blocks
    rcases odd_at ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · skip
      by_cases hwg : w = g
      · subst hwg
        exact hh.byte S hand8 hw1 (give_is hg).1 (give_is hg).2.1 (by decide) cmp_eq0.2.1
      · rcases hh.last (last1 hw1 hwg).1 with h2 | ⟨-, h2⟩ <;> omega
    · cases hb
    · cases hb
    · cases hb
    · omega
  obtain ⟨r, hrv⟩ := hev' (show 0 < N' by omega) (q := 0) rfl
  obtain ⟨g', hg'⟩ := hev' (show 2 < N' by omega) (q := 2) rfl
  obtain ⟨e', he'⟩ := hev' hN3 (q := 3) rfl
  -- the byte is 0 in the end
  have hwg : w ≠ g := by
    rintro rfl
    have hco : W.H.co g' w := (W.ha.wf.co_total g' w (give_is hg').2.2.1 hw1.1 ⟨_, (give_is hg').2.2.2.1, hw1.2.1⟩ (by rintro rfl; rw [hg] at hg'; cases hg')).resolve_right (hw1.2.2 g' (give_is hg').2.2.1 (give_is hg').2.2.2.1)
    have hrd : W.H.Reads r := by simp [Exec.Reads, Exec.acc?, hrv, Op.reads, Op.mapR]
    have hrf0 : W.H.fp r = [.hand c] := by simp [Exec.fp, hrv, Ev.fp]
    obtain ⟨s, hrf⟩ := W.ha.wf.rf_total r (.hand c) hrd (by unfold Exec.In; rw [hrf0]; exact List.mem_singleton_self _)
    obtain ⟨s1, -, s2, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
    have hans := W.ha.blocks_answers hrv rfl
    have hrr : W.H.rv r = w0 := by simp [Exec.rv, Exec.acc?, hrv, Op.rv?, Op.mapR]
    have bad : W.H.fp s = [.hand c] → W.H.wv s = .num 0 → False := fun h1 h2 => by
      have h3 := read_one hrf hrf0 h1 h2 (by decide)
      rw [hrr] at h3; rw [h3] at hans; revert hans; decide
    have hs : s = w := by
      rcases giver s2 s1 with h1 | h1 | ⟨b', h1⟩
      · exact (bad (hand_init h1 s2).1 (hand_init h1 s2).2).elim
      · exact (bad (give_is h1).1 (give_is h1).2.1).elim
      · exact own_one hr (by rw [hown 3 (by simp)]; rcases hm with rfl | ⟨v, rfl⟩ <;> rfl) h1 hg
    subst hs
    let A : Set W.E := {r, g', s}
    have cc := hc
    have at_ : ∀ a b : A, W.H.AtomicWith a b := by
      rintro ⟨a, rfl | rfl | rfl⟩ ⟨b, rfl | rfl | rfl⟩ <;> first | exact hand_strong hrv hrv rfl rfl rfl | exact hand_strong hrv hg' rfl rfl rfl | exact hand_strong hrv hg rfl rfl cc.symm | exact hand_strong hg' hrv rfl rfl rfl | exact hand_strong hg' hg' rfl rfl rfl | exact hand_strong hg' hg rfl rfl cc.symm | exact hand_strong hg hrv rfl rfl cc | exact hand_strong hg hg' rfl rfl cc | exact hand_strong hg hg rfl rfl rfl
    have p1 : W.H.po ((⟨r, by simp [A]⟩ : A) : W.E) ((⟨g', by simp [A]⟩ : A) : W.E) ∨ W.H.Com ((⟨r, by simp [A]⟩ : A) : W.E) ((⟨g', by simp [A]⟩ : A) : W.E) := .inl (po hrv hg' (.inr ⟨rfl, by decide⟩))
    have p2 : W.H.po ((⟨g', by simp [A]⟩ : A) : W.E) ((⟨s, by simp [A]⟩ : A) : W.E) ∨ W.H.Com ((⟨g', by simp [A]⟩ : A) : W.E) ((⟨s, by simp [A]⟩ : A) : W.E) := .inr (.inr (.inl hco))
    have p3 : W.H.po ((⟨s, by simp [A]⟩ : A) : W.E) ((⟨r, by simp [A]⟩ : A) : W.E) ∨ W.H.Com ((⟨s, by simp [A]⟩ : A) : W.E) ((⟨r, by simp [A]⟩ : A) : W.E) := .inr (.inl ⟨_, hrf⟩)
    exact W.ha.scPerLoc A at_ _ (.tail (.tail (.single p1) p2) p3)
  -- so the first block does not halt before its last arrival
  have done : ∃ q e, W.H.ev e = .own t (t, i) (q + 2) (.acc (lastA (.meet t.1 (wp t) full (W.st t i).meets) v4)) ∧ rc.own[q + 2]? = some [.acc (lastA (.meet t.1 (wp t) full (W.st t i).meets) v4)] := by
    have hq : ∃ q, q = m.length + 5 ∧ q < ([[.acc (grantA (c) 0 v0)], [.acc ⟨cs, .rmw .weak (.alloc 0 16) none v2⟩], [.acc (handA (c) .eq v3)], [.acc (giveA (c) (0 + 1))], [.acc ⟨fp, .write .weak (32 * 0)⟩]] ++ m ++ [[.acc (lastA (.meet t.1 (wp t) full (W.st t i).meets) v4)], [.acc (allA (.meet t.1 (wp t) full (W.st t i).meets) v5)]] : List (List (Ev Loc))).length ∧
        ([[.acc (grantA (c) 0 v0)], [.acc ⟨cs, .rmw .weak (.alloc 0 16) none v2⟩], [.acc (handA (c) .eq v3)], [.acc (giveA (c) (0 + 1))], [.acc ⟨fp, .write .weak (32 * 0)⟩]] ++ m ++ [[.acc (lastA (.meet t.1 (wp t) full (W.st t i).meets) v4)], [.acc (allA (.meet t.1 (wp t) full (W.st t i).meets) v5)]] : List (List (Ev Loc)))[q]? = some [.acc (lastA (.meet t.1 (wp t) full (W.st t i).meets) v4)] := by
      refine ⟨_, rfl, ?_, ?_⟩ <;> rcases hm with rfl | ⟨v, rfl⟩ <;> simp
    obtain ⟨q, hqe, hq1, hq2⟩ := hq
    have hqN : q < N := by
      rcases hN with hN | ⟨a, ha, hh, hno⟩
      · exact lt_of_lt_of_le hq1 hN
      by_contra hlt
      have hb := hh.blocks
      rcases even_at hm ha with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, rfl⟩ | ⟨rfl, v, rfl⟩ | ⟨h6, rfl | ⟨h7, rfl, h8⟩⟩
      · omega
      · omega
      · omega
      · omega
      · cases hb
      · skip
        have h1 := (last1 hw1 hwg).1
        exact hh.byte S hand8 hw1 (give_is h1).1 (give_is h1).2.1 (by decide) cmp_eq0.1
      · cases hb
      · omega
    obtain ⟨e, he⟩ := hev hqN hq2
    exact ⟨q, e, he, (hown q hq1).trans hq2⟩
  obtain ⟨q, e, he, h1⟩ := done
  exact ⟨i, i', e, e', _, _, _, _, by omega, by omega, hpc, hpc', he, he', fun rc1 h2 => by rw [hr] at h2; cases h2; exact h1, fun rc1 h2 => by rw [hr'] at h2; cases h2; exact hown' 3 (by simp)⟩
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.handed
