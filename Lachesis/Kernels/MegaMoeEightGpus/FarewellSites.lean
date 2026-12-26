import Kernels.MegaMoeEightGpus.FarewellEnds

/-! # What one kernel shows of itself for the ranks' words: which lines write them, the fence before an announcement, the count of the calls -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem once1080 : ∀ q < tlen, potOk (tab [(0, 1081, 0), (6487, 6492, 0)]) [(1080, 1)] q = true := tab_ok (by decide +kernel)
theorem write_lines : (∀ x ∈ headT, 33536 < x.2.2 → x.2.1 < 33920 → gwr (line x.1).2 = true → x.1 = 858 ∨ (∃ y ∈ turns3, x.1 = y.re) ∨ x.1 = 5857) ∧ (∀ x ∈ headT, x.2.1 < 192 → 128 < x.2.2 → x.1 = 3273 ∨ x.1 = 5799 ∨ x.1 = 5857) ∧ (∀ x ∈ headT, 20 < x.2.2 → x.2.1 < 28 → x.1 = 1072 ∨ x.1 = 1082) ∧
    gwr (line 5857).2 = false ∧ gwr (line 1082).2 = false := by decide +kernel
theorem fence_head : ∀ x ∈ turns3, headOf x.re ≤ x.fe ∧ x.fe < x.re ∧ x.re < len ∧ 279 < x.fe ∧ x.fe < 6502 := by decide +kernel
theorem word_meet {q o n q' o' n' : Nat} {l : Loc} (h : l ∈ wordAt q o n) (h' : l ∈ wordAt q' o' n') : q = q' ∧ ∃ b < n, ∃ b' < n', o + b = o' + b' := by
  obtain ⟨b, hb, rfl⟩ := mem_word.1 h
  obtain ⟨b', hb', e⟩ := mem_word.1 h'
  have e := (Prod.mk.inj e).2
  injection e with e1 e2
  exact ⟨e1, b, hb, b', hb', e2⟩

theorem mem_fp {G : W.E → List Loc} {e : W.E} {l : Loc} {w : List Loc} (h : G e = w) (h' : l ∈ G e) : l ∈ w := h ▸ h'

namespace World
section
variable (U : W.X.Each Uses) (B : Begins W)
include U B

/-- **Whatever a kernel stores into the ranks' words is one of its uses of them**: 362, 399, 436 and 858 at the sums, 3273 and 5799 at the words for the results, 1072 at the ranks' barrier. -/
theorem sites (Kn : Experts W) {e : W.E} {ω : Ranks.Word 8 (Fin 48) (Fin 2)} {l : Loc} (hm : W.Mine e) (hw : W.H.Writes e) (hl : l ∈ Run.words ω) (hin : W.H.In e l) : W.X.ranks.Used k.j W.me ω e := by
  obtain ⟨w1, w2, w3, w4, w5⟩ := write_lines
  cases ω with
  | total d q =>
    have hq := q.isLt
    obtain ⟨b, hb, rfl⟩ := mem_word.1 hl
    have hs : At.sum q = 33536 + 8 * q := rfl
    obtain ⟨t, i, j, a, h1, -⟩ := write_head hm hw d.isLt hin (by omega)
    obtain ⟨⟨x, hx, e1, e2, e3⟩, gw⟩ := head_line h1 hw d.isLt hin (by omega)
    rw [← e1] at gw
    rcases w1 x hx (by omega) (by omega) gw with h | ⟨y, hy, h⟩ | h
    · obtain ⟨h8, h2⟩ := clear_at h1 (e1.symm.trans h)
      obtain ⟨_, _, _, _, _, -, h3⟩ := id h2
      obtain ⟨g1, b1, g2, b2, g3, g4⟩ := word_meet hl (mem_fp h3 hin)
      have : q = ⟨t.1.val - 1, h8⟩ := Fin.ext (by have g4 : At.sum q + b1 = At.sum (t.1.val - 1) + b2 := g4; unfold At.sum at g4; change q.val = t.1.val - 1; omega)
      exact .inr ⟨Fin.ext g1.symm, .inr (.inr (by rw [this]; convert h2 using 1; exact Fin.ext g1))⟩
    · have h2 := announce_at U B Kn hy h1 (e1.symm.trans h)
      obtain ⟨-, h3⟩ := adds_scope h2.2.1
      obtain ⟨g1, b1, g2, b2, g3, g4⟩ := word_meet hl (mem_fp h3 hin)
      refine .inl (by convert h2 using 1; exacts [Fin.ext g1, Fin.ext (by unfold At.sum at g4; omega)])
    · rw [h, w4] at gw; cases gw
  | ready d s =>
    have hq := s.isLt
    obtain ⟨b, hb, rfl⟩ := mem_word.1 hl
    have hs : At.back s = 128 + 8 * s := rfl
    obtain ⟨t, i, j, a, h1, -⟩ := write_head hm hw d.isLt hin (by omega)
    obtain ⟨⟨x, hx, e1, e2, e3⟩, gw⟩ := head_line h1 hw d.isLt hin (by omega)
    rw [← e1] at gw
    rcases w2 x hx (by omega) (by omega) with h | h | h
    · obtain ⟨h8, h2⟩ := owes_at h1 (e1.symm.trans h)
      obtain ⟨-, h3⟩ := adds_scope h2.2.1
      obtain ⟨g1, b1, g2, b2, g3, g4⟩ := word_meet hl (mem_fp h3 hin)
      exact .inr ⟨Fin.ext g1.symm, .inl (by convert h2 using 1; exacts [Fin.ext g1, Fin.ext (by have g4 : At.back s + b1 = At.back (ln t) + b2 := g4; unfold At.back at g4; change s.val = ln t; omega)])⟩
    · obtain ⟨h8, h2⟩ := done_at h1 (e1.symm.trans h)
      obtain ⟨-, h3⟩ := adds_scope h2.2.1
      obtain ⟨g1, b1, g2, b2, g3, g4⟩ := word_meet hl (mem_fp h3 hin)
      have : W.me = s := Fin.ext (by unfold At.back at g4; omega)
      exact .inl ⟨this, by rw [← this]; convert h2 using 1; exact Fin.ext g1⟩
    · rw [h, w4] at gw; cases gw
  | signal d p =>
    have hq := p.isLt
    obtain ⟨b, hb, rfl⟩ := mem_word.1 hl
    have hs : At.signal p = 20 + 4 * p := rfl
    obtain ⟨t, i, j, a, h1, -⟩ := write_head hm hw d.isLt hin (by omega)
    obtain ⟨⟨x, hx, e1, e2, e3⟩, gw⟩ := head_line h1 hw d.isLt hin (by omega)
    rw [← e1] at gw
    rcases w3 x hx (by omega) (by omega) with h | h
    · obtain ⟨h8, h2⟩ := leave_at U B h1 (e1.symm.trans h)
      obtain ⟨-, h3⟩ := adds_scope h2.2.1
      obtain ⟨g1, b1, g2, b2, g3, g4⟩ := word_meet hl (mem_fp h3 hin)
      have : p = C.turn k.j := Fin.ext (by unfold At.signal at g4; omega)
      exact ⟨⟨k.j / 2, by rw [this]; exact Run.call_turn k.j⟩, .inl (by convert h2 using 1; exact Fin.ext g1)⟩
    · rw [h, w5] at gw; cases gw

/-- **An announcement comes behind its thread's wait for the writer and, after that, a `fence.proxy.alias`.** -/
theorem lone_fenced (Kn : Experts W) {d : Fin 8} {e : Fin 48} {a : W.E} (h : W.X.ranks.announce k.j W.me d e a) : ∃ w f, ∃ t : Threads k.S, ∃ q n q' n', W.H.ev w = .own t q n (.asyncWait .grid) ∧ W.H.ev f = .own t q' n' (.fence .aliased) ∧ W.H.po w f ∧ W.H.po f a := by
  obtain ⟨x, hx, t, i, j, y, h1, h2, -⟩ := announce_is U B Kn h
  obtain ⟨f1, f2, f3, f4, f5⟩ := fence_head x hx
  obtain ⟨-, h3, -⟩ := (W.way t).at_ (q := x.fe) (in_run h1).le h2 f3 f1 f2
  have h3 : W.pc t (i - (x.re - x.fe)) = x.fe := h3
  have hi : 0 < i := by
    by_contra h0
    obtain rfl : i = 0 := by omega
    have := (W.way t).pc0; have := (W.way t).code.cases
    have : W.pc t 0 = x.re := h2
    have : W.pc t 0 = x.fe := by simpa using h3
    omega
  have hlt : i - (x.re - x.fe) < i := by omega
  obtain ⟨f, hf⟩ := fence_there h1 hlt (by rw [h3]; exact (turn_lines3 x hx).1)
  obtain ⟨w, u, iu, ju, g1, g2⟩ := past_wait hf (by rw [h3]; exact ⟨f4, f5⟩)
  have p1 : W.H.po w f := g2.resolve_right fun ⟨i, hi, _⟩ => by simp [issueOf, hf] at hi
  obtain rfl : u = t := by
    refine eq_of_heq (Sigma.mk.inj (?_ : k.th u = k.th t)).2
    obtain ⟨_, _, _, _, _, _, _, e1, e2, -⟩ := p1
    rw [g1] at e1; rw [hf] at e2
    exact (Event.own.inj e1).1.trans (Event.own.inj e2).1.symm
  exact ⟨w, f, k.th u, _, _, _, _, g1, hf, p1, po hf h1 (.inl hlt)⟩
end

/-! ## The count of the calls -/

/-- Line 1080 counts the call. -/
theorem step_at {t : Thread k} {i j : Nat} {b : Access Loc Empty .thread} {a : W.E} (h : W.H.ev a = .own t (t, i) j (.acc b)) (hpc : W.pc t i = 1080) : W.X.Steps W.me k.j a := by
  obtain ⟨-, -, u, hr⟩ := at1080 (in_run h) (past_of h) hpc
  have h1 := sole_rec h hr
  exact ⟨act_of h1 (by simp [Exec.tcgen05, h1]), adds_of W.set.gpu h1⟩
theorem mine_act {a : W.E} (h : W.X.Act k.j W.me a) : W.Mine a := by
  obtain ⟨t, i, j, b, h1, -⟩ := of_act h; exact ⟨t, by simp [Exec.thOf, h1]⟩
theorem step_is {a : W.E} (h : W.X.Steps W.me k.j a) : ∃ (t : Thread k) (i : Nat) (u : Val), W.H.ev a = .own t (t, i) 0 (.acc ⟨bytesOf k k.r At.calls 4, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 32)) [1] 4) none u⟩) ∧ W.pc t i = 1080 := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨-, h3⟩ := adds_scope h2
  refine writes16 (mine_act h1) ?_ (b := 0) (by decide) (by unfold Exec.In; rw [show W.H.fp a = _ from h3]; exact mem_word.2 ⟨0, by decide, rfl⟩)
  obtain ⟨_, _, _, _, _, _, _, e, -⟩ := h2
  unfold Exec.Writes; rw [show W.H.ev a = _ from e]; simp [acc?, show W.H.ev a = _ from e, Op.mapR, Op.writes]
theorem step_once {a a' : W.E} (h : W.X.Steps W.me k.j a) (h' : W.X.Steps W.me k.j a') : a = a' := by
  obtain ⟨t, i, u, h1, h2⟩ := step_is h
  obtain ⟨t', i', u', g1, g2⟩ := step_is h'
  obtain ⟨c1, c2, v, hr⟩ := at1080 (in_run h1) (past_of h1) h2
  obtain ⟨d1, d2, -⟩ := at1080 (in_run g1) (past_of g1) g2
  obtain rfl : t = t' := Prod.ext (Fin.ext (c1.trans d1.symm)) (Fin.ext (c2.trans d2.symm))
  obtain rfl := once_at once1080 (by rfl) (by decide) (in_run h1) (in_run g1) h2 g2
  exact own_one (List.getElem?_eq_getElem (in_run h1)) (by rw [hr]; rfl) h1 g1
/-- **A launch that has ended has counted its call.** -/
theorem step_ended (ov : Over W) : ∃ a, W.X.Steps W.me k.j a := by
  obtain ⟨u, i, hi, hp, hpc⟩ := last_1082 ov
  obtain ⟨-, h1, -⟩ := (W.way u).at_ (q := 1080) hi.le hpc (by decide) (by decide +kernel) (by decide)
  have h1 : W.pc u (i - (1082 - 1080)) = 1080 := h1
  obtain ⟨-, -, v, hr⟩ := at1080 (by omega) (hp.mono (by omega)) h1
  obtain ⟨a, ha⟩ := there1 (t := u) (i := i - (1082 - 1080)) (by omega) (hp.mono (by omega)) hr
  exact ⟨a, step_at ha h1⟩
end World
end Lachesis.MegaMoeEightGpus
