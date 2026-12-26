import Kernels.MegaMoeEightGpus.SlicesL
import Kernels.MegaMoeEightGpus.PoolY

/-! # Who has heard of a row's add

The tokens' loader waits in a task of kind 1 for the adds of all its tile's rows; the epilogue waits for the loader; and an epilogue in a task of kind 2 has waited for a loader that has waited for the marks that the first ones made. So with the shared expert's, kinds 3 and 4, but for the rows. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

def rowsWordA (v : Nat) : Term := .disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (tile640 v) (.lit 4))) (.lit 37632)) 64 0
theorem rowsWordA_eval {ρ : Valuation} {v b B : Nat} (hv : ρ v = b) (hb : b < 640) (hB : ρ 1036 = B) (h : B + 3699186432 ≤ 2 ^ 64) : (rowsWordA v).eval ρ = B + (37632 + 4 * b) := by
  rw [rowsWordA, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
  simp only [Term.eval, tile640_eval hv hb, hB, op_add, op_wide32]
  rw [Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega)]; omega
theorem poll1342 : (rd (bankAt 1342) (.disp 1016 64 0)).any (fun t => sameT (strip t) (strip (rowsWordA 9892))) = true ∧ headOf 1344 ≤ 1342 ∧ predT 1429 = [1353, 1428] ∧ (cutOf 1429).isSome ∧ headOf 1442 = 1429 := by decide +kernel

namespace World
/-- **The loader has heard the add of each row of its tile**, and since then has fenced the device's memory. -/
theorem loader_heard (S : Sums W) (TN : ToldAll W) (O : Opened W) {t : Thread k} {i j n b r x : Nat} {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (c : W.H.tcgen05 e = false) (hr : 1350 ≤ W.pc t i ∧ W.pc t i < 1450) (hn : W.rnd t i = n + 1) (hk : W.Posted t.1 n 0 1) (hb : W.Posted t.1 n 4 b) (h5 : W.Posted t.1 n 5 r) (hx : x < r) :
    ∃ (u : Thread k) (iu : Nat) (a g : W.E) (m : Nat), W.AddOf (192 * b + x) u iu a ∧ W.H.tcgen05 a = false ∧ W.H.ev g = .own t (t, m) 0 (.fence (.proxy (.sp .global))) ∧ W.H.BasePath a g ∧ W.H.BasePath g e := by
  have hi := ev_len he
  have hp := past_of he
  obtain ⟨n0, a1, a2, a3, a4, a5, -⟩ := la_words hi hp (by omega)
  obtain rfl : n = n0 := by omega
  have hk1 : W.ρ t i 9884 = 1 := word_one a2 hk
  have hbk : W.ρ t i 9892 = b := word_one a4 hb
  have hrk : W.ρ t i 10404 = r := word_one a5 h5
  obtain ⟨m, m1, m2, -, m3, m4, m5⟩ := came_gate hi hp hr
  have m2 := m2 hk1
  have hml : m < (W.runs t).length := by omega
  obtain ⟨-, g1, g2, -⟩ := (W.way t).at_ (q := 1342) hml.le (show (W.st t m).pc = 1344 from m2) (by decide) poll1342.2.1 (by decide)
  obtain ⟨-, f1, f2, -⟩ := (W.way t).at_ (q := 1343) hml.le (show (W.st t m).pc = 1344 from m2) (by decide) (poll1342.2.1.trans (by decide)) (by decide)
  have g1 : W.pc t (m - 2) = 1342 := g1
  have f1 : W.pc t (m - 1) = 1343 := f1
  have m2' : 2 ≤ m := by
    by_contra hc
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> rw [show W.pc t _ = 1342 from g1] at f1 <;> cases f1
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  rw [Nat.add_sub_cancel] at g1 g2
  rw [show m' + 2 - 1 = m' + 1 by omega] at f1 f2
  have same : ∀ {v}, v < 9000 + 1405 → W.ρ t (m' + 2) v = W.ρ t m' v := fun {v} hv => (keep_ans W f2 (by omega) (.inl (by rw [f1]; unfold ans; omega))).trans (keep_ans W g2 (by omega) (.inl (by rw [g1]; unfold ans; omega)))
  have hp' : W.Past t (m' + 1) := hp.mono (by omega)
  have hp0 := hp'.mono (Nat.le_succ m')
  obtain ⟨n', c1, c2, -, c4, c5, -⟩ := la_words g2 hp0 (by omega)
  rw [← same (by decide), m4, hbk] at c4
  rw [← same (by decide), m5, hrk] at c5
  rw [← same (by decide), m3, hk1] at c2
  obtain ⟨y3, h3⟩ := word_all c2 (x' := 3) (by decide)
  have hb64 := tile_low S ⟨c2, c4, h3⟩ (by decide)
  have hb9 : W.ρ t m' 9892 = b := by rw [← same (by decide), m4, hbk]
  have N := W.nx (List.getElem?_eq_getElem g2)
  obtain ⟨tm, h5', h6⟩ := (Option.any_eq_true _ _).1 poll1342.1
  have ha : (W.st t m').val (env k t) (.disp 1016 64 0) = some (C.buffer k.r k.r + (37632 + 4 * b)) := by
    rw [rd_ok N.win N.lt32 N.on.2 (a := .disp 1016 64 0) (by rw [show (W.st t m').pc = 1342 from g1]; exact h5'), ← strip_eval, sameT_eq h6, strip_eval, rowsWordA_eval hb9 hb64 (buf_at g2.le hp0 (by omega) (show W.pc t m' < tlen by unfold tlen; omega)) (buf_room W W.set.gpu).2.1]
  have hln := (congrArg line g1).trans l1342
  have hB := buf_room W W.set.gpu
  have hv : Valid (env k t) (W.st t m') (W.runs t)[m'] (W.st t (m' + 1)) := poll_valid g2 hp0 (by omega) hln ⟨_, ha, k.r, W.set.gpu, by omega, by unfold At.size; omega, by have := hB.2.2; show (_ + _) % 4 = 0; omega, by decide⟩
  have hy : ((.disp 1016 64 0, 4) : Src Nat × Nat) ∈ gtaps (line (W.pc t m')).2 := by rw [g1, l1342]; exact .head _
  obtain ⟨S', f, ⟨c0, u0, u1, pk, hrec, -⟩, -⟩ := polled g2 hv (by rw [g1]; decide) hy rfl ha (by show _ + 4 ≤ At.size; unfold At.size; omega) (by decide) (by decide) (by show (_ + _) % 4 = 0; omega)
  obtain ⟨q, hq⟩ : ∃ q, W.H.ev q = .own t (t, m') 1 (.acc ⟨MegaMoeEightGpus.bytesOf k k.r (37632 + 4 * b) 4, .read (.strong .acquire .gpu) (.wait c0) u1⟩) :=
    hp' m' (Nat.lt_succ_self m') ((own_of (runs := W.X.all) hrec).2 (by rfl) : ownAt W.X.all t m' 1 0 = some _)
  obtain ⟨u, iu, a, ya, d1, d2, d3, d4, d5⟩ := rows_heard S O hq g1 c1 c4 c5 hx
  obtain ⟨g, hg⟩ := fenced he (show m' + 1 < i by omega) ((congrArg line f1).trans fence_lines.1)
  have cq : W.H.tcgen05 q = false := by simp [Exec.tcgen05, hq]
  have cg : W.H.tcgen05 g = false := by simp [Exec.tcgen05, hg]
  exact ⟨u, iu, a, g, m' + 1, ⟨d1, d2, ya, d3⟩, d4, hg, d5.trans (path hq hg (.inl (Nat.lt_succ_self m')) cq cg), path hg he (.inl (by omega)) cg c⟩
/-- **An epilogue behind line 3458 has heard its block's loader at the end of the round's steps.** -/
theorem products_heard (S : Sums W) (TN : ToldAll W) {t : Thread k} {i j n : Nat} {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (c : W.H.tcgen05 e = false) (hw : 8 ≤ wp t) (hr : 3459 ≤ W.pc t i ∧ W.pc t i < 5767 ∨ 6492 ≤ W.pc t i ∧ W.pc t i < 6502) (hn : W.rnd t i = n + 1) :
    ∃ (v : Thread k) (iv : Nat) (a : W.E) (y' : Ev Loc), v.1 = t.1 ∧ W.pc v iv = 1442 ∧ wp v = 4 ∧ W.rnd v iv = n + 1 ∧ W.H.ev a = .own v (v, iv) 0 y' ∧ W.H.tcgen05 a = false ∧ W.H.BasePath a e := by
  obtain ⟨iq, q, fp, sm, c', v, u, iu, a, ya, k1, k2, -, k3, k4, k5, k6, k7, ca, k8⟩ := epi_heard S he hw hn hr
  exact ⟨u, iu, a, _, k3, k4, k5, k6, k7, ca, k8.trans (path k1 he (.inl k2) (by simp [Exec.tcgen05, k1]) c)⟩
/-- **An epilogue in a task of kind 1 has heard the adds of its tile's rows.** -/
theorem first_heard (S : Sums W) (TN : ToldAll W) (O : Opened W) {t : Thread k} {i j n b r x : Nat} {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (c : W.H.tcgen05 e = false) (hw : 8 ≤ wp t) (hr : 3459 ≤ W.pc t i ∧ W.pc t i < 5767 ∨ 6492 ≤ W.pc t i ∧ W.pc t i < 6502) (hn : W.rnd t i = n + 1) (hk : W.Posted t.1 n 0 1) (hb : W.Posted t.1 n 4 b) (h5 : W.Posted t.1 n 5 r) (hx : x < r) :
    ∃ (u : Thread k) (iu : Nat) (a : W.E), W.AddOf (192 * b + x) u iu a ∧ W.H.tcgen05 a = false ∧ W.H.BasePath a e := by
  obtain ⟨v, iv, a', y', g1, g2, g3, g4, g5, g6, g7⟩ := products_heard S TN he c hw hr hn
  obtain ⟨u, iu, a, g, m, d1, d2, -, d3, d4⟩ := loader_heard S TN O g5 g6 (by omega) g4 (by rw [g1]; exact hk) (by rw [g1]; exact hb) (by rw [g1]; exact h5) hx
  exact ⟨u, iu, a, d1, d2, d3.trans (d4.trans g7)⟩
/-- A tile has one number of rows, whoever is told of it. -/
theorem rows_same (S : Sums W) {c c' n n' kd kd' b r r' : Nat} (hk : kd = 1 ∨ kd = 2) (hk' : kd' = 1 ∨ kd' = 2) (h0 : W.Posted c n 0 kd) (h4 : W.Posted c n 4 b) (h5 : W.Posted c n 5 r) (h0' : W.Posted c' n' 0 kd') (h4' : W.Posted c' n' 4 b) (h5' : W.Posted c' n' 5 r') : r = r' := by
  obtain ⟨e, h1⟩ := word_all h0 (x' := 1) (by decide)
  obtain ⟨q, h2⟩ := word_all h0 (x' := 2) (by decide)
  obtain ⟨e', h1'⟩ := word_all h0' (x' := 1) (by decide)
  obtain ⟨q', h2'⟩ := word_all h0' (x' := 2) (by decide)
  obtain ⟨-, a1, a2, rfl⟩ := post_words S h0 hk h1 h2 h4 h5
  obtain ⟨-, b1, b2, rfl⟩ := post_words S h0' hk' h1' h2' h4' h5'
  obtain ⟨rfl, rfl⟩ := Arith.block_one a1 b1 (a2.symm.trans b2)
  rfl
/-- **A loader at the end of a task's steps has been in its loop**, at line 1428, with the task that it has now. -/
theorem came_loop {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 1442) : ∃ m < i, W.pc t m = 1428 ∧ W.ρ t m 9884 = W.ρ t i 9884 ∧ W.ρ t m 9892 = W.ρ t i 9892 := by
  have T := W.way t
  obtain ⟨-, -, p1, c1, h1⟩ := poll1342
  obtain ⟨g1, g2⟩ := at_head W hi.le hpc (by decide) h1 (by decide)
  obtain ⟨m, hm⟩ : ∃ m, i - (1442 - 1429) = m + 1 := ⟨i - 14, by
    have : i - (1442 - 1429) ≠ 0 := fun h0 => by rw [h0] at g1; exact absurd (T.pc0.symm.trans g1) (by rcases T.code.cases with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> decide)
    omega⟩
  rw [hm] at g1 g2
  have hml : m < (W.runs t).length := by omega
  have hpr := came_from W hml g1 (by decide) (by decide) c1
  rw [p1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have k : ∀ v ∈ [9884, 9892, 9895], W.ρ t i v = W.ρ t m v := fun v hv => (g2 v (.inr (by revert v; decide))).trans (keep_ans W hml (by revert v; decide) (.inl (by rcases hpr with h | h <;> rw [h] <;> revert v <;> decide)))
  rcases hpr with h | h
  · exfalso
    obtain ⟨n, -, h0, hs, -, -, h7⟩ := la_words hi hp (by omega)
    obtain ⟨-, -, -, t4, t4'⟩ := loop_tests
    have hc := (took_br hml h t4 t4').1 (by rw [g1]; decide)
    rw [Term.eval, steps_eval, op_eq] at hc
    have hc := ite10 hc
    rw [← k 9895 (by simp)] at hc
    simp only [Term.eval] at hc
    rcases posted_kind h0 h7 with h2 | ⟨-, h2⟩ | ⟨-, h2⟩
    · rw [h2] at hs; exact absurd hs (by decide)
    · rw [h2] at hc; exact absurd hc (by decide)
    · rw [h2] at hc; exact absurd hc (by decide)
  · exact ⟨m, by omega, h, (k _ (by simp)).symm, (k _ (by simp)).symm⟩

/-- **And one in a task of kind 2**: its loader has waited for a mark of the first kind's epilogue on this tile, which had heard them. -/
theorem second_heard (S : Sums W) (TN : ToldAll W) (O : Opened W) {t : Thread k} {i j n b s r x : Nat} {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (c : W.H.tcgen05 e = false) (hw : 8 ≤ wp t) (hr : 3459 ≤ W.pc t i ∧ W.pc t i < 5767 ∨ 6492 ≤ W.pc t i ∧ W.pc t i < 6502) (hn : W.rnd t i = n + 1) (hj : W.Tasked t.1 n 2 b s) (h5 : W.Posted t.1 n 5 r) (hx : x < r) :
    ∃ (u : Thread k) (iu : Nat) (a : W.E), W.AddOf (192 * b + x) u iu a ∧ W.H.tcgen05 a = false ∧ W.H.BasePath a e := by
  obtain ⟨v, iv, a', y', g1, g2, g3, g4, g5, g6, g7⟩ := products_heard S TN he c hw hr hn
  have hiv := ev_len g5
  have hpv := past_of g5
  obtain ⟨n1, b1, b2, -, b4, -⟩ := la_words hiv hpv (by omega)
  obtain rfl : n = n1 := by omega
  rw [g1] at b2 b4
  have hk : W.ρ v iv 9884 = 2 := word_one b2 hj.1
  have hbk : W.ρ v iv 9892 = b := word_one b4 hj.2.1
  obtain ⟨m, m1, m2, m3, m4⟩ := came_loop hiv hpv g2
  obtain ⟨n2, c1, c2, -, c4, -⟩ := la_words (show m < (W.runs v).length by omega) (hpv.mono m1.le) (by omega)
  rw [m3, hk] at c2
  rw [m4, hbk] at c4
  obtain ⟨s2, c3⟩ := word_all c2 (x' := 3) (by decide)
  obtain ⟨n', u, iu, w, g, m', yu, e1, -, -, e2, e3, e4, e5, e6, -, e7, e8⟩ := slice_known S TN O g5 g6 m1.le (by omega) c1 ⟨c2, c4, c3⟩ (r := 0) (by decide)
  obtain ⟨r', f1⟩ := word_all e1.1 (x' := 5) (by decide)
  obtain rfl := rows_same S (.inr rfl) (.inl rfl) hj.1 hj.2.1 h5 e1.1 e1.2.1 f1
  obtain ⟨u', iu', a, d1, d2, d3⟩ := first_heard S TN O e5 e6 (by omega) (by omega) e3 e1.1 e1.2.1 f1 hx
  exact ⟨u', iu', a, d1, d2, d3.trans ((e7.trans e8).trans g7)⟩
end World
end Lachesis.MegaMoeEightGpus
