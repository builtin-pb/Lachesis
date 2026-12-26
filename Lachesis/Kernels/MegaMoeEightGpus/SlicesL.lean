import Kernels.MegaMoeEightGpus.Slices

/-! # What the tokens' loader has waited for before its loop

A tile's rows (1342) in a task of an expert's first product; the 48 slices of the shared expert's tile (1348) in one of its second. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem gate_edges : predT 1350 = [1337, 1344, 1349] ∧ predT 1345 = [1335] ∧ (cutOf 1350).isSome ∧ (cutOf 1345).isSome ∧ headOf 1337 ≤ 1335 ∧ headOf 1344 ≤ 1337 ∧ headOf 1349 = 1345 ∧ domOk 1350 [(1351, 1450)] = true := by decide +kernel
theorem gate_tests : (line 1335 = (some (1011, true), .bra 1345) ∧ look (bankAt 1335) 1011 = some (.binary (.setp .eq 32 false) (.var 9884) (.lit 4))) ∧ line 1337 = (some (1012, true), .bra 1350) ∧ look (bankAt 1337) 1012 = some (.binary (.setp .ne 32 false) (.var 9884) (.lit 1)) := by decide +kernel
theorem line1348 : (rd (bankAt 1348) (.disp 1021 64 0)).any (fun t => sameT (strip t) (strip (countA 9892))) = true := by decide +kernel
theorem fence_lines : line 1343 = (none, .fence (.proxy (.sp .global))) ∧ line 1349 = (none, .fence (.proxy (.sp .global))) := by decide +kernel

namespace World
/-- **How a loader came past its gate**: in a task of kind 1 by way of 1344, in one of kind 4 by way of 1349, with the task that it has now. -/
theorem came_gate {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 1350 ≤ W.pc t i ∧ W.pc t i < 1450) :
    ∃ m < i, (W.ρ t i 9884 = 1 → W.pc t m = 1344) ∧ (W.ρ t i 9884 = 4 → W.pc t m = 1349) ∧ W.ρ t m 9884 = W.ρ t i 9884 ∧ W.ρ t m 9892 = W.ρ t i 9892 ∧ W.ρ t m 10404 = W.ρ t i 10404 := by
  have T := W.way t
  obtain ⟨p1, p4, c1, c4, h1, h2, h3, hd⟩ := gate_edges
  obtain ⟨⟨t1, t1'⟩, t2, t2'⟩ := gate_tests
  have back : ∀ {m q}, W.pc t m = q → 0 < q ∧ q < 6503 → ∃ m', m = m' + 1 := fun {m q} g gq => by
    cases m with
    | zero => rcases T.code.cases with ⟨-, h0⟩ | ⟨-, h0⟩ <;> (have h1 := T.pc0; rw [h0] at h1; rw [show (W.st t 0).pc = q from g] at h1; omega)
    | succ m' => exact ⟨m', rfl⟩
  obtain ⟨j, g1, g2, g3⟩ : ∃ j ≤ i, W.pc t j = 1350 ∧ ∀ m, j ≤ m → m ≤ i → 1350 ≤ W.pc t m ∧ W.pc t m < 1450 := by
    rcases Nat.lt_or_eq_of_le h.1 with h0 | h0
    · obtain ⟨j, g1, g2, g3⟩ := T.since_dom hd hi.le (winOne.2 (show 1351 ≤ W.pc t i ∧ W.pc t i < 1450 by omega)) (show W.pc t i < tlen by unfold tlen; omega)
      have g2 : W.pc t j = 1350 := g2
      exact ⟨j, g1.le, g2, fun m h1 h2 => by
        rcases Nat.lt_or_eq_of_le h1 with h3 | rfl
        · have : 1351 ≤ W.pc t m ∧ W.pc t m < 1450 := winOne.1 (g3 m h3 h2); omega
        · omega⟩
    · exact ⟨i, le_rfl, h0.symm, fun m h1 h2 => (by obtain rfl : m = i := (by omega); exact h)⟩
  obtain ⟨m, rfl⟩ := back g2 (by omega)
  have hm : m < (W.runs t).length := by omega
  have hpr := came_from W hm g2 (by decide) (by decide) c1
  rw [p1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have keep : ∀ {K x}, x < 8 → (K = 1223 ∨ K = 1224 ∨ K = 1288) → W.ρ t i (ans K x) = W.ρ t m (ans K x) := fun {K x} hx hK => T.hold_ans hx (by unfold len; omega) (by omega) hi.le fun q h1 h2 h3 => by
    change W.pc t q = K at h3
    rcases Nat.lt_or_eq_of_le h1 with h4 | rfl
    · have := g3 q h4 h2.le; omega
    · omega
  have e1 := keep (K := 1223) (x := 0) (by decide) (by decide)
  have e2 := keep (K := 1224) (x := 0) (by decide) (by decide)
  have e3 := keep (K := 1288) (x := 0) (by decide) (by decide)
  change W.ρ t i 9884 = W.ρ t m 9884 at e1
  -- the block before, and its number
  have prev : ∀ {p H q : Nat}, W.pc t m = p → headOf p = H → H ≤ p → p < tlen → 1300 < H → predT H = [q] → (cutOf H).isSome → 1300 < q → ∃ a, a < (W.runs t).length ∧ W.pc t a = q ∧ W.pc t (a + 1) = H ∧ W.ρ t m 9884 = W.ρ t a 9884 := fun {p H q} g gh gl gt g13 gp gc gq => by
    have ex : ∃ d, W.pc t d = H ∧ d ≤ m ∧ W.ρ t m 9884 = W.ρ t d 9884 := by
      rcases Nat.lt_or_eq_of_le gl with h0 | rfl
      · obtain ⟨a1, a2⟩ := at_head W hm.le g (by unfold tlen at gt; unfold len; omega) gh h0
        exact ⟨_, a1, Nat.sub_le .., a2 9884 (.inr (by unfold ans; omega))⟩
      · exact ⟨m, g, le_rfl, rfl⟩
    obtain ⟨d, d1, d2, d3⟩ := ex
    obtain ⟨a, rfl⟩ := back d1 ⟨by omega, by unfold tlen at gt; omega⟩
    have ha := came_from W (show a < (W.runs t).length by omega) d1 (by omega) (by omega) gc
    rw [gp, List.mem_singleton] at ha
    exact ⟨a, by omega, ha, d1, d3.trans (keep_ans W (by omega) (by decide) (.inl (by rw [ha]; unfold ans; omega)))⟩
  refine ⟨m, by omega, fun hk => ?_, fun hk => ?_, e1.symm, e2.symm, e3.symm⟩ <;> rw [e1] at hk <;> rcases hpr with h | h | h
  · have := (took_br hm h t2 t2').1 (by rw [g2]; decide)
    simp only [Term.eval, hk] at this; exact absurd (by decide) this
  · exact h
  · exfalso
    obtain ⟨a, a0, a1, a2, a3⟩ := prev h h3 (by decide) (by decide) (by decide) p4 c4 (by decide)
    have := (took_br a0 a1 t1 t1').1 (by rw [a2]; decide)
    rw [a3] at hk
    simp only [Term.eval, hk] at this; exact absurd (by decide) this
  · exfalso
    have := T.passed1 (i := m) (p := 1337) (q := 1335) (r := 1011) (u := 1345) hm.le h (by decide) h1 (by decide) t1 t1' (by decide)
    simp only [Term.eval, hk] at this; exact absurd this (by decide)
  · exfalso
    have := T.passed1 (i := m) (p := 1344) (q := 1337) (r := 1012) (u := 1350) hm.le h (by decide) h2 (by decide) t2 t2' (by decide)
    simp only [Term.eval, hk] at this; exact absurd this (by decide)
  · exact h

/-- A fence that a thread has passed. -/
theorem fenced {t : Thread k} {m i j : Nat} {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (hm : m < i) (hl : line (W.pc t m) = (none, .fence (.proxy (.sp .global)))) : ∃ g, W.H.ev g = .own t (t, m) 0 (.fence (.proxy (.sp .global))) := by
  have hi := ev_len he
  exact fenced_at (by omega) (past_of he m hm) hl

/-- **What a loader has read at 1348**: 48, on its task's tile. -/
theorem poll_count (S : Sums W) (TN : ToldAll W) (O : Opened W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hpc : W.pc t i = 1348) (hb : W.ρ t i 9892 < 270) :
    ∃ (e : W.E) (n : Nat) (c : Cond), W.H.ev e = .own t (t, i) 1 (.acc ⟨MegaMoeEightGpus.bytesOf k k.r (21009152 + 4 * W.ρ t i 9892) 4, .read (.strong .acquire .gpu) (.wait c) (.num n)⟩) ∧ n % 2 ^ 32 = 48 := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hp0 := hp.mono (Nat.le_succ i)
  obtain ⟨tm, h5, h6⟩ := (Option.any_eq_true _ _).1 line1348
  have ha : (W.st t i).val (env k t) (.disp 1021 64 0) = some (C.buffer k.r k.r + (21009152 + 4 * W.ρ t i 9892)) := by
    rw [rd_ok N.win N.lt32 N.on.2 (a := .disp 1021 64 0) (by rw [show (W.st t i).pc = 1348 from hpc]; exact h5), ← strip_eval, sameT_eq h6, strip_eval, countA_eval rfl (by omega) (buf_at hi.le hp0 (by omega) (show W.pc t i < tlen by unfold tlen; omega)) (buf_room W W.set.gpu).2.1]
  have hln := (congrArg line hpc).trans l1348
  have hB := buf_room W W.set.gpu
  have hv : Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := poll_valid hi hp0 (by omega) hln ⟨_, ha, k.r, W.set.gpu, by omega, by unfold At.size; omega, by have := hB.2.2; show (_ + _) % 4 = 0; omega, by decide⟩
  have hy : ((.disp 1021 64 0, 4) : Src Nat × Nat) ∈ gtaps (line (W.pc t i)).2 := by rw [hpc, l1348]; exact .head _
  obtain ⟨S', f, ⟨c, u0, u1, pk, hrec, hev, hst⟩, hf, -⟩ := polled hi hv (by rw [hpc]; decide) hy rfl ha (by show _ + 4 ≤ At.size; unfold At.size; omega) (by decide) (by decide) (by show (_ + _) % 4 = 0; omega)
  have hf := hf hpc
  obtain ⟨e, he⟩ : ∃ e, W.H.ev e = .own t (t, i) 1 (.acc ⟨MegaMoeEightGpus.bytesOf k k.r (21009152 + 4 * W.ρ t i 9892) 4, .read (.strong .acquire .gpu) (.wait c) u1⟩) :=
    hp i (Nat.lt_succ_self i) ((own_of (runs := W.X.all) hrec).2 (by rfl) : ownAt W.X.all t i 1 0 = some _)
  have hT : (21009152, 21013472, 4, 5176, 1348) ∈ wordsT := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  obtain ⟨n, h1, -⟩ := (word_chain S TN O hT (a := 21009152 + 4 * W.ρ t i 9892) (by omega) (by omega) (by omega)).told W.ha (no_init W) (P := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) e (poll_sees S TN O hT (by omega) (by omega) (by omega) he)
  obtain rfl : u1 = .num n := by simpa [Exec.rv, Exec.acc?, he, Op.rv?, Op.mapR] using h1
  have hans : c.eval (.num n) = some true := by simpa [Op.answers] using W.ha.blocks_answers he rfl
  rw [hev, Option.some.injEq, beq_iff_eq, hf, op_ne] at hans
  have := ite01 hans
  exact ⟨e, n, c, he, by omega⟩

/-- **In a task of the shared expert's second product a loader has heard, before its loop, of every slice of its tile**: of the add at line 5176 of each, by both blocks; and has fenced the device's memory since. -/
theorem shared_heard (S : Sums W) (TN : ToldAll W) (O : Opened W) {t : Thread k} {i n b s j' : Nat} {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j' y) (hc : W.H.tcgen05 e = false) (hpc : 1350 ≤ W.pc t i ∧ W.pc t i < 1450) (hn : W.rnd t i = n + 1) (hb : W.Tasked t.1 n 4 b s) {s' r : Nat} (hs : s' < 24) (hr : r < 2) :
    ∃ (n' : Nat) (u : Thread k) (iu : Nat) (a g : W.E) (m : Nat) (yu : Ev Loc), W.Tasked u.1 n' 3 b s' ∧ rk u = r ∧ wp u = 8 ∧ W.rnd u iu = n' + 1 ∧ W.pc u iu = 5176 ∧ W.H.ev a = .own u (u, iu) 0 yu ∧ W.H.tcgen05 a = false ∧ W.H.ev g = .own t (t, m) 0 (.fence (.proxy (.sp .global))) ∧ W.H.BasePath a g ∧ W.H.BasePath g e := by
  have hi := ev_len he
  have hp := past_of he
  obtain ⟨n0, a1, a2, a3, a4, -⟩ := la_words hi hp (by omega)
  obtain rfl : n = n0 := by omega
  have hk : W.ρ t i 9884 = 4 := word_one a2 hb.1
  have hbk : W.ρ t i 9892 = b := word_one a4 hb.2.1
  have hb11 : b < 11 := by rcases tasked_low hb with h | h | h | h | h <;> omega
  obtain ⟨m, m1, -, m2, m3, m4, -⟩ := came_gate hi hp hpc
  have m2 := m2 hk
  have hml : m < (W.runs t).length := by omega
  obtain ⟨g1, g2, g3, -⟩ := (W.way t).at_ (q := 1348) hml.le (show (W.st t m).pc = 1349 from m2) (by decide) (by rw [gate_edges.2.2.2.2.2.2.1]; decide) (by decide)
  have g2 : W.pc t (m - 1) = 1348 := g2
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel] at g2
  have e1 : W.ρ t (m' + 1) 9892 = W.ρ t m' 9892 := keep_ans W (by omega) (by decide) (.inl (by rw [g2]; decide))
  have e2 : W.ρ t m' 9892 = b := by rw [← e1, m4, hbk]
  obtain ⟨q, x, c, q1, q2⟩ := poll_count S TN O (i := m') (by omega) (hp.mono (by omega)) g2 (by omega)
  rw [e2] at q1
  obtain ⟨a, u, iu, ⟨f1, f2, -, ⟨n', f3, f4⟩, v, f5⟩, f6, f7⟩ := all_counted S TN O (by omega) q1 q2 hs hr
  obtain ⟨g, hg⟩ := fenced he m1 ((congrArg line m2).trans fence_lines.2)
  exact ⟨n', u, iu, a, g, m' + 1, _, f4, f6, f2, f3, f1, f5, by simp [Exec.tcgen05, f5], hg, f7.trans (path q1 hg (.inl (Nat.lt_succ_self m')) (by simp [Exec.tcgen05, q1]) (by simp [Exec.tcgen05, hg])), path hg he (.inl m1) (by simp [Exec.tcgen05, hg]) hc⟩
end World
end Lachesis.MegaMoeEightGpus
