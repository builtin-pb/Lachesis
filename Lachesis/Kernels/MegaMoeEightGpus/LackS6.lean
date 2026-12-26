import Kernels.MegaMoeEightGpus.LackS3
import Kernels.MegaMoeEightGpus.LackS5

/-! # Whom the waits for a tile's slices lack: an epilogue that has not marked the slice, or a scheduler with tickets of the shared expert's left -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u v : Thread k} {i j n : Nat}

/-- Two bits that are up are none when turned over. -/
theorem pair_up {X j : Nat} (h24 : j < 24) (h0 : X.testBit (2 * j) = true) (h1 : X.testBit (2 * j + 1) = true) :
    AluOp.apply (.setp .ne 64 false) [AluOp.apply (.and 64) [AluOp.apply (.shr 64 false) [AluOp.apply (.xor 64) [X, 281474976710655], AluOp.apply (.shl 32) [j, 1]], 3], 0] = 0 := by
  rw [op_shl _ _ _ (by decide) (by decide), show j * 2 ^ 1 % 2 ^ 32 = 2 * j by omega, op_shr _ _ _ (by omega) (by omega), op_and, and_three, op_xor, show (281474976710655 : Nat) = 2 ^ 48 - 1 by rfl]
  have b : ∀ i < 2, (((X ^^^ (2 ^ 48 - 1)) % 2 ^ 64) % 2 ^ 64 / 2 ^ (2 * j)).testBit i = false := fun i hi => by
    rw [Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    have : X.testBit (i + 2 * j) = true := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · rwa [Nat.zero_add]
      · rwa [Nat.add_comm]
    simp [this, show i + 2 * j < 48 by omega]
  have e : ((X ^^^ (2 ^ 48 - 1)) % 2 ^ 64) % 2 ^ 64 / 2 ^ (2 * j) % 4 = 0 := by
    have : ((X ^^^ (2 ^ 48 - 1)) % 2 ^ 64) % 2 ^ 64 / 2 ^ (2 * j) % 2 ^ 2 = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
      by_cases hi : i < 2
      · rw [b i hi, Bool.and_false]
      · simp [hi]
    exact this
  rw [e]; decide

theorem fork_sole : soleOk 5165 5171 = true := by decide +kernel
theorem mark_once : onceOk 3436 [5183] [(5184, 5189), (3428, 3437)] = true := by decide +kernel

namespace World
/-- **A slice of an expert's tile is marked once by each block of its pair.** -/
theorem marked_once (S : Sums W) (O : Opened W) {b s : Nat} {w w' : W.E} {u u' : Thread k} {m m' : Nat} (h : W.MarkAt b s w u m) (h' : W.MarkAt b s w' u' m') (hr : rk u = rk u') : w = w' := by
  obtain ⟨a1, a2, -, ⟨n, a3, a4⟩, v, a5⟩ := h
  obtain ⟨b1, b2, -, ⟨n', b3, b4⟩, v', b5⟩ := h'
  obtain ⟨c1, rfl⟩ := job_once (uses_all W) S O a4 b4 (by decide)
  have hc : u.1 = u'.1 := Fin.ext (by unfold ld at c1; unfold rk at hr; omega)
  have hm : Mate u u' := ⟨hc, a2.trans b2.symm⟩
  have fork : ∀ {x : Thread k} {q : Nat}, q < (W.runs x).length → W.pc x q = 5183 → W.pc x (q - 6) = 5171 := fun {x q} h1 h2 => by
    obtain ⟨-, -, -, -, -, k5, k6, -, k8⟩ := kind_split
    obtain ⟨-, g1, -⟩ := to_head W h1.le h2 (by decide)
    rw [k6] at g1
    obtain ⟨y, hy⟩ : ∃ y, q - (5183 - 5178) = y + 1 := ⟨q - 6, by
      have h0 : q - (5183 - 5178) ≠ 0 := fun h0 => by
        rw [h0] at g1
        rcases Epi.start_pc (W := W) (t := x) with h | h <;> rw [h] at g1 <;> cases g1
      omega⟩
    rw [hy] at g1
    have := came_from W (show y < _ by omega) g1 (by decide) (by decide) k8
    rw [k5, List.mem_singleton] at this
    rwa [show q - 6 = y by omega]
  obtain rfl := soles hm (by have := ev_len a5; omega) (by have := ev_len b5; omega) (fork (ev_len a5) a1) (fork (ev_len b5) b1) (W.clean ((past_of a5).mono (Nat.sub_le _ _))) (W.clean ((past_of b5).mono (Nat.sub_le _ _))) fork_sole fork_sole
  have hK := epi_lp (t := u) (by omega)
  have a3 : cnt (W.st u) (lp u).K m = n + 1 := a3
  have b3 : cnt (W.st u) (lp u).K m' = n + 1 := b3
  obtain rfl : m = m' := (W.way u).once_eq mark_once (ev_len a5) (ev_len b5) (by rw [show (W.st u m).pc = 5183 from a1]; exact .head _) (by rw [show (W.st u m').pc = 5183 from b1]; exact .head _) (by rw [← hK]; omega)
  obtain ⟨_, _, rc, e, hr, hx⟩ := own_pos a5
  cases e
  have hv := valid_of_ev a5 (by simp) hr
  obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hx
  have hl := (congrArg line a1).trans line5183.1
  obtain ⟨told, pick, hs⟩ := (W.nx hr).step_of (show line (W.st u m).pc = _ from hl) hv
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨_, -, ls, g2, ys, -, _, -, rfl, -⟩ := hs
  have hlen : ls.length = 1 := by
    simp only [Env.elems, List.range_one, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at g2
    obtain ⟨_, -, _, -, _, rfl, rfl⟩ := g2; rfl
  obtain ⟨l, rfl⟩ := List.length_eq_one_iff.1 hlen
  exact own_one hr (y := _) (by rfl) a5 b5

/-- **A loader waits for the marks of a slice**: an epilogue of the pair that has the slice's task is not through that round. -/
theorem lack_slice (S : W.Stuck) (h : W.Rests t i) (hpc : W.pc t i = 1387) :
    ∃ n b s, W.rnd t i = n + 1 ∧ W.Tasked t.1 n 2 b s ∧ ∃ u iu n' s', W.Real u iu ∧ W.InLoop u iu ∧ 8 ≤ wp u ∧ W.Tasked u.1 n' 1 b s' ∧ (W.rnd u iu ≤ n' ∨ W.rnd u iu = n' + 1 ∧ W.pc u iu ≠ 3436) := by
  classical
  have T : Sums W := S.tot.toSums
  have O := S.opened
  obtain ⟨hi, hp, hv⟩ := rest_valid h
  obtain ⟨_, _, hh, -⟩ := id h
  -- its task is of an expert's second product
  obtain ⟨n, a1, a2, a3, a4, -, a7⟩ := la_words hi hp (by omega)
  have hk : W.ρ t i 9884 = 2 := by
    obtain ⟨⟨q1, q2⟩, -⟩ := loop_tests
    have e := (W.way t).passed1 hi.le (show (W.st t i).pc = 1387 from hpc) (by decide) (q := 1381) (by decide +kernel) (by decide) q1 q2 (by decide)
    simp only [Term.eval, op_ne] at e
    have e := ite01 e
    have := (by decide : ∀ x ∈ sorts, x < 2 ^ 32) _ a3
    omega
  rw [hk] at a2
  obtain ⟨s, c3⟩ := word_all a2 (x' := 3) (by decide)
  have hT : W.Tasked t.1 n 2 (W.ρ t i 9892) s := ⟨a2, a4, c3⟩
  have hb := tile_low T hT (by decide)
  have hj : W.ρ t i 119969 < 24 := by
    have h1 := step_low hi.le (by omega)
    rcases posted_kind a2 a7 with h | ⟨h, -⟩ | ⟨-, h⟩
    · omega
    · omega
    · rw [h] at h1; omega
  refine ⟨n, _, s, a1, hT, ?_⟩
  generalize hbb : W.ρ t i 9892 = b at *
  generalize hjj : W.ρ t i 119969 = j at *
  -- its poll
  have N := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨tm, h5, h6⟩ := (Option.any_eq_true _ _).1 line1387.1
  have ha : (W.st t i).val (env k t) (.disp 1049 64 0) = some (C.buffer k.r k.r + (8426240 + 8 * b)) := by
    rw [rd_ok N.win N.lt32 N.on.2 (a := .disp 1049 64 0) (by rw [show (W.st t i).pc = 1387 from hpc]; exact h5), ← strip_eval, sameT_eq h6, strip_eval, markA_eval hbb hb (buf_at hi.le hp (by omega) (show W.pc t i < tlen by unfold tlen; omega)) (buf_room W W.set.gpu).2.1]
  have hy : ((.disp 1049 64 0, 8) : Src Nat × Nat) ∈ gtaps (line (W.pc t i)).2 := by rw [hpc, l1387]; exact .head _
  obtain ⟨S', f, ⟨c, u0, u1, pk, hrec, hev, -⟩, -, hf⟩ := polled hi hv (by rw [hpc]; decide) hy rfl ha (by show _ + 8 ≤ At.size; unfold At.size; omega) (by decide) (by decide) (by show (_ + _) % 8 = 0; omega)
  obtain ⟨m, hm, hf, -⟩ := hf hpc
  have h52 : (W.st t i).regs 1052 = some 0 := by
    rw [N.on.2 (show look (bankAt (W.st t i).pc) 1052 = _ by rw [show (W.st t i).pc = 1387 from hpc]; exact line1387.2)]
    simp only [Term.eval]
    rw [hbb, over640 _ hb]; rfl
  obtain rfl : m = 281474976710655 := by rw [hm, h52]; decide
  obtain ⟨-, x, hv', hne⟩ := hh.poll hrec
  rw [byte_words W W.set.gpu] at hv'
  -- what the word holds: the marks' bits
  have hW : (8426240, 8431360, 8, 5183, 1387) ∈ wordsT := .tail _ (.tail _ (.head _))
  let On (x : W.E) (q : Nat) : Prop := ∃ s u m, W.MarkAt b s x u m ∧ 2 * s + rk u = q
  have on1 : ∀ {x y q}, On x q → On y q → x = y := fun ⟨s, u, m, h1, h2⟩ ⟨s', u', m', h3, h4⟩ => by
    have r1 := rk_lt u; have r2 := rk_lt u'
    obtain rfl : s = s' := by omega
    exact marked_once T O h1 h3 (by omega)
  obtain ⟨A, z, hA, rfl, hz⟩ := word_end S h (fun hz ha ht => poll_late S hW (by omega) (by omega) (by omega) hh hrec hz ha ht) hW (b0 := 8426240 + 8 * b) (by omega) (by omega) (by omega) hv'
    (Q := fun B z => ∀ q < 48, z.testBit q = true ↔ ∃ x ∈ B, On x q) (fun q _ => by simp) (fun {x B z} hx hxB _ ih q hq => by
      obtain ⟨s, u, m, hM⟩ := upd_mark T hb hx
      obtain ⟨v, hev⟩ := hM.2.2.2.2
      have e1 : W.makes x z = AluOp.apply (.xor 64) [z % 2 ^ 64, 2 ^ (2 * s + rk u)] % 2 ^ 64 := by unfold makes; rw [hev]; rfl
      have e2 : (W.makes x z).testBit q = (z.testBit q ^^ decide (2 * s + rk u = q)) := by
        rw [e1, op_xor, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
        simp [show q < 64 by omega]
      rw [e2]
      by_cases hs : 2 * s + rk u = q
      · have hox : On x q := ⟨s, u, m, hM, hs⟩
        have h0 : z.testBit q = false := by
          rw [Bool.eq_false_iff]; intro h
          obtain ⟨y, hy, hoy⟩ := (ih q hq).1 h
          exact hxB (on1 hox hoy ▸ hy)
        rw [h0, decide_eq_true hs]
        exact ⟨fun _ => ⟨x, Finset.mem_insert_self _ _, hox⟩, fun _ => rfl⟩
      · rw [decide_eq_false hs, Bool.xor_false, ih q hq]
        refine ⟨fun ⟨y, hy, hoy⟩ => ⟨y, Finset.mem_insert_of_mem hy, hoy⟩, fun ⟨y, hy, hoy⟩ => ?_⟩
        rcases Finset.mem_insert.1 hy with rfl | hy
        · obtain ⟨s', u', m', hM', hs'⟩ := hoy
          obtain ⟨v', hev'⟩ := hM'.2.2.2.2
          rw [hev] at hev'
          obtain ⟨rfl, rfl⟩ : u = u' ∧ m = m' := by injection hev' with a b; simp at a b; exact ⟨a, b.2⟩
          obtain ⟨n1, k1, k2⟩ := hM.2.2.2.1
          obtain ⟨n2, k3, k4⟩ := hM'.2.2.2.1
          obtain rfl : n1 = n2 := by omega
          obtain rfl := post_pair T k2.2.2 k4.2.2 rfl
          exact absurd hs' hs
        · exact ⟨y, hy, hoy⟩)
  -- one of the slice's two is not there
  obtain ⟨r, hr, hno⟩ : ∃ r < 2, ¬∃ w u m, rk u = r ∧ W.MarkAt b j w u m := by
    by_contra hall
    push Not at hall
    have up : ∀ r < 2, z.testBit (2 * j + r) = true := fun r hr => by
      obtain ⟨w, u, m, h1, h2⟩ := hall r hr
      obtain ⟨v, hev⟩ := h2.2.2.2.2
      exact (hz _ (by omega)).2 ⟨w, (hA w).2 ⟨u, m, _, _, _, _, h2.1, hev⟩, j, u, m, h2, by rw [h1]⟩
    refine hne ?_
    rw [hev, hf, hjj, pair_up hj (up 0 (by decide)) (up 1 (by decide))]; rfl
  -- its task was drawn before the gate was passed, and told
  obtain ⟨hB, hd⟩ := firsts_drawn S hT
  have hlm : 12 * b + j % 12 < Arith.lim (blksOf k C (loopOf 1)) false := by
    change _ < 12 * expertBlks k C; omega
  obtain ⟨t0, n', -, h0, hT'⟩ := drawn_told S (kd := 1) (c := 12 * b + j % 12) (q := j / 12) (.inl rfl) (by omega) (lt_of_lt_of_le (by omega) (hd (j / 12) (by omega))) hlm
  rw [show (12 * b + j % 12) / 12 = b by omega, show sliceOf false (j / 12) (12 * b + j % 12) = j by unfold sliceOf wide_; simp; omega] at hT'
  rcases told_made S h0 (.inl rfl) hT' hr with ⟨w, u, m, h1, h2, -⟩ | ⟨u, iu, g1, g2, g3, g4, g5⟩
  · exact absurd ⟨w, u, m, h1, h2 rfl⟩ hno
  · exact ⟨u, iu, n', j, g1, g2, g3, g4, g5⟩

/-- **A loader waits for the shared expert's counts of a tile**: an epilogue has not counted a slice, or a scheduler waits in the first loop. -/
theorem lack_count (S : W.Stuck) (h : W.Rests t i) (hpc : W.pc t i = 1348) :
    ∃ n b s, W.rnd t i = n + 1 ∧ W.Tasked t.1 n 4 b s ∧ ((∃ u iu n' s', W.Real u iu ∧ W.InLoop u iu ∧ 8 ≤ wp u ∧ W.Tasked u.1 n' 3 b s' ∧ (W.rnd u iu ≤ n' ∨ W.rnd u iu = n' + 1 ∧ W.pc u iu ≠ 3436)) ∨
      ∃ v iv, W.Rests v iv ∧ wp v = 7 ∧ rk v = 0 ∧ W.pc v iv = 1137) := by
  classical
  have T : Sums W := S.tot.toSums
  have O := S.opened
  obtain ⟨hi, hp, hv⟩ := rest_valid h
  obtain ⟨_, _, hh, -⟩ := id h
  obtain ⟨n, a1, a2, a3, a4, -⟩ := la_words hi hp (by omega)
  have hk : W.ρ t i 9884 = 4 := by
    obtain ⟨⟨q1, q2⟩, -⟩ := gate_tests
    obtain ⟨-, p4, c4, -⟩ := gate_edges
    obtain ⟨g1, -, g3, g4⟩ := to_head W hi.le hpc (by decide)
    rw [show headOf 1348 = 1345 by decide +kernel] at g1 g3 g4
    have g5 : W.pc t (i - 3) = 1345 := by have := g3 (i - 3) (by omega) (by omega); rw [this]; omega
    have h3 : 0 < i - 3 := Nat.pos_of_ne_zero fun h0 => by
      rw [h0] at g5
      rcases (W.way t).code.cases with ⟨-, h⟩ | ⟨-, h⟩ <;> (have e : W.pc t 0 = _ := (W.way t).pc0; rw [h, g5] at e; cases e)
    obtain ⟨m, hm⟩ : ∃ m, i - 3 = m + 1 := ⟨i - 4, by omega⟩
    rw [hm] at g5
    have hml : m < (W.runs t).length := by omega
    have h1 := came_from W hml g5 (by decide) (by decide) gate_edges.2.2.2.1
    rw [gate_edges.2.1, List.mem_singleton] at h1
    have e := (took_br hml h1 q1 q2).1 (by rw [g5]; decide)
    simp only [Term.eval, op_eq] at e
    have e := ite10 e
    have e2 : W.ρ t i 9884 = W.ρ t m 9884 := (W.way t).hold_ans (K := 1223) (k := 0) (by decide) (by decide) (by omega) hi.le fun q h1' h2' h3' => by
      have h3' : W.pc t q = 1223 := h3'
      rcases Nat.lt_or_eq_of_le h1' with h4 | rfl
      · have := g3 q (by omega) h2'.le; omega
      · omega
    have := (by decide : ∀ x ∈ sorts, x < 2 ^ 32) _ a3
    rw [e2] at this ⊢; omega
  rw [hk] at a2
  obtain ⟨s, c3⟩ := word_all a2 (x' := 3) (by decide)
  have hT : W.Tasked t.1 n 4 (W.ρ t i 9892) s := ⟨a2, a4, c3⟩
  have hb := tile_low T hT (by decide)
  have hB : W.ρ t i 9892 < sharedBlks k := by rcases job_is T hT (by decide) with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ <;> first | exact h | cases h
  refine ⟨n, _, s, a1, hT, ?_⟩
  generalize hbb : W.ρ t i 9892 = b at *
  have N := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨tm, h5, h6⟩ := (Option.any_eq_true _ _).1 line1348
  have ha : (W.st t i).val (env k t) (.disp 1021 64 0) = some (C.buffer k.r k.r + (21009152 + 4 * b)) := by
    rw [rd_ok N.win N.lt32 N.on.2 (a := .disp 1021 64 0) (by rw [show (W.st t i).pc = 1348 from hpc]; exact h5), ← strip_eval, sameT_eq h6, strip_eval, countA_eval hbb hb (buf_at hi.le hp (by omega) (show W.pc t i < tlen by unfold tlen; omega)) (buf_room W W.set.gpu).2.1]
  have hy : ((.disp 1021 64 0, 4) : Src Nat × Nat) ∈ gtaps (line (W.pc t i)).2 := by rw [hpc, l1348]; exact .head _
  obtain ⟨S', f, ⟨c, u0, u1, pk, hrec, hev, -⟩, hf, -⟩ := polled hi hv (by rw [hpc]; decide) hy rfl ha (by show _ + 4 ≤ At.size; unfold At.size; omega) (by decide) (by decide) (by show (_ + _) % 4 = 0; omega)
  have hf := hf hpc
  have hb11 : b < 270 := by have := (shared_few W.set).2.2; omega
  obtain ⟨-, x, hv', hne⟩ := hh.poll hrec
  rw [byte_words W W.set.gpu] at hv'
  have hW : (21009152, 21013472, 4, 5176, 1348) ∈ wordsT := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  obtain ⟨A, z, hA, rfl, hz⟩ := word_end S h (fun hz ha ht => poll_late S hW (by omega) (by omega) (by omega) hh hrec hz ha ht) hW (b0 := 21009152 + 4 * b) (by omega) (by omega) (by omega) hv'
    (Q := fun B z => z = B.card % 2 ^ 32) rfl (fun {x B z} hx hxB _ ih => by
      obtain ⟨s, u, m, hM⟩ := upd_count T hb hx
      obtain ⟨v, hev⟩ := hM.2.2.2.2
      have e1 : W.makes x z = AluOp.apply (.add 32) [z % 2 ^ 32, 1] % 2 ^ 32 := by unfold makes; rw [hev]; rfl
      rw [e1, op_add, ih, Finset.card_insert_of_notMem hxB]; omega)
  -- one of the 48 is not there
  obtain ⟨s1, hs1, r, hr, hno⟩ : ∃ s1 < 24, ∃ r < 2, ¬∃ w u m, rk u = r ∧ W.CountAt b s1 w u m := by
    by_contra hall
    push Not at hall
    have pick : ∀ a : A, ∃ x : Nat × Nat, (x.1 < 24 ∧ x.2 < 2) ∧ ∃ u m, W.CountAt b x.1 a.1 u m ∧ rk u = x.2 := fun a => by
      obtain ⟨s, u, m, hM⟩ := upd_count T hb ((hA a.1).1 a.2)
      exact ⟨(s, rk u), ⟨hM.2.2.1, rk_lt u⟩, u, m, hM, rfl⟩
    choose g g1 g2 using pick
    have inj : Function.Injective g := fun a a' haa => by
      obtain ⟨u, m, hM, hu⟩ := g2 a
      obtain ⟨u', m', hM', hu'⟩ := g2 a'
      rw [← haa] at hM' hu'
      exact Subtype.ext (counted_once T O hM hM' (hu.trans hu'.symm))
    have img : Finset.univ.image g = Finset.range 24 ×ˢ Finset.range 2 := by
      ext ⟨s, r⟩
      rw [Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      constructor
      · rintro ⟨a, -, ha⟩; have := g1 a; rw [ha] at this; exact this
      · rintro ⟨h1, h2⟩
        obtain ⟨w, u, m, h3, h4⟩ := hall s h1 r h2
        obtain ⟨v, hev⟩ := h4.2.2.2.2
        have hw : w ∈ A := (hA w).2 ⟨u, m, _, _, _, _, h4.1, hev⟩
        refine ⟨⟨w, hw⟩, Finset.mem_univ _, ?_⟩
        obtain ⟨u', m', hM', hu'⟩ := g2 ⟨w, hw⟩
        obtain ⟨v', hev'⟩ := hM'.2.2.2.2
        have hev' : W.H.ev w = _ := hev'
        rw [hev] at hev'
        obtain ⟨rfl, rfl⟩ : u = u' ∧ m = m' := by injection hev' with a b; simp at a b; exact ⟨a, b.2⟩
        obtain ⟨n1, k1, k2⟩ := h4.2.2.2.1
        obtain ⟨n2, k3, k4⟩ := hM'.2.2.2.1
        obtain rfl : n1 = n2 := by omega
        have := post_pair T k2.2.2 k4.2.2 rfl
        exact Prod.ext this.symm (hu'.symm.trans h3)
    have hc : A.card = 48 := by
      have h1 := congrArg Finset.card img
      rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_coe, Finset.card_product, Finset.card_range, Finset.card_range] at h1
      exact h1
    refine hne ?_
    rw [hev, hf, hz, hc]; rfl
  rcases shared_out S (q := s1 / 12) (by omega) with hd | h1
  swap
  · exact .inr h1
  left
  have hlm : 12 * b + s1 % 12 < Arith.lim (blksOf k C (loopOf 3)) false := by
    change _ < 12 * sharedBlks k; omega
  obtain ⟨t0, n', -, h0, hT'⟩ := drawn_told S (kd := 3) (c := 12 * b + s1 % 12) (q := s1 / 12) (.inr rfl) (by omega) (lt_of_lt_of_le (by omega) hd) hlm
  rw [show (12 * b + s1 % 12) / 12 = b by omega, show sliceOf false (s1 / 12) (12 * b + s1 % 12) = s1 by unfold sliceOf wide_; simp; omega] at hT'
  rcases told_made S h0 (.inr rfl) hT' hr with ⟨w, u, m, h1, -, h2⟩ | ⟨u, iu, g1, g2, g3, g4, g5⟩
  · exact absurd ⟨w, u, m, h1, h2 rfl⟩ hno
  · exact ⟨u, iu, n', s1, g1, g2, g3, g4, g5⟩
end World
end Lachesis.MegaMoeEightGpus
