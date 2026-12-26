import Kernels.MegaMoeEightGpus.Slices3

/-! # The slices of the first products

A loader in a task of an expert's second product keeps, turned over, the marks that it has read last; each turn of its loop goes on when the two of its slice are among them. In one of the shared expert's it has read, before its loop, that all 48 are counted. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- How many steps the task has: a column of 128 each. -/
def stepsT : Term := .binary (.shr 32 false) (.binary (.add 32) (.var 9895) (.lit 127)) (.lit 7)
/-- The two marks of the loop's slice, in what a term says. -/
def pairT (x : Term) : Term := .binary (.and 64) (.binary (.shr 64 false) x (.binary (.shl 32) (.var 119969) (.lit 1))) (.lit 3)
theorem sliceEdges : predT 1380 = [1379, 1428] ∧ predT 1389 = [1381, 1386, 1388] ∧ (cutOf 1380).isSome ∧ (cutOf 1389).isSome ∧ (119971, some (Term.lit 281474976710655)) ∈ edge 1379 1380 ∧ (119969, some (Term.lit 0)) ∈ edge 1379 1380 ∧ (119971, some (Term.var 120224)) ∈ edge 1428 1380 ∧ (119969, some (Term.binary (.add 32) (.var 119969) (.lit 1))) ∈ edge 1428 1380 ∧
    (120224, some (Term.var 119971)) ∈ edge 1381 1389 ∧ (120224, some (Term.var 119971)) ∈ edge 1386 1389 ∧ (120224, some (Term.var 11199)) ∈ edge 1388 1389 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem loop_tests : (line 1381 = (some (1053, true), .bra 1389) ∧ look (bankAt 1381) 1053 = some (.binary (.setp .ne 32 false) (.var 9884) (.lit 2))) ∧ (line 1386 = (some (1057, true), .bra 1389) ∧ look (bankAt 1386) 1057 = some (.binary (.setp .eq 64 false) (pairT (.var 119971)) (.lit 0))) ∧
    (line 1428 = (some (1093, true), .bra 1380) ∧ look (bankAt 1428) 1093 = some (.binary (.setp .ne 32 false) (.binary (.add 32) (.var 119969) (.lit 1)) stepsT)) ∧ line 1353 = (some (1026, true), .bra 1429) ∧ look (bankAt 1353) 1026 = some (.binary (.setp .eq 32 false) stepsT (.lit 0)) := by decide +kernel
theorem loop_heads : headOf 1379 = 1350 ∧ headOf 1381 = 1380 ∧ headOf 1386 = 1380 ∧ headOf 1388 = 1380 ∧ headOf 1428 ≤ 1428 ∧ domOk 1389 [(1390, 1429)] = true ∧ domOk 1380 [(1381, 1429)] = true ∧ domOk 1349 [(1350, 1351)] = false := by decide +kernel
theorem loop_owners : (List.range len).all (fun p => !ownBy p 119971 || Nat.beq p 1380) = true ∧ (List.range len).all (fun p => !ownBy p 119969 || Nat.beq p 1380) = true ∧ (List.range len).all (fun p => !ownBy p 120224 || Nat.beq p 1389) = true := by decide +kernel
theorem line1387 : (rd (bankAt 1387) (.disp 1049 64 0)).any (fun t => sameT (strip t) (strip (markA 9892))) = true ∧ look (bankAt 1387) 1052 = some (.binary (.and 32) (.binary (.shr 32 false) (.binary (.mulHi 32 false) (.var 9892) (.lit 3435973837)) (.lit 9)) (.lit 1)) := by decide +kernel

theorem line1388 : line 1388 = (none, .fence (.proxy (.sp .global))) := by decide +kernel

theorem and_three (x : Nat) : x &&& 3 = x % 4 := Nat.and_two_pow_sub_one_eq_mod x 2
/-- If the two bits are none, each is none. -/
theorem pair_none {X j : Nat} (h28 : j < 28) (h : AluOp.apply (.and 64) [AluOp.apply (.shr 64 false) [X, AluOp.apply (.shl 32) [j, 1]], 3] % 2 ^ 64 = 0) : X.testBit (2 * j) = false ∧ X.testBit (2 * j + 1) = false := by
  rw [op_shl _ _ _ (by decide) (by decide), show j * 2 ^ 1 % 2 ^ 32 = 2 * j by omega, op_shr _ _ _ (by omega) (by omega), op_and, and_three] at h
  have h4 : X % 2 ^ 64 / 2 ^ (2 * j) % 4 = 0 := by omega
  have b : ∀ i < 2, X.testBit (2 * j + i) = false := fun i hi => by
    have e1 : (X % 2 ^ 64 / 2 ^ (2 * j) % 2 ^ 2).testBit i = false := by rw [show (2 : Nat) ^ 2 = 4 by rfl, h4]; simp
    rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow] at e1
    simpa [hi, show i + 2 * j < 64 by omega, Nat.add_comm] using e1
  exact ⟨b 0 (by decide), b 1 (by decide)⟩
theorem bit_turned {n q : Nat} (hq : q < 48) (h : (AluOp.apply (.xor 64) [n % 2 ^ 64, 281474976710655]).testBit q = false) : n.testBit q = true := by
  rw [op_xor, show (281474976710655 : Nat) = 2 ^ 48 - 1 by rfl, Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one] at h
  simpa [hq, show q < 64 by omega] using h

namespace World
/-- A fence that a thread has passed. -/
theorem fenced_at {t : Thread k} {m : Nat} (hi : m < (W.runs t).length) (hd : W.Done t m) (hl : line (W.pc t m) = (none, .fence (.proxy (.sp .global)))) : ∃ g, W.H.ev g = .own t (t, m) 0 (.fence (.proxy (.sp .global))) := by
  have Nx := W.nx (List.getElem?_eq_getElem hi)
  have hv := Nx.takes (Nx.valid_of hl (told := ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩) (pick := .all) rfl)
  obtain ⟨told, pick, h⟩ := Nx.step_of hl hv
  have hrec : (W.runs t)[m] = ⟨[[.fence (.proxy (.sp .global))]], []⟩ := (Prod.mk.inj (Option.some.inj h)).1.symm
  exact there hi hd hrec
/-- Thread `t` has heard, at a fence before record `i`, of mark `q` on its tile's word. -/
def Heeds (W : World k C) (t : Thread k) (i q : Nat) : Prop := ∃ s w u m, W.MarkAt (W.ρ t i 9892) s w u m ∧ 2 * s + rk u = q ∧ ∃ i1 < i, ∃ g : W.E, W.H.ev g = .own t (t, i1) 0 (.fence (.proxy (.sp .global))) ∧ W.H.BasePath w g

theorem winOne {a b q : Nat} : within [(a, b)] q = true ↔ a ≤ q ∧ q < b := by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]

/-- In the loop the task's words stay. -/
theorem in_loop {t : Thread k} {j i : Nat} (hj : j ≤ i) (hi : i ≤ (W.runs t).length) (h : ∀ m, j ≤ m → m < i → 1380 ≤ W.pc t m ∧ W.pc t m < 1429) : W.ρ t i 9892 = W.ρ t j 9892 ∧ W.ρ t i 9884 = W.ρ t j 9884 ∧ W.ρ t i 9895 = W.ρ t j 9895 := by
  have T := W.way t
  exact ⟨T.hold_ans (K := 1224) (k := 0) (by decide) (by decide) hj hi fun m h1 h2 h3 => by have := h m h1 h2; change W.pc t m = 1224 at h3; omega,
    T.hold_ans (K := 1223) (k := 0) (by decide) (by decide) hj hi fun m h1 h2 h3 => by have := h m h1 h2; change W.pc t m = 1223 at h3; omega,
    T.hold_ans (K := 1224) (k := 3) (by decide) (by decide) hj hi fun m h1 h2 h3 => by have := h m h1 h2; change W.pc t m = 1224 at h3; omega⟩
theorem steps_eval {ρ : Valuation} : stepsT.eval ρ = (ρ 9895 + 127) % 2 ^ 32 / 128 := by
  simp only [stepsT, Term.eval, op_add, op_shr _ _ _ (show 7 ≤ 32 by decide) (show 7 < 2 ^ 32 by decide)]; omega

/-- A line of the loop's: the head of its turn. -/
theorem turn_head {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (h : 1380 ≤ W.pc t i ∧ W.pc t i < 1429) : ∃ j ≤ i, W.pc t j = 1380 ∧ (∀ m, j ≤ m → m ≤ i → 1380 ≤ W.pc t m ∧ W.pc t m < 1429) ∧ W.ρ t i 119969 = W.ρ t j 119969 ∧ W.ρ t i 119971 = W.ρ t j 119971 := by
  have T := W.way t
  rcases Nat.lt_or_eq_of_le h.1 with h0 | h0
  swap
  · exact ⟨i, le_rfl, h0.symm, fun m h1 h2 => (by obtain rfl : m = i := (by omega); exact h), rfl, rfl⟩
  obtain ⟨j, g1, g2, g3⟩ := T.since_dom loop_heads.2.2.2.2.2.2.1 hi (winOne.2 (show 1381 ≤ W.pc t i ∧ W.pc t i < 1429 by omega)) (show W.pc t i < tlen by unfold tlen; omega)
  have g2 : W.pc t j = 1380 := g2
  have g3 : ∀ m, j < m → m ≤ i → 1381 ≤ W.pc t m ∧ W.pc t m < 1429 := fun m h1 h2 => winOne.1 (g3 m h1 h2)
  have own : ∀ {v}, (List.range len).all (fun p => !ownBy p v || Nat.beq p 1380) = true → 100000 ≤ v → W.ρ t i v = W.ρ t j v := fun {v} hv h1 => T.hold (H := 1380) (fun q hq ho => by
    have := List.all_eq_true.1 hv q (List.mem_range.2 hq); rw [ho] at this; simpa using this) h1 g1.le hi fun q h1 h2 h3 => by have := g3 q h1 h2; change W.pc t q = 1380 at h3; omega
  refine ⟨j, g1.le, g2, fun m h1 h2 => ?_, own loop_owners.2.1 (by decide), own loop_owners.1 (by decide)⟩
  rcases Nat.lt_or_eq_of_le h1 with h3 | rfl
  · have := g3 m h3 h2; omega
  · omega

/-- **The loop's step is one of the task's.** -/
theorem step_low {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (h : 1380 ≤ W.pc t i ∧ W.pc t i < 1429) : W.ρ t i 119969 < (W.ρ t i 9895 + 127) % 2 ^ 32 / 128 := by
  obtain ⟨p1, -, c1, -, -, a2, -, a4, -⟩ := sliceEdges
  obtain ⟨-, -, ⟨t3, t3'⟩, t4, t4'⟩ := loop_tests
  have key : ∀ {i}, i ≤ (W.runs t).length → W.pc t i = 1380 → W.ρ t i 119969 < (W.ρ t i 9895 + 127) % 2 ^ 32 / 128 := head_inv W (R := fun i => W.ρ t i 119969 < (W.ρ t i 9895 + 127) % 2 ^ 32 / 128) (by decide) (by decide) c1 fun j hj hq hpr ih => by
    have T := W.way t
    rw [p1] at hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with h | h
    · have e1 : W.ρ t (j + 1) 119969 = 0 := edge_far W hj h hq rfl a2 rfl
      have e2 : W.ρ t (j + 1) 9895 = W.ρ t j 9895 := keep_ans W hj (by decide) (.inl (by rw [h]; decide))
      have c := T.passed1 (i := j) (p := 1379) (q := 1353) (r := 1026) (u := 1429) hj.le h (by decide) (by rw [loop_heads.1]; decide) (by decide) t4 t4' (by decide)
      rw [Term.eval, steps_eval, op_eq] at c
      have c := ite01 c
      simp only [Term.eval] at c
      rw [e1, e2]
      change ¬_ = _ at c
      omega
    · have e1 : W.ρ t (j + 1) 119969 = _ := edge_far W hj h hq rfl a4 (by decide)
      have e2 : W.ρ t (j + 1) 9895 = W.ρ t j 9895 := keep_ans W hj (by decide) (.inl (by rw [h]; decide))
      have c := (took_br hj h t3 t3').1 (by rw [hq]; decide)
      obtain ⟨m, m1, m2, m3, m4, -⟩ := turn_head hj.le (by omega)
      have hs := ih m m1 m2
      have e3 := (in_loop m1 hj.le fun q h1 h2 => m3 q h1 h2.le).2.2
      rw [Term.eval, steps_eval, op_ne] at c
      simp only [Term.eval, op_add] at c e1
      rw [← m4, ← e3] at hs
      have c := ite10 c
      rw [e1, e2]
      omega
  obtain ⟨m, m1, m2, m3, m4, -⟩ := turn_head hi h
  have := key (m1.trans hi) m2
  rw [m4, (in_loop m1 hi fun q h1 h2 => m3 q h1 h2.le).2.2]; exact this

/-- **What the poll at 1387 gives**: the marks on the tile's word, turned over, with none of the turn's two up. -/
theorem poll_marks (S : Sums W) (TN : ToldAll W) (O : Opened W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hpc : W.pc t i = 1387) (hb : W.ρ t i 9892 < 640) (hj : W.ρ t i 119969 < 28) :
    ∃ (e : W.E) (n : Nat) (c : Cond), W.H.ev e = .own t (t, i) 1 (.acc ⟨MegaMoeEightGpus.bytesOf k k.r (8426240 + 8 * W.ρ t i 9892) 8, .read (.strong .acquire .gpu) (.wait c) (.num n)⟩) ∧ W.ρ t (i + 1) 11199 = AluOp.apply (.xor 64) [n % 2 ^ 64, 281474976710655] ∧
      (W.ρ t (i + 1) 11199).testBit (2 * W.ρ t i 119969) = false ∧ (W.ρ t (i + 1) 11199).testBit (2 * W.ρ t i 119969 + 1) = false := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hp0 := hp.mono (Nat.le_succ i)
  obtain ⟨tm, h5, h6⟩ := (Option.any_eq_true _ _).1 line1387.1
  have ha : (W.st t i).val (env k t) (.disp 1049 64 0) = some (C.buffer k.r k.r + (8426240 + 8 * W.ρ t i 9892)) := by
    rw [rd_ok N.win N.lt32 N.on.2 (a := .disp 1049 64 0) (by rw [show (W.st t i).pc = 1387 from hpc]; exact h5), ← strip_eval, sameT_eq h6, strip_eval, markA_eval rfl hb (buf_at hi.le hp0 (by omega) (show W.pc t i < tlen by unfold tlen; omega)) (buf_room W W.set.gpu).2.1]
  have hln := (congrArg line hpc).trans l1387
  have hB := buf_room W W.set.gpu
  have hv : Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := poll_valid hi hp0 (by omega) hln ⟨_, ha, k.r, W.set.gpu, by omega, by unfold At.size; omega, by have := hB.2.2; show (_ + _) % 8 = 0; omega, by decide⟩
  have hy : ((.disp 1049 64 0, 8) : Src Nat × Nat) ∈ gtaps (line (W.pc t i)).2 := by rw [hpc, l1387]; exact .head _
  obtain ⟨S', f, ⟨c, u0, u1, pk, hrec, hev, hst⟩, -, hf⟩ := polled hi hv (by rw [hpc]; decide) hy rfl ha (by show _ + 8 ≤ At.size; unfold At.size; omega) (by decide) (by decide) (by show (_ + _) % 8 = 0; omega)
  obtain ⟨m, hm, hf, hS⟩ := hf hpc
  have h52 : (W.st t i).regs 1052 = some 0 := by
    rw [N.on.2 (show look (bankAt (W.st t i).pc) 1052 = _ by rw [show (W.st t i).pc = 1387 from hpc]; exact line1387.2)]
    simp only [Term.eval]
    rw [over640 _ hb]; rfl
  obtain rfl : m = 281474976710655 := by rw [hm, h52]; decide
  obtain ⟨e, he⟩ : ∃ e, W.H.ev e = .own t (t, i) 1 (.acc ⟨MegaMoeEightGpus.bytesOf k k.r (8426240 + 8 * W.ρ t i 9892) 8, .read (.strong .acquire .gpu) (.wait c) u1⟩) :=
    hp i (Nat.lt_succ_self i) ((own_of (runs := W.X.all) hrec).2 (by rfl) : ownAt W.X.all t i 1 0 = some _)
  have hT : (8426240, 8431360, 8, 5183, 1387) ∈ wordsT := .tail _ (.tail _ (.head _))
  obtain ⟨n, h1, -⟩ := (word_chain S TN O hT (a := 8426240 + 8 * W.ρ t i 9892) (by omega) (by omega) (by omega)).told W.ha (no_init W) (P := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) e (poll_sees S TN O hT (by omega) (by omega) (by omega) he)
  obtain rfl : u1 = .num n := by simpa [Exec.rv, Exec.acc?, he, Op.rv?, Op.mapR] using h1
  have hans : c.eval (.num n) = some true := by simpa [Op.answers] using W.ha.blocks_answers he rfl
  rw [hev, Option.some.injEq, beq_iff_eq, hf] at hans
  have hreg : W.ρ t (i + 1) 11199 = AluOp.apply (.xor 64) [n % 2 ^ 64, 281474976710655] := by
    rw [ans_is W hi (by decide) (by rw [hpc]; decide), hpc, hst]
    change ((S' (n % 2 ^ (8 * 8))).adv.regs 1051).getD 0 = _
    have := hS (n % 2 ^ 64)
    change ((S' (n % 2 ^ 64)).regs 1051).getD 0 = _
    rw [this]; rfl
  have e1 : AluOp.apply (.xor 64) [n % 2 ^ 64, 281474976710655] = AluOp.apply (.xor 64) [n, 281474976710655] := by
    rw [op_xor, op_xor, Nat.xor_mod_two_pow, Nat.mod_mod, ← Nat.xor_mod_two_pow]
  refine ⟨e, n, c, he, hreg, ?_⟩
  rw [hreg, e1]
  refine pair_none hj ?_
  rw [op_ne] at hans
  have := ite01 hans
  simpa using this

/-- **The marks that the loop keeps are marks it has heard**, and behind the wait those of its turn are among them. -/
theorem keeps (S : Sums W) (TN : ToldAll W) (O : Opened W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hq : W.pc t (i + 1) = 1389) (hb : W.ρ t i 9892 < 640) (hj : W.ρ t i 9884 = 2 → W.ρ t i 119969 < 28)
    (ih : ∀ m ≤ i, W.pc t m = 1380 → ∀ q < 48, (W.ρ t m 119971).testBit q = false → W.Heeds t m q) :
    (∀ q < 48, (W.ρ t (i + 1) 120224).testBit q = false → W.Heeds t (i + 1) q) ∧ (W.ρ t (i + 1) 9884 = 2 → (W.ρ t (i + 1) 120224).testBit (2 * W.ρ t (i + 1) 119969) = false ∧ (W.ρ t (i + 1) 120224).testBit (2 * W.ρ t (i + 1) 119969 + 1) = false) := by
  have T := W.way t
  obtain ⟨-, p2, -, c2, -, -, -, -, a3, a4, a5⟩ := sliceEdges
  obtain ⟨⟨t1, t1'⟩, ⟨t2, t2'⟩, -⟩ := loop_tests
  have hpr := came_from W hi hq (by decide) (by decide) c2
  rw [p2] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have hin : 1380 ≤ W.pc t i ∧ W.pc t i < 1429 := by omega
  obtain ⟨m, m1, m2, m3, m4, m5⟩ := turn_head hi.le hin
  have k1 : W.ρ t (i + 1) 119969 = W.ρ t i 119969 := T.hold (H := 1380) (fun q hq ho => by have := List.all_eq_true.1 loop_owners.2.1 q (List.mem_range.2 hq); rw [ho] at this; simpa using this) (by decide) (Nat.le_succ i) hi fun q h1 h2 h3 => by
    obtain rfl : q = i + 1 := by omega
    have h3 : W.pc t (i + 1) = 1380 := h3; omega
  obtain ⟨k2, k3, -⟩ := in_loop (Nat.le_succ i) hi fun q h1 h2 => (by obtain rfl : q = i := (by omega); exact hin)
  obtain ⟨n2, n3, -⟩ := in_loop m1 hi.le fun q h1 h2 => m3 q h1 h2.le
  -- without a wait: what the head had
  have old : W.ρ t (i + 1) 120224 = W.ρ t i 119971 → ∀ q < 48, (W.ρ t (i + 1) 120224).testBit q = false → W.Heeds t (i + 1) q := fun e1 q hq hbit => by
    rw [e1, m5] at hbit
    obtain ⟨s, w, u, x, g1, g2, i1, g3, g4⟩ := ih m m1 m2 q hq hbit
    exact ⟨s, w, u, x, by rw [k2, n2]; exact g1, g2, i1, by omega, g4⟩
  rcases hpr with h | h | h
  · refine ⟨old (edge_far W hi h hq rfl a3 (by decide)), fun hk => ?_⟩
    have := (took_br hi h t1 t1').1 (by rw [hq]; decide)
    rw [k3] at hk
    simp only [Term.eval, hk] at this; exact absurd (by decide) this
  · have e1 : W.ρ t (i + 1) 120224 = W.ρ t i 119971 := edge_far W hi h hq rfl a4 (by decide)
    refine ⟨old e1, fun hk => ?_⟩
    have hc := (took_br hi h t2 t2').1 (by rw [hq]; decide)
    rw [k3] at hk
    rw [e1, k1]
    refine pair_none (hj hk) ?_
    by_contra h0
    refine hc ?_
    rw [Term.eval, op_eq]
    exact ite_eq_right (by simpa [Term.eval, pairT] using h0)
  · have e1 : W.ρ t (i + 1) 120224 = W.ρ t i 11199 := edge_far W hi h hq rfl a5 (by decide)
    obtain ⟨-, m2', m3', m4'⟩ := T.at_ (q := 1387) hi.le h (by decide) (by rw [loop_heads.2.2.2.1]; decide) (by decide)
    have m2' : W.pc t (i - 1) = 1387 := m2'
    have hi1 : 1 ≤ i := by
      by_contra hc
      obtain rfl : i = 0 := by omega
      rw [show W.pc t 0 = 1388 from h] at m2'; cases m2'
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [Nat.add_sub_cancel] at m2'
    have hi' : i' < (W.runs t).length := by omega
    have q1 := in_loop (Nat.le_succ i') hi.le fun q h1 h2 => (by obtain rfl : q = i' := (by omega); omega)
    have q2 : W.ρ t (i' + 1) 119969 = W.ρ t i' 119969 := T.hold (H := 1380) (fun q hq ho => by have := List.all_eq_true.1 loop_owners.2.1 q (List.mem_range.2 hq); rw [ho] at this; simpa using this) (by decide) (Nat.le_succ i') hi.le fun q h1 h2 h3 => by
      obtain rfl : q = i' + 1 := by omega
      have h3 : W.pc t (i' + 1) = 1380 := h3; omega
    -- a poll is of a task of kind 2
    have hk2 : W.ρ t i' 9884 = 2 := by
      have hc := T.passed1 (i := i') (p := 1387) (q := 1381) (r := 1053) (u := 1389) hi'.le m2' (by decide) (by decide +kernel) (by decide) t1 t1' (by decide)
      rw [Term.eval, op_ne] at hc
      have hc := ite01 hc
      simp only [Term.eval] at hc
      obtain ⟨n, -, -, hs, -⟩ := la_words hi' (hp.mono (by omega)) (by omega)
      have h2 : W.ρ t i' 9884 ≤ 4 := (by decide : ∀ x ∈ sorts, x ≤ 4) _ hs
      omega
    obtain ⟨e, n, c, f1, f2, f3, f4⟩ := poll_marks S TN O hi' (hp.mono (by omega)) m2' (by rw [← q1.1]; exact hb) (by rw [← q2]; exact hj (by rw [q1.2.1]; exact hk2))
    obtain ⟨g, hg⟩ := fenced_at hi (hp (i' + 1) (by omega)) ((congrArg line h).trans line1388)
    refine ⟨fun q hq hbit => ?_, fun _ => ?_⟩
    · rw [e1, f2] at hbit
      obtain ⟨s, w, u, x, g1, g2, g3⟩ := bit_heard S TN O (by rw [← q1.1]; exact hb) f1 (bit_turned hq hbit)
      exact ⟨s, w, u, x, by rw [k2, q1.1]; exact g1, g2, i' + 1, by omega, g, hg, g3.trans (path f1 hg (.inl (by omega)) (by simp [Exec.tcgen05, f1]) (by simp [Exec.tcgen05, hg]))⟩
    · rw [e1, k1, q2]; exact ⟨f3, f4⟩

theorem kept (S : Sums W) (TN : ToldAll W) (O : Opened W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 1389) :
    (∀ q < 48, (W.ρ t i 120224).testBit q = false → W.Heeds t i q) ∧ (W.ρ t i 9884 = 2 → (W.ρ t i 120224).testBit (2 * W.ρ t i 119969) = false ∧ (W.ρ t i 120224).testBit (2 * W.ρ t i 119969 + 1) = false) := by
  have T := W.way t
  obtain ⟨p1, -, c1, -, a1, -, a2, -⟩ := sliceEdges
  -- of what a loader is told in the loop
  have low : ∀ {m}, m < (W.runs t).length → W.Past t m → 1380 ≤ W.pc t m ∧ W.pc t m < 1429 → W.ρ t m 9892 < 640 ∧ (W.ρ t m 9884 = 2 → W.ρ t m 119969 < 28) := fun {m} hm hpm hr => by
    obtain ⟨n, -, h0, hs, h4, -, h7⟩ := la_words hm hpm (by omega)
    obtain ⟨y3, h3⟩ := word_all h0 (x' := 3) (by decide)
    refine ⟨tile_low S ⟨h0, h4, h3⟩ fun h => by rw [h] at hs; exact absurd hs (by decide), fun h2 => ?_⟩
    have h5 := step_low hm.le hr
    rcases posted_kind h0 h7 with h | ⟨h, -⟩ | ⟨-, h⟩
    · omega
    · omega
    · rw [h] at h5; omega
  have head : ∀ {j}, j ≤ (W.runs t).length → W.pc t j = 1380 → W.Past t j → ∀ q < 48, (W.ρ t j 119971).testBit q = false → W.Heeds t j q := head_inv W (R := fun j => W.Past t j → ∀ q < 48, (W.ρ t j 119971).testBit q = false → W.Heeds t j q) (by decide) (by decide) c1 fun j hj hq hpr ih hpj => by
    rw [p1] at hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with h | h
    · intro q hq' hb
      exfalso
      rw [show W.ρ t (j + 1) 119971 = 281474976710655 from edge_far W hj h hq rfl a1 rfl, show (281474976710655 : Nat) = 2 ^ 48 - 1 by rfl, Nat.testBit_two_pow_sub_one] at hb
      simp [hq'] at hb
    · obtain ⟨m, g1, g2, g3⟩ := T.since_dom loop_heads.2.2.2.2.2.1 hj.le (winOne.2 (show 1390 ≤ W.pc t j ∧ W.pc t j < 1429 by omega)) (show W.pc t j < tlen by unfold tlen; omega)
      have g2 : W.pc t m = 1389 := g2
      have g3 : ∀ n, m < n → n ≤ j → 1390 ≤ W.pc t n ∧ W.pc t n < 1429 := fun n h1 h2 => winOne.1 (g3 n h1 h2)
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := by
        cases m with
        | zero => rcases T.code.cases with ⟨-, h0⟩ | ⟨-, h0⟩ <;> (have h1 := T.pc0; rw [h0] at h1; rw [show (W.st t 0).pc = 1389 from g2] at h1; cases h1)
        | succ m' => exact ⟨m', rfl⟩
      have hm' : m' < (W.runs t).length := by omega
      have hin' : 1380 ≤ W.pc t m' ∧ W.pc t m' < 1429 := by
        have := came_from W hm' g2 (by decide) (by decide) sliceEdges.2.2.2.1
        rw [sliceEdges.2.1] at this
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
      have hpm : W.Past t (m' + 1) := hpj.mono (by omega)
      obtain ⟨l1, l2⟩ := low hm' (hpm.mono (Nat.le_succ m')) hin'
      have K := (keeps S TN O hm' hpm g2 l1 l2 fun n h1 h2 => ih n (by omega) h2 (hpj.mono (by omega))).1
      intro q hq' hb
      have e1 : W.ρ t (j + 1) 119971 = W.ρ t j 120224 := edge_far W hj h hq rfl a2 (by decide)
      have e2 : W.ρ t j 120224 = W.ρ t (m' + 1) 120224 := T.hold (H := 1389) (fun q hq ho => by
        have := List.all_eq_true.1 loop_owners.2.2 q (List.mem_range.2 hq); rw [ho] at this; simpa using this) (by decide) g1.le hj.le fun q h1 h2 h3 => by
        have := g3 q h1 h2; change W.pc t q = 1389 at h3; omega
      rw [e1, e2] at hb
      obtain ⟨s, w, u, x, f1, f2, i1, f3, f4⟩ := K q hq' hb
      refine ⟨s, w, u, x, ?_, f2, i1, by omega, f4⟩
      rw [(in_loop (show m' + 1 ≤ j + 1 by omega) hj fun n h1 h2 => ?_).1]
      · exact f1
      · rcases Nat.lt_or_eq_of_le h1 with h3 | rfl
        · have := g3 n h3 (by omega); omega
        · omega
  obtain ⟨m', rfl⟩ : ∃ m', i = m' + 1 := by
    cases i with
    | zero => rcases T.code.cases with ⟨-, h0⟩ | ⟨-, h0⟩ <;> (have h1 := T.pc0; rw [h0] at h1; rw [show (W.st t 0).pc = 1389 from hpc] at h1; cases h1)
    | succ m' => exact ⟨m', rfl⟩
  have hm' : m' < (W.runs t).length := by omega
  have hin' : 1380 ≤ W.pc t m' ∧ W.pc t m' < 1429 := by
    have := came_from W hm' hpc (by decide) (by decide) sliceEdges.2.2.2.1
    rw [sliceEdges.2.1] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
  obtain ⟨l1, l2⟩ := low hm' (hp.mono (Nat.le_succ m')) hin'
  exact keeps S TN O hm' hp hpc l1 l2 fun n h1 h2 => head (by omega) h2 (hp.mono (by omega))

/-- **Behind its wait for a slice of a tile a loader has heard of the slice's task**, of both blocks of the pair that had it: in a task of an expert's second product, at step `j` of its loop (`ρ 119969`), of the mark at line 5183; so has, by whatever it does later. -/
theorem slice_known (S : Sums W) (TN : ToldAll W) (O : Opened W) {t : Thread k} {i i2 n b s j' : Nat} {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own t (t, i2) j' y) (hc : W.H.tcgen05 e = false) (hle : i ≤ i2) (hpc : 1389 ≤ W.pc t i ∧ W.pc t i < 1429) (hn : W.rnd t i = n + 1) (hb : W.Tasked t.1 n 2 b s) {r : Nat} (hr : r < 2) :
    ∃ (n' : Nat) (u : Thread k) (iu : Nat) (a g : W.E) (m : Nat) (yu : Ev Loc), W.Tasked u.1 n' 1 b (W.ρ t i 119969) ∧ W.ρ t i 119969 < 24 ∧ rk u = r ∧ wp u = 8 ∧ W.rnd u iu = n' + 1 ∧ W.pc u iu = 5183 ∧ W.H.ev a = .own u (u, iu) 0 yu ∧ W.H.tcgen05 a = false ∧ W.H.ev g = .own t (t, m) 0 (.fence (.proxy (.sp .global))) ∧ W.H.BasePath a g ∧ W.H.BasePath g e := by
  have hi : i < (W.runs t).length := lt_of_le_of_lt hle (ev_len he)
  have hp := (past_of he).mono hle
  have T := W.way t
  obtain ⟨n0, a1, a2, a3, a4, -, a7⟩ := la_words hi hp (by omega)
  obtain rfl : n = n0 := by omega
  have hk : W.ρ t i 9884 = 2 := word_one a2 hb.1
  have hbk : W.ρ t i 9892 = b := word_one a4 hb.2.1
  have h24 : W.ρ t i 119969 < 24 := by
    have h5 := step_low hi.le (by omega)
    rcases posted_kind a2 a7 with h | ⟨h, -⟩ | ⟨-, h⟩
    · omega
    · omega
    · rw [h] at h5; omega
  obtain ⟨j, g1, g2, g3⟩ : ∃ j ≤ i, W.pc t j = 1389 ∧ ∀ m, j ≤ m → m ≤ i → 1389 ≤ W.pc t m ∧ W.pc t m < 1429 := by
    rcases Nat.lt_or_eq_of_le hpc.1 with h | h
    · obtain ⟨j, g1, g2, g3⟩ := T.since_dom loop_heads.2.2.2.2.2.1 hi.le (winOne.2 (show 1390 ≤ W.pc t i ∧ W.pc t i < 1429 by omega)) (show W.pc t i < tlen by unfold tlen; omega)
      have g2 : W.pc t j = 1389 := g2
      exact ⟨j, g1.le, g2, fun m h1 h2 => by
        rcases Nat.lt_or_eq_of_le h1 with h3 | rfl
        · have : 1390 ≤ W.pc t m ∧ W.pc t m < 1429 := winOne.1 (g3 m h3 h2); omega
        · omega⟩
    · exact ⟨i, le_rfl, h.symm, fun m h1 h2 => (by obtain rfl : m = i := (by omega); exact hpc)⟩
  have hjl : j < (W.runs t).length := by omega
  obtain ⟨k1, k2, -⟩ := in_loop g1 hi.le fun m h1 h2 => by have := g3 m h1 h2.le; omega
  have k3 : W.ρ t i 119969 = W.ρ t j 119969 := T.hold (H := 1380) (fun q hq ho => by
    have := List.all_eq_true.1 loop_owners.2.1 q (List.mem_range.2 hq); rw [ho] at this; simpa using this) (by decide) g1 hi.le fun q h1 h2 h3 => by
    have := g3 q h1.le h2; change W.pc t q = 1380 at h3; omega
  obtain ⟨K1, K2⟩ := kept S TN O hjl (hp.mono g1) g2
  have K2 := K2 (by rw [← k2]; exact hk)
  obtain ⟨s', w, u, m, f1, f2, i1, f3, g, f4, f6⟩ := K1 (2 * W.ρ t j 119969 + r) (by omega) (by
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · exact K2.1
    · exact K2.2)
  have hru := rk_lt u
  obtain rfl : s' = W.ρ t j 119969 := by omega
  obtain ⟨hpu, hwu, -, ⟨n', l1, l2⟩, v, hw⟩ := f1
  rw [← k1, hbk, ← k3] at l2
  exact ⟨n', u, m, w, g, i1, _, l2, h24, by omega, hwu, l1, hpu, hw, by simp [Exec.tcgen05, hw], f4, f6, path f4 he (.inl (by omega)) (by simp [Exec.tcgen05, f4]) hc⟩
/-- The same, of what it does there. -/
theorem slice_heard (S : Sums W) (TN : ToldAll W) (O : Opened W) {t : Thread k} {i n b s j' : Nat} {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j' y) (hc : W.H.tcgen05 e = false) (hpc : 1389 ≤ W.pc t i ∧ W.pc t i < 1429) (hn : W.rnd t i = n + 1) (hb : W.Tasked t.1 n 2 b s) {r : Nat} (hr : r < 2) :
    ∃ (n' : Nat) (u : Thread k) (iu : Nat) (a g : W.E) (m : Nat) (yu : Ev Loc), W.Tasked u.1 n' 1 b (W.ρ t i 119969) ∧ W.ρ t i 119969 < 24 ∧ rk u = r ∧ wp u = 8 ∧ W.rnd u iu = n' + 1 ∧ W.pc u iu = 5183 ∧ W.H.ev a = .own u (u, iu) 0 yu ∧ W.H.tcgen05 a = false ∧ W.H.ev g = .own t (t, m) 0 (.fence (.proxy (.sp .global))) ∧ W.H.BasePath a g ∧ W.H.BasePath g e :=
  slice_known S TN O he hc le_rfl hpc hn hb hr
end World
end Lachesis.MegaMoeEightGpus
