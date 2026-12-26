import Kernels.MegaMoeEightGpus.FarewellCloses
import Kernels.MegaMoeEightGpus.Told13

/-!
# What a kernel that has ended leaves in the words of the blocks' counts

Block 0's lanes set the 384 words to 0 (791, 794, 797) behind the farewell, so after every block's adds; and each of them has come by those lines when the launch has ended. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem zero_way : (∀ p ∈ [785, 787, 789, 790, 791, 792, 794, 795], Warp.succs p (line p).1 (line p).2 = [p + 1]) ∧ line 786 = (some (603, true), .bra 829) ∧ look (bankAt 786) 603 = some noneFirst ∧
    (∀ x ∈ [(788, 604, 383), (793, 607, 255), (796, 608, 127)], line x.1 = (some (x.2.1, true), .bra 798) ∧ look (bankAt x.1) x.2.1 = some (.binary (.setp .gt 32 false) (.unary .mov (.var 1)) (.lit x.2.2))) ∧ domOk 786 [(787, 829)] = true := by decide +kernel
theorem zeros_once : ∀ K < 3, ∀ q < tlen, potOk (tab [(0, 792 + 3 * K, 0), (6487, 6492, 0)]) [(791 + 3 * K, 1)] q = true := fun K hK => by
  have : K = 0 ∨ K = 1 ∨ K = 2 := by omega
  rcases this with rfl | rfl | rfl <;> exact tab_ok (by decide +kernel)

namespace World
/-- Where block 0's thread clears: its lane's word. -/
theorem zeros_at {t : Thread k} {i K : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hK : K < 3) (hpc : W.pc t i = 791 + 3 * K) (ht : t.2.val < 128) : (W.runs t)[i] = ⟨[[.acc ⟨bytesOf k k.r (768 + 8 * (t.2.val + 128 * K)) 8, .write .weak 0⟩]], []⟩ := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hB := (W.set.buf_low W.set.gpu).1
  obtain ⟨l1, l2⟩ := clear_lines K hK
  have ha : (W.st t i).val (env k t) (.disp 606 64 ((768 + 1024 * K : Nat) : Int)) = some (C.buffer k.r k.r + (768 + 8 * (t.2.val + 128 * K))) := by
    rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = _ from hpc]; exact l2), disp_eval]
    simp only [Term.eval, op_mov, op_add, op_wide32, buf_at hi.le hp (by omega) (by unfold tlen; omega), (tid_num hi.le).1]
    exact congrArg some (clear_num ht hK hB)
  exact N.rec_st1 (y := 0) ((congrArg line hpc).trans l1) ha (W.set.bytes_buf t W.set.gpu (by unfold At.size; omega) (by decide) (by decide) (by omega)) rfl

/-- Who clears is of block 0, in warps 0 to 3. -/
theorem zeros_who {t : Thread k} {i K : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hK : K < 3) (hpc : W.pc t i = 791 + 3 * K) : t.1.val = 0 ∧ t.2.val < 128 := by
  constructor
  · obtain ⟨-, l1, l2, -, d⟩ := zero_way
    obtain ⟨j, hj, h1, h2⟩ := (W.way t).since_dom d hi.le (by rw [show (W.st t i).pc = _ from hpc]; simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega) (by rw [show (W.st t i).pc = _ from hpc]; unfold tlen; omega)
    have hjl : j < (W.runs t).length := by omega
    have c := (took_br hjl h1 l1 l2).2 fun h3 => by
      have h4 := h2 (j + 1) (by omega) hj
      rw [show (W.st t (j + 1)).pc = _ from h3] at h4; cases h4
    rw [none_first hjl.le] at c
    by_contra h0
    rw [ite_eq_right h0] at c; cases c
  · have hro := role hi hp (by omega)
    have key : ∀ K < 3, ∀ w < 16, ∀ r < 2, 4 ≤ w → (roleAt (791 + 3 * K)).testBit (2 * w + r) = false := by decide +kernel
    by_contra h
    rw [hpc, key K hK _ (W.wp_lt t) _ (rk_lt t) (by unfold wp; omega)] at hro; cases hro

section
variable (U : W.X.Each Uses) (B : Begins W)
include U B
/-- **When the launch has ended each lane of block 0's first four warps has come by its three clears.** -/
theorem zeros_there (ov : Over W) {u : Thread k} (h0 : u.1.val = 0) (hu : u.2.val < 128) {K : Nat} (hK : K < 3) : ∃ n, n < (W.runs u).length ∧ W.Past u (n + 1) ∧ W.pc u n = 791 + 3 * K := by
  obtain ⟨t, i, e, y, he, -, hpc, ht, hw⟩ := last_read U B ov
  have hi := in_run he
  have hc : u.1.val = t.1.val := h0.trans ht.symm
  have wu : wp u < 4 := by unfold wp; omega
  have w1 : ∀ w < 4, w ∈ barW 1 ∧ w ∈ barW 0 := by decide
  -- it has met at 784, and later at 1054
  obtain ⟨_, _, _, _, _, q, _, _, hq⟩ := bar_back (b := 1) he (w1 _ (by omega)).1 (n := 1) ((phase1 hi (by rw [hpc]; decide)).trans (by rw [hpc]; rfl))
  obtain ⟨i1, _, _, a1, a2, a3, a4, -⟩ := bar_heard hq (j := 1) (by decide) hc (w1 _ wu).1
  have a4 : cntL (barLs 1) (W.st u) i1 = 1 := a4
  have a5 : W.pc u i1 = 784 := by
    have a3 : W.pc u i1 = 530 ∨ W.pc u i1 = 784 ∨ W.pc u i1 = 3278 ∨ W.pc u i1 = 5803 := by simpa [barLs] using a3
    have no : ∀ p ∈ [3278, 5803], ∀ w < 4, ∀ r < 2, (roleAt p).testBit (2 * w + r) = false := by decide +kernel
    rcases a3 with h | h | h | h
    · have := phase1 a1 (by rw [h]; decide); rw [h, a4] at this; cases this
    · exact h
    · have := role a1 a2 (by rw [h]; decide); rw [h, no _ (by decide) _ wu _ (rk_lt u)] at this; cases this
    · have := role a1 a2 (by rw [h]; decide); rw [h, no _ (by decide) _ wu _ (rk_lt u)] at this; cases this
  have p1 := phase0 hi (by rw [hpc]; decide) (a := 5) (by rw [hpc]; rfl)
  have p2 := past851 hi (by rw [hpc]; decide)
  rw [ht] at p2
  have p3 : cntL (barLs 0) (W.st t) i = 4 + 1 := by simp at p2; omega
  obtain ⟨_, _, _, _, _, q', _, _, hq'⟩ := bar_back (b := 0) he (w1 _ (by omega)).2 (n := 4) p3
  obtain ⟨i2, _, _, b1, b2, b3, b4, -⟩ := bar_heard hq' (j := 3) (by decide) hc (w1 _ wu).2
  have b4 : cntL (barLs 0) (W.st u) i2 = 3 := b4
  have b5 : W.pc u i2 = 1054 := by
    have b := before851 b1
    rw [h0] at b
    have b : cnt (W.st u) 851 i2 = 0 := by simpa using b
    have b3 : W.pc u i2 ∈ [319, 440, 851, 1044, 1054, 1076, 1086] := b3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at b3
    have p := fun {a} => phase0 b1 (a := a)
    rcases b3 with h | h | h | h | h | h | h
    · have := p (by rw [h]; decide) (a := 0) (by rw [h]; rfl); omega
    · have := p (by rw [h]; decide) (a := 1) (by rw [h]; rfl); omega
    · have := p (by rw [h]; decide) (a := 2) (by rw [h]; rfl); omega
    · have := p (by rw [h]; decide) (a := 2) (by rw [h]; rfl); omega
    · exact h
    · have := p (by rw [h]; decide) (a := 4) (by rw [h]; rfl); omega
    · have := p (by rw [h]; decide) (a := 5) (by rw [h]; rfl); omega
  have hlt : i1 < i2 := by
    by_contra h
    have := cntL_mono (L := barLs 1) (st := W.st u) (show i2 ≤ i1 by omega)
    have := phase1 b1 (by rw [b5]; decide)
    rw [b5] at this; simp at this; omega
  -- the way between passes the clear
  obtain ⟨w1, l1, l2, l3, -⟩ := zero_way
  have step : ∀ {m : Nat}, m < i2 → W.pc u (m + 1) ∈ Warp.succs (W.pc u m) (line (W.pc u m)).1 (line (W.pc u m)).2 := fun {m} hm => by
    rcases (W.way u).goes (i := m) (by omega) with h | ⟨h, -⟩
    · exact ((W.way u).goes_len (i := m + 1) (by omega) h).elim
    · exact h
  have b6 : W.pc u (i1 + 1) = 785 := by
    have h := step hlt
    rw [a5, show Warp.succs 784 (line 784).1 (line 784).2 = [785] by decide +kernel] at h
    exact List.mem_singleton.1 h
  have hin : ∀ {q}, within [(785, 792 + 3 * K)] q = true ↔ 785 ≤ q ∧ q < 792 + 3 * K := fun {q} => by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]
  obtain ⟨n, c1, c2, c3⟩ := (W.way u).must_pass (S := [(785, 792 + 3 * K)]) (K := 791 + 3 * K) (a := i1 + 1) (i := i2) hlt (hin.2 (by change 785 ≤ W.pc u (i1 + 1) ∧ W.pc u (i1 + 1) < _; omega)) (fun m m1 m2 m3 m4 => by
    have m3 : 785 ≤ W.pc u m ∧ W.pc u m < 792 + 3 * K := hin.1 m3
    have m4 : W.pc u m ≠ 791 + 3 * K := m4
    refine hin.2 ?_
    change 785 ≤ W.pc u (m + 1) ∧ W.pc u (m + 1) < _
    have hm : m < (W.runs u).length := by omega
    have key : ∀ q < 797, 785 ≤ q → q ∈ [785, 787, 789, 790, 791, 792, 794, 795] ∨ q = 786 ∨ q = 788 ∨ q = 793 ∨ q = 796 := by decide
    have pass : ∀ {q r n : Nat}, (q, r, n) ∈ [(788, 604, 383), (793, 607, 255), (796, 608, 127)] → 127 ≤ n ∧ n < 2 ^ 32 → W.pc u m = q → W.pc u (m + 1) = q + 1 := fun {q r n} hx hn hq => by
      obtain ⟨k1, k2⟩ := l3 _ hx
      by_contra h
      have := (took_br hm hq k1 k2).1 h
      simp only [Term.eval, op_gt, op_mov, (tid_num hm.le).1] at this
      rw [ite_eq_right (by omega)] at this; exact this rfl
    rcases key _ (by omega) m3.1 with h | h | h | h | h
    · have := step m2; rw [w1 _ h] at this; have := List.mem_singleton.1 this; omega
    · have := (took_br hm h l1 l2).1
      rw [none_first hm.le, ite_eq_left h0] at this
      have : W.pc u (m + 1) = 786 + 1 := by_contra fun h => this h rfl
      omega
    · have := pass (.head _) (by decide) h; omega
    · have := pass (.tail _ (.head _)) (by decide) h; omega
    · have := pass (.tail _ (.tail _ (.head _))) (by decide) h; omega) (by
    rw [Bool.eq_false_iff]; intro h; have h : 785 ≤ W.pc u i2 ∧ W.pc u i2 < 792 + 3 * K := hin.1 h; omega)
  exact ⟨n, by omega, b2.mono c2, c3⟩
end

section
variable (U : W.X.Each Uses) (B : Begins W) (Kn : Experts W)
include U B Kn
/-- **A kernel that has ended leaves 0 in the 384 words.** -/
theorem counts_zeroed (ov : Over W) (o : Nat) (ho : 768 ≤ o ∧ o < 3840) : Zeroed W o := by
  obtain ⟨x, hx⟩ : ∃ x, x = (o - 768) / 8 := ⟨_, rfl⟩
  obtain ⟨u, h0, hw, hl⟩ := W.thread 0 (x % 128 / 32) (x % 32) (by decide) (by omega) (by omega)
  have hu : u.2.val = x % 128 := by unfold wp at hw; unfold ln at hl; omega
  obtain ⟨n, h1, h2, h3⟩ := zeros_there U B ov h0 (by omega) (K := x / 128) (by omega)
  have hr := zeros_at h1 (h2.mono (Nat.le_succ n)) (by omega) h3 (by omega)
  rw [show u.2.val + 128 * (x / 128) = x by omega] at hr
  obtain ⟨z, hz⟩ := there1 h1 h2 hr
  have fz := fp_word W.set.gpu hz
  have wz : W.H.Writes z := by simp [Exec.Writes, Exec.acc?, hz, Op.writes]
  have hin : W.H.In z (buf k (o + 0)) := by unfold Exec.In; rw [fz]; exact mem_word.2 ⟨o - (768 + 8 * x), by omega, by rw [show 768 + 8 * x + (o - (768 + 8 * x)) = o + 0 by omega]; rfl⟩
  right
  intro b hb
  obtain rfl : b = 0 := by omega
  refine ⟨z, ⟨u, by simp [Exec.thOf, hz]⟩, ⟨wz, hin, fun j _ => ?_⟩, fun w hm hw hl => ?_⟩
  · rw [show W.X.H.wv z = .num 0 by simp [Exec.wv, Exec.acc?, hz]]; exact (part_eight _ _).trans (by simp)
  · obtain ⟨t, i, j, y, g1, g2⟩ := counts_write hm hw hl ho
    have hK' : W.pc u n ∈ [791, 794, 797] := by rw [h3]; exact (by decide : ∀ K < 3, 791 + 3 * K ∈ [791, 794, 797]) _ (by omega)
    have hi := in_run g1
    have same : ∀ {e}, W.H.fp w = wordAt k.r (768 + 8 * e) 8 → e = x := fun {e} h => by
      obtain ⟨b, hb, he⟩ := mem_word.1 (mem_fp h hl)
      have he := (Prod.mk.inj he).2
      injection he with _ he; omega
    rcases (by simpa using g2 : W.pc t i = 332 ∨ W.pc t i = 368 ∨ W.pc t i = 405 ∨ W.pc t i ∈ [791, 794, 797]) with h | h | h | g4
    iterate 3
      obtain ⟨y, hy, hpc⟩ : ∃ y ∈ turns3, W.pc t i = y.ad := by rw [h]; decide
      have T := tells_at Kn hy g1 hpc
      by_cases hwz : w = z
      · exact .inl hwz
      · obtain ⟨_, _, _, _, _, -, -, -, g3⟩ := id T
        rw [same (fp_word W.set.gpu g3)] at T
        exact .inr (W.ha.co_of_cause hw wz ⟨_, hl, hin⟩ hwz (tell_clear U B Kn T hz hK'))
    · left
      obtain ⟨K, hK, hpc⟩ : ∃ K < 3, W.pc t i = 791 + 3 * K := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at g4
        rcases g4 with h | h | h
        exacts [⟨0, by decide, h⟩, ⟨1, by decide, h⟩, ⟨2, by decide, h⟩]
      obtain ⟨c1, c2⟩ := zeros_who hi (past_of g1) hK hpc
      obtain ⟨rfl, rfl⟩ := sole_ev g1 hi (zeros_at hi (past_of g1) hK hpc c2)
      have := same (fp_word W.set.gpu g1)
      obtain rfl : K = x / 128 := by omega
      obtain rfl : t = u := Prod.ext (Fin.ext (c1.trans h0.symm)) (Fin.ext (by omega))
      obtain rfl := once_at (zeros_once _ hK) (by simp only [tab]; rw [show (Nat.ble 0 (791 + 3 * (x / 128)) && Nat.blt (791 + 3 * (x / 128)) (792 + 3 * (x / 128))) = true by rw [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, decide_eq_true_eq]; omega]; rfl) (by unfold tlen; omega) hi h1 hpc h3
      exact own_one (List.getElem?_eq_getElem h1) (by rw [hr]; rfl) g1 hz

/-- **What a kernel that has ended leaves for the next**, whatever it was told. -/
theorem closes (ov : Over W) : Closes W := ⟨ends_gate U B ov (p := 1049) (by decide), ends_gate U B ov (p := 5783) (by decide), ends_calls U B ov, counts_zeroed U B Kn ov⟩
end
end World
end Lachesis.MegaMoeEightGpus
