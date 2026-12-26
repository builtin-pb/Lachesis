import Kernels.MegaMoeEightGpus.Told7

/-! # The rank's word for an expert, to which each block adds its count

The word starts at 0 (`Begins`). A block adds its count and 2^32, once; so whoever reads 147 in the upper half is the last of the 148 blocks, and what it reads and its own count together are all rows and places of the rank for that expert. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Finset

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem high_half {x : Nat} (h : (x &&& 18446744069414584320) % 2 ^ 64 % 2 ^ 64 = 631360192512 % 2 ^ 64) (hx : x < 2 ^ 64) : x / 2 ^ 32 = 147 := by
  have h0 : x &&& 18446744069414584320 ≤ x := Nat.and_le_left
  have h1 : x &&& 18446744069414584320 = 631360192512 := by omega
  have h2 : (x &&& 18446744069414584320) / 2 ^ 32 = x / 2 ^ 32 &&& (2 ^ 32 - 1) := by rw [Nat.and_div_two_pow]; exact congrArg (x / 2 ^ 32 &&& ·) (by norm_num)
  rw [h1, Nat.and_two_pow_sub_one_eq_mod] at h2
  omega
theorem high_of {x : Nat} (hx : x < 2 ^ 64) (h : x / 2 ^ 32 = 147) : (x &&& 18446744069414584320) % 2 ^ 64 % 2 ^ 64 = 631360192512 % 2 ^ 64 := by
  have h2 : (x &&& 18446744069414584320) / 2 ^ 32 = x / 2 ^ 32 &&& (2 ^ 32 - 1) := by rw [Nat.and_div_two_pow]; exact congrArg (x / 2 ^ 32 &&& ·) (by norm_num)
  have h3 : (x &&& 18446744069414584320) % 2 ^ 32 = x % 2 ^ 32 &&& 0 := by rw [Nat.and_mod_two_pow]
  rw [Nat.and_two_pow_sub_one_eq_mod, h] at h2
  rw [Nat.and_zero] at h3
  omega
theorem add64 (n y : Nat) : (Upd.atom (.alu (.add 64)) [y] 8).eval (.num n) = some (.num ((n + y) % 2 ^ (8 * 8))) := by
  change some (Val.num ((n % 2 ^ 64 + y) % 2 ^ 64 % 2 ^ 64)) = _
  congr 2; omega

theorem clear_num {B e K : Nat} (he : e < 128) (hK : K < 3) (hB : B + At.size ≤ 2 ^ 64) : ((B + e % 2 ^ 32 * (8 % 2 ^ 32)) % 2 ^ 64 + (768 + 1024 * K)) % 2 ^ 64 = B + (768 + 8 * (e + 128 * K)) := by unfold At.size at hB; omega

/-- The rows and places that the rank sends to expert `e` of the 384. -/
def items (k : Job) (C : Calls) (e : Nat) : Finset Nat := (range (6 * k.rows)).filter fun x => expertAt k C x = e
/-- They are what `Calls.sent` counts, the row and the place in one number. -/
theorem items_sent (h : Setup k C) {e : Nat} : (items k C e).card = C.sent k.j k.r (e / 48) (e % 48) := by
  unfold Calls.sent Calls.places items
  rw [h.rows, Option.getD_some]
  refine card_nbij' (fun x => (x / 6, x % 6)) (fun y => 6 * y.1 + y.2) (fun x hx => ?_) (fun y hy => ?_) (fun x _ => ?_) (fun y hy => ?_)
  · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hx)
    rw [mem_range] at h1
    dsimp only
    refine mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 (by dsimp only; omega), mem_range.2 (Nat.mod_lt _ (by decide))⟩, ?_⟩)
    change expertAt k C x = _; rw [h2]; omega
  · obtain ⟨i, p⟩ := y
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hy)
    obtain ⟨h3, h4⟩ := mem_product.1 h1
    rw [mem_range] at h3 h4
    dsimp only at h2 h3 h4 ⊢
    refine mem_coe.2 (mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩)
    unfold expertAt
    rw [show (6 * i + p) / 6 = i by omega, show (6 * i + p) % 6 = p by omega, h2]; omega
  · change 6 * (x / 6) + x % 6 = x; omega
  · obtain ⟨i, p⟩ := y
    obtain ⟨h1, -⟩ := mem_filter.1 (mem_coe.1 hy)
    obtain ⟨h3, h4⟩ := mem_product.1 h1
    rw [mem_range] at h3 h4
    dsimp only at h3 h4 ⊢
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
/-- They are those that the blocks count. -/
theorem items_blocks (h : Setup k C) {e : Nat} : ∑ c ∈ range 148, (cell k C c e).card = (items k C e).card := by
  have hr := h.rows_le
  rw [card_eq_sum_card_fiberwise (s := items k C e) (f := fun x => x / 120) (t := range 148) fun x hx => ?_]
  · refine sum_congr rfl fun c _ => congrArg _ ?_
    ext x; rw [mem_cell]; simp only [items, mem_filter, mem_range]; tauto
  · have : x < 6 * k.rows := mem_range.1 (mem_filter.1 (mem_coe.1 hx)).1
    exact mem_coe.2 (mem_range.2 (by change x / 120 < 148; omega))

namespace World
/-- Whatever a thread of the launch does is the launch's. -/
theorem mine_own {e : W.E} {t : Thread k} {r : k.Th × Nat} {j : Nat} {y : Ev Loc} (h : W.H.ev e = .own t r j y) : W.Mine e := ⟨t, by simp [Exec.thOf, h]⟩
/-- **What the launch reads where the calls before have left 0**, in a word that no other rank writes: that write, or the launch's own. -/
theorem found (U : W.X.Each Uses) {o : Nat} (O : Stands W o 1 0) (hs : ¬Shared o) {w b : W.E} (me : W.Mine b) (hf : W.H.rf w (buf k o) b) : Opening W.X k.j k.r (buf k o) 0 w ∨ W.Mine w := by
  obtain ⟨g1, g2, g3, g4⟩ := W.ha.wf.rf_wf w _ b hf
  obtain ⟨z, hz⟩ := O 0 (by decide)
  simp only [Nat.add_zero, Nat.zero_div, Nat.zero_mod] at hz
  have hk := kernel_call (j := k.j) W.set.gpu
  have ub := (U k.κ W.set ⟨b, me⟩).plain (e := b) me (.inl g2) g4
  have ne : b ≠ z := by
    rintro rfl
    rcases hz.old with i | ⟨n, a, -, d⟩
    · exact (mine_of me).not_init i
    · have := (mine_of me).unique a; rw [← this, hk.1] at d; exact absurd d (lt_irrefl _)
  rcases hz.read_after hf ne (hz.seen (mine_of me) hk.2 (by omega) (no_start g4) ub.1 ub.2.1) with h | ⟨n, h1, h2, h3⟩
  · exact .inl (h ▸ hz)
  right
  rcases Run.mine_only U W.set.gpu hs w g1 g3 with h | ⟨i, hi⟩
  · exact (h1.not_init h).elim
  obtain rfl := h1.unique hi
  have hi' := kernel_call (j := i) W.set.gpu
  rcases Nat.lt_or_ge k.j i with lt | ge
  · exfalso
    obtain ⟨κ, hκ⟩ := hi.fin
    have hm := (Run.mine_iff (h := W.X.ksetup hκ W.set.gpu)).2 (hκ ▸ hi)
    have uw := (U κ (W.X.ksetup hκ W.set.gpu) ⟨w, hm⟩).plain hm (.inr g1) g3
    exact W.ha.not_cause_rf hf (Run.cause (mine_of me) hi (Run.earlier W.set.gpu lt) (no_start g3) uw.1 uw.2.1)
  · obtain rfl : i = k.j := by omega
    obtain ⟨t, h4, h5⟩ := hi
    obtain ⟨κ, t⟩ := t
    obtain rfl : κ = k.κ := Fin.ext (h5.trans W.set.number.symm)
    exact ⟨t, h4⟩

/-- The rank's word for expert `e`. -/
abbrev exw (k : Job) (e : Nat) : List Loc := wordAt k.r (768 + 8 * e) 8
theorem exw_bits (W : World k C) {e : Nat} : ∀ l ∈ exw k e, (W.H.space l).bits = 8 := Run.space_word
theorem exw_private {e b : Nat} (he : e < 384) (hb : b < 8) : ¬Shared (768 + 8 * e + b) ∧ 768 ≤ 768 + 8 * e + b ∧ 768 + 8 * e + b < 3840 := ⟨by unfold Shared At.token At.sharedInner At.size; omega, by omega, by omega⟩

/-- A read of the word that finds none but what the calls before have left finds 0. -/
theorem fresh_word {r : W.E} {e : Nat} (hr : W.H.Reads r) (hf : W.H.fp r = exw k e) (hi : ∀ w l, W.H.rf w l r → Opening W.X k.j k.r l 0 w) : W.H.rv r = .num 0 := by
  obtain ⟨n, hn⟩ := (W.ha.wf.rv_wf r hr).number fun w l hrf => by
    obtain ⟨g1, g2, g3, g4⟩ := W.ha.wf.rf_wf w l r hrf
    obtain ⟨h1, h2, h3⟩ := (hi w l hrf).leaves
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 g3
    have := h3 q hq
    cases h4 : W.H.wv w with
    | num => rfl
    | _ => rw [h4] at this; simp [Val.part] at this
  have hlt := W.ha.rv_num_lt hr hn
  rw [hf, width_sum (exw_bits W), word_length] at hlt
  have := digits_eq (n := 8) (N := n) (V := 0) (by rw [show (256 : Nat) ^ 8 = 2 ^ (8 * 8) by norm_num]; exact hlt) fun i hi' => by
    have hl : (W.H.fp r)[i]? = some (none, .heap k.r (768 + 8 * e + i)) := by rw [hf]; simp [wordAt, hi']
    obtain ⟨w, hw⟩ := W.ha.wf.rf_total r _ hr (List.mem_of_getElem? hl)
    rw [(hi w _ hw).leaves.read (by rw [space_global]; rfl) hw hn hl]; simp
  rw [hn, this, Nat.zero_mod]

/-- Block `(W.H.ctaOf a).2` tells its count of expert `e`, line 332, 368 or 405. -/
def Tells (W : World k C) (e : Nat) (a : W.E) : Prop := ∃ x ∈ turns3, ∃ (t : Thread k) (i : Nat) (u : Val), W.pc t i = x.ad ∧ x.of t = e ∧ W.H.ctaOf a = (k.κ.val, t.1.val) ∧
  W.H.ev a = .own t (t, i) 0 (.acc ⟨bytesOf k k.r (768 + 8 * e) 8, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 64)) [(cell k C (W.H.ctaOf a).2 e).card + 4294967296] 8) (some .ret) u⟩)
/-- What it adds. -/
noncomputable def tellAdd (W : World k C) (e : Nat) (a : W.E) : Nat := (cell k C (W.H.ctaOf a).2 e).card + 4294967296

/-- What a lane has read of its block's count, further on in its round. -/
theorem count_held (Kn : Experts W) {x : Turn3} (hx : x ∈ turns3) {t : Thread k} {i p : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i = p) (hh : headOf p = x.head) (hl : x.ld < p) : W.ρ t i (ans x.ld 0) = (cell k C t.1 (x.of t)).card := by
  have hd := (turn_heads x hx).2.2.2.2.2.2.1
  obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi h (q := x.ld) (by omega) hl
  rw [m4 0 (by decide), (turn_lines1 x hx).1]
  change ((W.st t _).regs x.rl).getD 0 = _
  rw [own_count Kn hx m1 (hp.mono (by omega)) m3]; rfl
theorem at_tell (Kn : Experts W) {x : Turn3} (hx : x ∈ turns3) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = x.ad) :
    ∃ u pk, (W.runs t)[i] = ⟨[[.acc ⟨bytesOf k k.r (768 + 8 * x.of t) 8, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 64)) [(cell k C t.1 (x.of t)).card + 4294967296] 8) (some .ret) u⟩]], []⟩ ∧ (W.st t (i + 1)).regs x.ra = some (u.loaded 8 pk) := by
  have hc := cell_card (k := k) (C := C) (c := t.1) (e := x.of t)
  obtain ⟨-, -, -, h1, -, -, -, -, h2, -⟩ := turn_heads x hx
  exact at_ad hx hi hp hpc (count_held Kn hx hi hp hpc h1 h2) (by omega)
theorem tells_at (Kn : Experts W) {x : Turn3} (hx : x ∈ turns3) {t : Thread k} {i j : Nat} {y : Ev Loc} {a : W.E} (h : W.H.ev a = .own t (t, i) j y) (hpc : W.pc t i = x.ad) : Tells W (x.of t) a := by
  have hi := ev_len h
  obtain ⟨u, pk, h3, -⟩ := at_tell Kn hx hi (past_of h) hpc
  obtain ⟨rfl, rfl⟩ := rec_one h (List.getElem?_eq_getElem hi) (by rw [h3])
  have hc := cta_own h
  exact ⟨x, hx, t, i, u, hpc, rfl, hc, by rw [hc]; exact h⟩
theorem Tells.lane {e : Nat} {a : W.E} (h : Tells W e a) : ∃ x ∈ turns3, ∃ (t : Thread k) (i : Nat), W.pc t i = x.ad ∧ x.of t = e ∧ (W.H.ctaOf a).2 = t.1.val ∧ wp t < 4 ∧ t.2.val < 128 ∧ e < 384 ∧ i < (W.runs t).length ∧ W.Past t i ∧ 317 < W.pc t i ∧ W.pc t i < 437 := by
  obtain ⟨x, hx, t, i, u, h1, h2, h3, h4⟩ := h
  obtain ⟨g1, g2, g3, g4⟩ := lane_low (ev_len h4) (past_of h4) hx (by rw [h1]; simp)
  exact ⟨x, hx, t, i, h1, h2, by rw [h3], g1, g2, h2 ▸ g3, ev_len h4, past_of h4, g4⟩
theorem Tells.lt {e : Nat} {a : W.E} (h : Tells W e a) : e < 384 := by obtain ⟨_, _, _, _, -, -, -, -, -, h, -⟩ := h.lane; exact h
theorem Tells.facts {e : Nat} {a : W.E} (h : Tells W e a) : ¬W.H.IsInit a ∧ W.H.Reads a ∧ W.H.Writes a ∧ W.H.fp a = exw k e ∧ (W.H.ctaOf a).2 < 148 ∧ (∀ n, W.H.rv a = .num n → W.H.wv a = .num ((n + tellAdd W e a) % 2 ^ (8 * (exw k e).length))) ∧ W.Mine a ∧ W.H.proxy a = .generic ∧ W.H.tcgen05 a = false := by
  obtain ⟨x, hx, t, i, u, -, -, h5, h⟩ := h
  refine ⟨not_init_own h, by simp [Exec.Reads, Exec.acc?, h, Op.reads], by simp [Exec.Writes, Exec.acc?, h, Op.writes], fp_word W.set.gpu h, by rw [h5]; exact W.set.cta t, fun n hn => ?_, mine_own h, proxy_own h (by simp), by simp [Exec.tcgen05, h]⟩
  obtain rfl : u = .num n := by simpa [Exec.rv, Exec.acc?, h, Op.rv?, Op.mapR] using hn
  rw [word_length, show W.H.wv a = ((Upd.atom (.alu (.add 64)) [tellAdd W e a] 8).eval (.num n)).getD (.num n) by simp only [Exec.wv, h, Exec.acc?, Op.rmw_mapR]; rfl, add64]; rfl

/-- What a lane of the count does before its line 530 is before what clears the words. -/
theorem fore_low {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hw : wp t < 4) (h : W.pc t i < 530) : Fore W t i := by
  unfold Fore
  rw [ite_eq_left hw]
  have : (cntL (barLs 1) (W.st t) i : Int) = 0 := by
    rw [lap_weigh (by decide)]
    refine (W.way t).pot ct1 hi.le (by change W.pc t i < _; unfold tlen; omega) ?_
    change tab _ (W.pc t i) = _
    simp only [tab]; rw [show (Nat.ble 0 (W.pc t i) && Nat.blt (W.pc t i) 531) = true by rw [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, decide_eq_true_eq]; omega]; rfl
  refine ⟨by omega, fun hm => ?_⟩
  change W.pc t i ∈ [530, 784, 3278, 5803] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega
/-- Block 0 clears a word whole (791, 794, 797). -/
theorem clears_word {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∈ [791, 794, 797]) : ∃ e, e < 384 ∧ (W.runs t)[i] = ⟨[[.acc ⟨bytesOf k k.r (768 + 8 * e) 8, .write .weak 0⟩]], []⟩ := by
  have hrole := role hi hp (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega)
  rw [clear_roles _ h] at hrole
  have key : ∀ j < 32, Nat.testBit 255 j = true → j < 8 := by decide
  have := key (2 * wp t + rk t) (by have := W.wp_lt t; have := rk_lt t; omega) hrole
  have ht : t.2.val < 128 := by have h : wp t < 4 := by omega
                                unfold wp at h; omega
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hB := (W.set.buf_low W.set.gpu).1
  have hpc : ∃ K < 3, W.pc t i = 791 + 3 * K := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h
    exacts [⟨0, by decide, h⟩, ⟨1, by decide, h⟩, ⟨2, by decide, h⟩]
  obtain ⟨K, hK, hpc⟩ := hpc
  obtain ⟨l1, l2⟩ := clear_lines K hK
  refine ⟨t.2.val + 128 * K, by omega, ?_⟩
  have ha : (W.st t i).val (env k t) (.disp 606 64 ((768 + 1024 * K : Nat) : Int)) = some (C.buffer k.r k.r + (768 + 8 * (t.2.val + 128 * K))) := by
    rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = _ from hpc]; exact l2), disp_eval]
    simp only [Term.eval, op_mov, op_add, op_wide32, buf_at hi.le hp (by omega) (by unfold tlen; omega), (tid_num hi.le).1]
    exact congrArg some (clear_num ht hK hB)
  exact N.rec_st1 (y := 0) ((congrArg line hpc).trans l1) ha (W.set.bytes_buf t W.set.gpu (by unfold At.size; omega) (by decide) (by decide) (by omega)) rfl
/-- The clears of the rank's words are behind the farewell. -/
theorem clear_aft {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∈ [791, 794, 797]) : Aft W t i := by
  have hrole := role hi hp (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega)
  rw [clear_roles _ h] at hrole
  have key : ∀ j < 32, Nat.testBit 255 j = true → j < 8 := by decide
  have := key (2 * wp t + rk t) (by have := W.wp_lt t; have := rk_lt t; omega) hrole
  refine .inl ⟨by omega, ?_⟩
  have : (cntL (barLs 1) (W.st t) i : Int) = 2 := by
    rw [lap_weigh (by decide)]
    refine (W.way t).pot ct1' hi.le (by change W.pc t i < _; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; unfold tlen; omega) ?_
    change tab _ (W.pc t i) = _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h <;> rw [h] <;> rfl
  omega

theorem tells_src (U : W.X.Each Uses) (B : Begins W) (Kn : Experts W) {e : Nat} {a w : W.E} {l : Loc} (ha : Tells W e a) (hrf : W.H.rf w l a) : Opening W.X k.j k.r l 0 w ∨ Tells W e w := by
  obtain ⟨hw, -, hwl, hal⟩ := W.ha.wf.rf_wf _ _ _ hrf
  have f := ha.facts
  have he := ha.lt
  have hal' : l ∈ exw k e := by rw [← f.2.2.2.1]; exact hal
  obtain ⟨q, hq, rfl⟩ := mem_word.1 hal'
  obtain ⟨p1, p2⟩ := exw_private he hq
  refine (found U (B.counts _ p2) p1 f.2.2.2.2.2.2.1 hrf).imp_right fun hm => ?_
  obtain ⟨t', i', j', b, g1, g2⟩ := counts_write hm hw hwl p2
  have hi' := ev_len g1
  have hp' := past_of g1
  have g2 : (∃ x ∈ turns3, W.pc t' i' = x.ad) ∨ W.pc t' i' ∈ [791, 794, 797] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at g2 ⊢
    rcases g2 with h | h | h | h
    exacts [.inl ⟨_, .head _, h⟩, .inl ⟨_, .tail _ (.head _), h⟩, .inl ⟨_, .tail _ (.tail _ (.head _)), h⟩, .inr h]
  rcases g2 with ⟨x, hx, g2⟩ | g2
  · have T := tells_at Kn hx g1 g2
    have h3 := hwl
    unfold Exec.In at h3
    rw [T.facts.2.2.2.1] at h3
    obtain ⟨q', hq', h4⟩ := mem_word.1 h3
    have h4 : 768 + 8 * e + q = 768 + 8 * x.of t' + q' := (Front.Loc.heap.inj (Prod.mk.inj h4).2).2
    rwa [show x.of t' = e by omega] at T
  · exfalso
    have hc := clears_word hi' hp' g2
    obtain ⟨e', he', hrc⟩ := hc
    obtain ⟨rfl, rfl⟩ := rec_one g1 (List.getElem?_eq_getElem hi') (by rw [hrc])
    obtain ⟨x, hx, t, i, u, h1, h2, h3, h6⟩ := ha
    obtain ⟨r1, -, -, r2⟩ := lane_low (ev_len h6) (past_of h6) hx (by rw [h1]; simp)
    refine W.ha.not_cause_rf hrf (W.ha.base_cause (grid_cross U B h6 g1 (fore_low (ev_len h6) r1 (by omega)) (clear_aft hi' hp' g2) f.2.2.2.2.2.2.2.2 (by simp [Exec.tcgen05, g1])) f.2.2.2.2.2.2.2.1 (proxy_own g1 (by simp)) ?_)
    rw [W.X.address_word W.set.gpu W.set.gpu (by decide) W.set.number h6 f.2.2.2.1, W.X.address_word W.set.gpu W.set.gpu (by decide) W.set.number g1 (fp_word W.set.gpu g1)]

open Classical in
noncomputable def tellers (W : World k C) (e : Nat) : Finset W.E := W.X.fin.toFinset.filter (Tells W e)
open Classical in
theorem mem_tellers {e : Nat} {a : W.E} : a ∈ tellers W e ↔ Tells W e a := by
  unfold tellers
  rw [Finset.mem_filter, Set.Finite.mem_toFinset]
  exact ⟨fun h => h.2, fun h => ⟨h.facts.1, h⟩⟩
/-- Two accesses of the same bytes for the whole device, by threads of the launch, are atomic with one another. -/
theorem gpu_atomic {a b : W.E} {t u : Thread k} {r r' : k.Th × Nat} {j j' : Nat} {fp : List Loc} {x y : Op Empty .thread} (ha : W.H.ev a = .own t r j (.acc ⟨fp, x⟩)) (hb : W.H.ev b = .own u r' j' (.acc ⟨fp, y⟩)) (hx : x.scope? = some .gpu) (hy : y.scope? = some .gpu) : W.H.AtomicWith a b := by
  have at_ : ∀ {e : W.E} {t : Thread k} {r j x}, W.H.ev e = .own t r j x → W.H.launchAt e = k.κ.val := fun {e t r j x} h => by
    have h2 : W.H.launchAt e = W.H.launchOf (k.th t) := by unfold Exec.launchAt Exec.cluOf Exec.launchOf Exec.ctaOf; rw [h, show W.H.thOf e = some (k.th t) by simp [Exec.thOf, h]]
    exact h2.trans (W.X.launch (k.th t))
  have dev : W.H.deviceOf a = W.H.deviceOf b := by unfold Exec.deviceOf; rw [at_ ha, at_ hb]
  exact .inl (MorallyStrong.of_acc ha hb (.inr ⟨by simp [ScopeIncludes, Exec.scope?, Exec.acc?, ha, hx, dev], by simp [ScopeIncludes, Exec.scope?, Exec.acc?, hb, hy, dev]⟩) (by rintro v rfl; cases hx) (by rintro v rfl; cases hy))
/-- A block tells an expert's count once. -/
theorem tells_inj (Kn : Experts W) {e : Nat} {a b : W.E} (ha : Tells W e a) (hb : Tells W e b) (h : (W.H.ctaOf a).2 = (W.H.ctaOf b).2) : a = b := by
  obtain ⟨x, hx, t, i, h1, h2, h3, -, h4, -, h5, h6, h7, h8⟩ := ha.lane
  obtain ⟨y, hy, t', i', g1, g2, g3, -, g4, -, g5, g6, -⟩ := hb.lane
  obtain ⟨rfl, h9⟩ := turn_ext hx hy h4 g4 (h2.trans g2.symm)
  obtain rfl : t = t' := Prod.ext (Fin.ext (h3.symm.trans (h.trans g3))) (Fin.ext h9)
  obtain rfl := only_once (turn_once x hx).2.1 (by omega) h5 g5 h1 g1
  obtain ⟨x', hx', t1, i1, u, k1, k2, k3, k4⟩ := ha
  obtain ⟨y', hy', t2, i2, v, l1, l2, l3, l4⟩ := hb
  have p1 := lane_low (ev_len k4) (past_of k4) hx' (by rw [k1]; simp)
  have p2 := lane_low (ev_len l4) (past_of l4) hy' (by rw [l1]; simp)
  obtain ⟨rfl, q1⟩ := turn_ext hx' hy' p1.2.1 p2.2.1 (k2.trans l2.symm)
  obtain rfl : t1 = t2 := Prod.ext (Fin.ext (by have := congrArg Prod.snd k3; have := congrArg Prod.snd l3; simp only at *; omega)) (Fin.ext q1)
  obtain rfl := only_once (turn_once x' hx').2.1 (by omega) (ev_len k4) (ev_len l4) k1 l1
  obtain ⟨u, pk, h7, -⟩ := at_tell Kn hx' (ev_len k4) (past_of k4) k1
  exact own_one (List.getElem?_eq_getElem (ev_len k4)) (by rw [h7]; rfl) k4 l4

theorem tell_tally (U : W.X.Each Uses) (B : Begins W) (Kn : Experts W) {e : Nat} (he : e < 384) : W.H.Summed (exw k e) (fun l w => Opening W.X k.j k.r l 0 w) (tellers W e) 0 (tellAdd W e) where
  ne := word_ne (by decide)
  bits := exw_bits W
  base l hl w hw a ha hco := by
    have f := (mem_tellers.1 ha).facts
    have h3 : W.H.In a l := by unfold Exec.In; rw [f.2.2.2.1]; exact hl
    obtain ⟨q, -, rfl⟩ := mem_word.1 hl
    exact W.ha.co_cycle hco (hw.next (mine_of f.2.2.2.2.2.2.1) (kernel_call W.set.gpu).2 (kernel_call W.set.gpu).1.ge f.2.2.1 h3 ((U k.κ W.set ⟨a, f.2.2.2.2.2.2.1⟩).plain (e := a) f.2.2.2.2.2.2.1 (.inl f.2.1) h3).1)
  start r hr hf hs := by rw [fresh_word hr hf hs, Nat.zero_mod]
  rmw a ha := let f := (mem_tellers.1 ha).facts; ⟨f.2.1, f.2.2.1, f.2.2.2.1⟩
  step a ha := (mem_tellers.1 ha).facts.2.2.2.2.2.1
  atomic a ha b hb := by
    obtain ⟨-, -, t, i, u, -, -, -, h⟩ := mem_tellers.1 ha
    obtain ⟨-, -, t', i', u', -, -, -, h'⟩ := mem_tellers.1 hb
    exact gpu_atomic h h' rfl rfl
  src a ha w l hrf := (tells_src U B Kn (mem_tellers.1 ha) hrf).imp_right mem_tellers.2
end World
end Lachesis.MegaMoeEightGpus
