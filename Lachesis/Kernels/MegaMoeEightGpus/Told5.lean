import Kernels.MegaMoeEightGpus.Told2
import Kernels.MegaMoeEightGpus.ToldN

/-! # The three announcements in numbers

Between the passes lane `T` of the first 128 threads of a block speaks three times: for experts `T`, `T + 128` and `T + 256`. Each time it adds its block's count of the expert to the rank's word (332, 368, 405), and if it was the last block to do so it tells the expert's rank. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem ex_num {B e o : Nat} (he : e < 512) (ho : o ≤ 33536) (hB : B + At.size ≤ 2 ^ 64) : (((B + e % 2 ^ 32 * (8 % 2 ^ 32)) % 2 ^ 64 + o) % 2 ^ 64 + 0) % 2 ^ 64 = B + (o + 8 * e) := by unfold At.size at hB; omega
theorem or_mark {x : Nat} (h : x < 2 ^ 32) : AluOp.apply (.or 64) [x, 4294967296] = x + 4294967296 := by
  rw [op_or, Nat.lor_comm, show (4294967296 : Nat) = 2 ^ 32 * 1 by rfl, ← Nat.two_pow_add_eq_or_of_lt h]; omega
theorem mark_num (x : Nat) : AluOp.apply (.or 64) [AluOp.apply (.and 64) [x, 4294967295], 4294967296] = x % 2 ^ 32 + 4294967296 := by
  rw [op_and, show (4294967295 : Nat) = 2 ^ 32 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (show x % 2 ^ 32 < 2 ^ 64 by omega), or_mark (Nat.mod_lt _ (by decide))]
theorem sum_num {ρ : Valuation} {a b n : Nat} (hn : (ρ a + ρ b) % 2 ^ 32 = n) : (sumT a b).eval ρ % 2 ^ (8 * 8) = n + 4294967296 := by
  unfold sumT
  simp only [Term.eval, op_add, mark_num]
  omega
/-- The address of a word of rank `q`'s buffer at `B'`, from the rank's own at `B` and what to add. -/
theorem put_num {B B' e r : Nat} (hB : B + At.size ≤ 2 ^ 64) (hB' : B' + At.size ≤ 2 ^ 64) (he : e < 48) (hr : r < 8) : (((B + (8 * e + r) % 2 ^ 64 * 2 ^ 3 % 2 ^ 64) % 2 ^ 64 + (B' + 2 ^ 64 - B) % 2 ^ 64) % 2 ^ 64 + 17152) % 2 ^ 64 % 2 ^ 64 = B' + At.count e r := by unfold At.size At.count at *; omega
theorem red_num {B B' e : Nat} (hB : B + At.size ≤ 2 ^ 64) (hB' : B' + At.size ≤ 2 ^ 64) (he : e < 48) : (((B + 8 * e) % 2 ^ 64 + (B' + 2 ^ 64 - B) % 2 ^ 64) % 2 ^ 64 + 33536) % 2 ^ 64 % 2 ^ 64 = B' + At.sum e := by unfold At.size At.sum at *; omega

theorem put_eval' {ρ : Valuation} {X : Term} {d B y z r : Nat} (h1 : ρ 1036 = B) (h2 : ρ d = z) (h3 : X.eval ρ = y) (h4 : ρ 2684 = r) : (tell_putT X d).eval ρ = (((B + (y + r) % 2 ^ 64 * 2 ^ 3 % 2 ^ 64) % 2 ^ 64 + z) % 2 ^ 64 + 17152) % 2 ^ 64 % 2 ^ 64 := by
  rw [tell_putT, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
  simp only [Term.eval, op_add, op_shl _ _ _ (show 3 ≤ 64 by decide) (show 3 < 2 ^ 32 by decide), h1, h2, h3, h4, Nat.add_zero]
theorem ex_eval {ρ : Valuation} {o B e : Nat} (h1 : ρ 1036 = B) (h2 : ρ 1 = e) : (exT o).eval ρ = (((B + e % 2 ^ 32 * (8 % 2 ^ 32)) % 2 ^ 64 + o) % 2 ^ 64 + 0) % 2 ^ 64 := by
  rw [exT, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
  simp only [Term.eval, op_mov, op_add, op_wide32, h1, h2]
theorem red_eval {ρ : Valuation} {Y : Term} {d B y z : Nat} (h1 : ρ 1036 = B) (h2 : ρ d = z) (h3 : Y.eval ρ = y) : (redT Y d).eval ρ = (((B + y) % 2 ^ 64 + z) % 2 ^ 64 + 33536) % 2 ^ 64 % 2 ^ 64 := by
  rw [redT, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
  simp only [Term.eval, op_add, h1, h2, h3, Nat.add_zero]

theorem arity_add : (AtomOp.alu (.add 64)).arity = 1 := rfl
/-- The expert for which thread `t` speaks in round `x`. -/
def Turn3.of (x : Turn3) (t : Thread k) : Nat := t.2.val + 128 * x.K

namespace World
theorem lane_low {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) {x : Turn3} (hx : x ∈ turns3) (h : W.pc t i ∈ [x.ld, x.ad, x.st, x.br, x.pr, x.pu, x.fe, x.re]) : wp t < 4 ∧ t.2.val < 128 ∧ x.of t < 384 ∧ 317 < W.pc t i ∧ W.pc t i < 437 := by
  have hb : 317 < W.pc t i ∧ W.pc t i < 437 := by
    obtain ⟨-, -, -, -, -, -, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, -⟩ := turn_heads x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
  have hrole := role hi hp (by omega)
  rw [turn_roles x hx _ h] at hrole
  have key : ∀ j < 32, Nat.testBit 255 j = true → j < 8 := by decide
  have := key (2 * wp t + rk t) (by have := W.wp_lt t; have := rk_lt t; omega) hrole
  have h2 : wp t < 4 := by omega
  have h3 : t.2.val < 128 := by unfold wp at h2; omega
  have := (turn_heads x hx).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨h2, h3, by unfold Turn3.of; omega, hb⟩
theorem tid_def (t : Thread k) : 32 * wp t + ln t = t.2.val := by unfold wp ln; omega
theorem word_bytes (W : World k C) {t : Thread k} {e : Nat} (he : e < 384) : (env k t).bytes (.sp .shared) 4 4 (rk t * 2 ^ 24 + 1024 + 4 * e) = some (cword k t.1 e) := by
  have := W.set.bytesOwn t (al := 4) (n := 4) (o := 4 * e) (by unfold smBytes; omega) (by decide) (by omega) (by decide)
  rwa [adr_def] at this

/-- Lines 153 to 186: a count is 0. -/
theorem at_zero {t : Thread k} {i m : Nat} (hm : m < 12) (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 153 + 3 * m) : wp t = 0 ∧ (W.runs t)[i] = ⟨[[.acc ⟨cword k t.1 (ln t + 32 * m), .write .weak 0⟩]], []⟩ := by
  obtain ⟨h1, h2, h3⟩ := zero_lines m hm
  have hrole := role hi hp (by omega)
  rw [hpc, h3] at hrole
  have key : ∀ j < 32, Nat.testBit 3 j = true → j < 2 := by decide
  have := key (2 * wp t + rk t) (by have := W.wp_lt t; have := rk_lt t; omega) hrole
  exact ⟨by omega, (W.nx (List.getElem?_eq_getElem hi)).rec_st1 (y := 0) ((congrArg line hpc).trans h1) (val hi hp hpc (by omega) _ _ h2 (fun _ => rfl)) (word_bytes W (by have := ln_lt t; omega)) rfl⟩
/-- The lane reads its expert's count (327, 365, 402). -/
theorem at_ld {x : Turn3} (hx : x ∈ turns3) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = x.ld) : ∃ u pk, (W.runs t)[i] = ⟨[[.acc ⟨cword k t.1 (x.of t), .read .weak .ret u⟩]], []⟩ ∧ (W.st t (i + 1)).regs x.rl = some (u.loaded 4 pk) := by
  obtain ⟨-, -, h3, h4⟩ := lane_low hi hp hx (by rw [hpc]; simp)
  have ha := val hi hp hpc (by omega) _ _ (turn_nums x hx).1 (fun _ => rfl)
  rw [tid_def] at ha
  exact (W.nx (List.getElem?_eq_getElem hi)).rec_ld1 ((congrArg line hpc).trans (turn_lines1 x hx).1) ha (word_bytes W h3)
/-- It stores there what it read of the rank's word (333, 369, 406), for the second pass. -/
theorem at_st {x : Turn3} (hx : x ∈ turns3) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = x.st) : (W.runs t)[i] = ⟨[[.acc ⟨cword k t.1 (x.of t), .write .weak (W.ρ t i (ans x.ad 0) % 2 ^ (8 * 4))⟩]], []⟩ := by
  obtain ⟨-, -, h3, h4⟩ := lane_low hi hp hx (by rw [hpc]; simp)
  have ha := val hi hp hpc (by omega) _ _ (turn_nums x hx).2.1 (fun _ => rfl)
  rw [tid_def] at ha
  have N := W.nx (List.getElem?_eq_getElem hi)
  exact N.rec_st1 ((congrArg line hpc).trans (turn_lines1 x hx).2.2) ha (word_bytes W h3) (rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = x.st from hpc]; exact (turn_terms x hx).2.2.1))
/-- It adds to the rank's word (332, 368, 405). -/
theorem at_ad {x : Turn3} (hx : x ∈ turns3) {t : Thread k} {i n : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = x.ad) (hn : W.ρ t i (ans x.ld 0) = n) (hs : n < 2 ^ 32) :
    ∃ u pk, (W.runs t)[i] = ⟨[[.acc ⟨bytesOf k k.r (768 + 8 * x.of t) 8, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 64)) [n + 4294967296] 8) (some .ret) u⟩]], []⟩ ∧ (W.st t (i + 1)).regs x.ra = some (u.loaded 8 pk) := by
  obtain ⟨-, h2, h3, h4⟩ := lane_low hi hp hx (by rw [hpc]; simp)
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hB := (W.set.buf_low W.set.gpu).1
  have hK := (turn_heads x hx).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨t1, t2, -⟩ := turn_terms x hx
  have ha : (W.st t i).val (env k t) (.disp x.aa 64 0) = some (C.buffer k.r k.r + (768 + 8 * x.of t)) := by
    rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = x.ad from hpc]; exact t1)]
    refine congrArg some ((ex_eval (buf_at hi.le hp (by omega) (by unfold tlen; omega)) (tid_num hi.le).1).trans ((ex_num (by omega) (by omega) hB).trans ?_))
    unfold Turn3.of; omega
  have hv : [Src.reg x.sa].mapM ((W.st t i).val (env k t)) = some [n + 4294967296] := by
    have := rd_ok N.win N.lt32 N.on.2 (a := .reg x.sa) (by rw [show (W.st t i).pc = x.ad from hpc]; exact t2)
    simp only [Term.eval, hn, or_mark hs] at this
    simp only [List.mapM_cons, List.mapM_nil, this]; rfl
  obtain ⟨u, pk, g1, g2⟩ := N.rec_atom ((congrArg line hpc).trans (turn_lines1 x hx).2.1) ha (W.set.bytes_buf t W.set.gpu (by unfold At.size; omega) (by decide) (by decide) (by omega)) hv rfl
  exact ⟨u, pk, by rw [g1, List.map_singleton, Nat.mod_eq_of_lt (by omega)], g2⟩

/-- The rank's number, and how far off the expert's rank's buffer lies, as the last lane has them. -/
theorem rank_at {x : Turn3} (hx : x ∈ turns3) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = x.pu ∨ W.pc t i = x.re) :
    W.ρ t i 2684 = k.r ∧ W.ρ t i (ans x.pr 0) = (C.buffer k.r (x.of t / 48) + 2 ^ 64 - C.buffer k.r k.r) % 2 ^ 64 := by
  have T := W.way t
  obtain ⟨-, h2, h3, h4, h5⟩ := lane_low hi hp hx (by rcases hpc with h | h <;> rw [h] <;> simp)
  obtain ⟨a1, a2, a3, -, -, -, b1, -, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩ := turn_heads x hx
  obtain ⟨p1, p2, p3⟩ := W.set.host.peers
  constructor
  · obtain ⟨j, g1, g2, g3⟩ := T.since_dom dom323 hi.le (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; change 324 ≤ W.pc t i ∧ W.pc t i < 437; have := turn_late x hx; omega) (by change W.pc t i < _; unfold tlen; omega)
    have h6 := World.param p323 (i := j) (by omega) (hp j g1) (hp.mono g1.le) g2
    have h7 := T.gave (i := j) (by omega) (k := 0) (r := 214) (by rw [g2]; rfl) (by decide)
    rw [g2, h6] at h7
    have h8 := T.hold_ans (K := 323) (k := 0) (i := j + 1) (j := i) (by decide) (by decide) (by omega) hi.le fun m h7 h8 h9 => by
      have := g3 m (by omega) (by omega)
      rw [h9] at this; cases this
    change W.ρ t i (ans 323 0) = _
    rw [h8, h7]; exact p3
  · obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi rfl (q := x.pr) (by rcases hpc with h | h <;> rw [h] <;> omega) (by rcases hpc with h | h <;> rw [h] <;> omega)
    have h6 := val m1 (hp.mono m2.le) m3 (by omega) _ _ (turn_nums x hx).2.2.1 (fun _ => rfl)
    rw [tid_def] at h6
    have h7 := param_at (v := ⟨parName 3, .param, 2 ^ 18 * 4, 592, 8, []⟩) m1 (hp _ m2) m3 (turn_lines2 x hx).2.1 h6 (by decide) (by omega) (by rfl) (by show _ ≤ 592; unfold Turn3.of at h3; omega) (by rfl)
    rw [m4 0 (by decide), (turn_lines2 x hx).2.1]
    change ((W.st t _).regs x.rp).getD 0 = _
    rw [h7, Option.getD_some]
    have := p2 (x.of t / 48) (by omega)
    rw [ite_eq_left (by omega)] at this; exact this

/-- The last lane stores the rank's count of the expert at its rank (355, 392, 429), -/
theorem at_pu {x : Turn3} (hx : x ∈ turns3) {t : Thread k} {i n : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = x.pu) (hn : (W.ρ t i (ans x.ad 0) + W.ρ t i (ans x.ld 0)) % 2 ^ 32 = n) :
    (W.runs t)[i] = ⟨[[.acc ⟨bytesOf k (x.of t / 48) (At.count (x.of t % 48) k.r) 8, .write (.strong .relaxed .sys) (n + 4294967296)⟩]], []⟩ := by
  obtain ⟨-, h2, h3, h4⟩ := lane_low hi hp hx (by rw [hpc]; simp)
  have N := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨r1, r2⟩ := rank_at hx hi hp (.inl hpc)
  obtain ⟨X, g1, g2⟩ := (Option.any_eq_true _ _).1 (turn_far x hx).1
  rw [decide_eq_true_eq] at g2
  have g3 := val hi hp hpc (by omega) _ _ (turn_nums x hx).2.2.2.1 (fun _ => rfl)
  rw [tid_def, rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = x.pu from hpc]; exact g1)] at g3
  have g3 : X.eval (W.ρ t i) = 8 * (x.of t % 48) := Option.some.inj g3
  have hr := W.set.gpu
  have ha : (W.st t i).val (env k t) (.disp x.av 64 0) = some (C.buffer k.r (x.of t / 48) + At.count (x.of t % 48) k.r) := by
    have hq : x.of t / 48 < 8 := by omega
    rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = x.pu from hpc]; exact g2)]
    exact congrArg some ((put_eval' (buf_at hi.le hp (by omega) (by unfold tlen; omega)) r2 g3 r1).trans (put_num (W.set.buf_low hr).1 (W.set.buf_low hq).1 (Nat.mod_lt _ (by decide)) hr))
  have hv := rd_ok N.win N.lt32 N.on.2 (a := .reg x.vs) (by rw [show (W.st t i).pc = x.pu from hpc]; exact (turn_terms x hx).2.2.2.2.1)
  rw [← sum_num hn, N.rec_st1 ((congrArg line hpc).trans (turn_lines2 x hx).2.2) ha (W.set.bytes_buf t (by omega) (by unfold At.count At.size; omega) (by decide) (by decide) (by unfold At.count; omega)) hv]
theorem re_addr {x : Turn3} (hx : x ∈ turns3) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = x.re) : (W.st t i).val (env k t) (.disp x.rr 64 0) = some (C.buffer k.r (x.of t / 48) + At.sum (x.of t % 48)) := by
  obtain ⟨-, h2, h3, h4⟩ := lane_low hi hp hx (by rw [hpc]; simp)
  have N := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨-, r2⟩ := rank_at hx hi hp (.inr hpc)
  obtain ⟨Y, g1, g2⟩ := (Option.any_eq_true _ _).1 (turn_far x hx).2
  rw [decide_eq_true_eq] at g2
  have g3 := val hi hp hpc (by omega) _ _ (turn_nums x hx).2.2.2.2 (fun _ => rfl)
  rw [tid_def, rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = x.re from hpc]; exact g1)] at g3
  have g3 : Y.eval (W.ρ t i) = 8 * (x.of t % 48) := Option.some.inj g3
  have hq : x.of t / 48 < 8 := by omega
  rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = x.re from hpc]; exact g2)]
  exact congrArg some ((red_eval (buf_at hi.le hp (by omega) (by unfold tlen; omega)) r2 g3).trans (red_num (W.set.buf_low W.set.gpu).1 (W.set.buf_low hq).1 (Nat.mod_lt _ (by decide))))
/-- and adds it to the expert's sum there (362, 399, 436). -/
theorem at_re {x : Turn3} (hx : x ∈ turns3) {t : Thread k} {i n : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = x.re) (hn : (W.ρ t i (ans x.ad 0) + W.ρ t i (ans x.ld 0)) % 2 ^ 32 = n) :
    ∃ u, (W.runs t)[i] = ⟨[[.acc ⟨bytesOf k (x.of t / 48) (At.sum (x.of t % 48)) 8, .rmw (.strong (.relaxed, .release) .sys) (.atom (.alu (.add 64)) [n + 4294967296] 8) none u⟩]], []⟩ := by
  have ha := re_addr hx hi hp hpc
  have h3 := (lane_low hi hp hx (by rw [hpc]; simp)).2.2.1
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hv := rd_ok N.win N.lt32 N.on.2 (a := .reg x.vs) (by rw [show (W.st t i).pc = x.re from hpc]; exact (turn_terms x hx).2.2.2.2.2)
  have hb := W.set.bytes_buf t (q := x.of t / 48) (o := At.sum (x.of t % 48)) (w := 8) (by omega) (by unfold At.sum At.size; omega) (by decide) (by decide) (by unfold At.sum; omega)
  rw [← sum_num hn]
  exact N.rec_red1 ((congrArg line hpc).trans (turn_lines3 x hx).2) arity_add ha hb hv
end World
end Lachesis.MegaMoeEightGpus
