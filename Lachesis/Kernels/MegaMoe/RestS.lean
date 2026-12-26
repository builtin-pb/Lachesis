import Kernels.MegaMoe.RestZ
import Kernels.MegaMoe.OthersY

/-! # A run that ends leaves the buffer's first words as one more launch does -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u : Thread k} {i j o p : Nat}

/-- How often the lane that counts has been at line 1163, by its line. -/
def x1163 : List (Nat × Nat × Int) := [(0, 124, 0), (148, 155, 0), (240, 245, 0), (246, 876, 0), (891, 1164, 0), (1164, 1170, 1), (5923, 5924, 1), (5924, 5929, 0)]
theorem count_line : tabX 3 [(1142, 5923), (1160, 1166)] x1163 [(1163, 1)] = true ∧ line 1163 = (none, .red (.strong (.relaxed, .relaxed) .gpu) (.sp .global) 4 1 (.alu (.add 32)) (.disp 863 64 0) [.reg 864]) ∧
    ((rd (bankAt 1163) (.disp 863 64 0)).any fun t => sameT (strip t) (.disp (.binary (.add 64) (.var 1036) (.lit 16)) 64 0)) = true ∧ rd (bankAt 1163) (.reg 864) = some (.lit 1) ∧
    line 1160 = (some (860, true), .bra 1166) ∧ look (bankAt 1160) 860 = some (.binary (.setp .ne 32 false) (.unary .mov (.var 1)) (.lit 0)) := by decide +kernel
theorem byte_bits {n x b : Nat} (h : n % 2 ^ 32 = x % 2 ^ 32) (hb : b < 4) : bits n (8 * b) 8 = bits x (8 * b) 8 := by
  unfold bits; interval_cases b <;> omega

namespace World
/-- A word of four bytes that one write is the last to all of. -/
theorem word_ends {e : W.E} {n x : Nat} (ho : o + 4 ≤ 28) (hf : W.H.fp e = gl k (bufA k + o) 4) (hv : W.H.wv e = .num n) (hn : n % 2 ^ 32 = x % 2 ^ 32) (H : ∀ w l, l ∈ gl k (bufA k + o) 4 → W.LastW w l → w = e) : ∀ b < 4, W.EndsAs (MegaMoe.buf (o + b)) (bits x (8 * b) 8) := fun b hb w hw => by
  obtain ⟨-, h1⟩ := gl_at W (v := bufA k + o) (w := 4) (by omega) (by omega)
  obtain ⟨l, h2, h3⟩ := h1 b hb
  rw [Nat.add_assoc, show k.allocLoc 1 (bufA k + (o + b)) = some (MegaMoe.buf (o + b)) from W.set.arr_loc .buffer (show o + b < 371311872 by omega)] at h3
  cases h3
  obtain rfl := H w _ (List.mem_of_getElem? h2) hw
  exact ⟨b, n, by rw [hf]; exact h2, hv, byte_bits hn hb⟩

/-- A word that nobody writes stays as the launches before left it. -/
theorem old_ends {v : Nat} (ho : (o, v) ∈ after C.before) (h28 : o + 4 ≤ 28) (H : ∀ w l, l ∈ gl k (bufA k + o) 4 → W.H.In w l → W.H.Writes w → W.H.IsInit w) : ∀ b < 4, W.EndsAs (MegaMoe.buf (o + b)) (bits v (8 * b) 8) := fun b hb w hw => by
  obtain ⟨-, h1⟩ := gl_at W (v := bufA k + o) (w := 4) (by omega) (by omega)
  obtain ⟨l, h2, h3⟩ := h1 b hb
  have h4 := h3
  rw [Nat.add_assoc, show k.allocLoc 1 (bufA k + (o + b)) = some (MegaMoe.buf (o + b)) from W.set.arr_loc .buffer (show o + b < 371311872 by omega)] at h4
  cases h4
  obtain ⟨l', z, hz⟩ := H w _ (List.mem_of_getElem? h2) hw.2.1 hw.1
  obtain rfl : l' = MegaMoe.buf (o + b) := by simpa [Exec.In, Exec.fp, hz, eq_comm] using hw.2.1
  have this : (k.prog d).init (MegaMoe.buf (o + b)) = _ := KLaunch.Holds.init W.set.admits (W.set.host.words.1 _ ho) hb h3
  rw [← W.he.initial_value hz] at this
  subst this
  refine ⟨0, _, by simp [Exec.fp, hz, Ev.fp], by simp only [Exec.wv, hz, Exec.acc?]; rfl, ?_⟩
  unfold bits; interval_cases b <;> omega

/-- A word to which one update adds, once. -/
theorem add_ends {e : W.E} {v v' y : Nat} {sm : Strength (Rd × Wr)} {z : Val} (hv : (o, v) ∈ after C.before) (h28 : o + 4 ≤ 28) (he : W.H.ev e = .own t (t, i) 0 (.acc ⟨gl k (bufA k + o) 4, .rmw sm (.atom (.alu (.add 32)) [y % 2 ^ (8 * 4)] 4) none z⟩))
    (hy : (v + y) % 2 ^ 32 = v' % 2 ^ 32) (who : ∀ {w : W.E} {l : Loc}, l ∈ gl k (bufA k + o) 4 → W.H.In w l → W.H.Writes w → W.H.IsInit w ∨ w = e) : ∀ b < 4, W.EndsAs (MegaMoe.buf (o + b)) (bits v' (8 * b) 8) := by
  have fe : W.H.fp e = gl k (bufA k + o) 4 := by simp only [Exec.fp, he, Ev.fp]
  have we : W.H.Writes e := by simp [Exec.Writes, Exec.acc?, he, Op.writes]
  have re : W.H.Reads e := by simp [Exec.Reads, Exec.acc?, he, Op.reads]
  obtain ⟨m, hm, hm'⟩ := old_word W hv h28 re fe fun w l hrf => by
    obtain ⟨q1, -, q2, q3⟩ := W.ha.wf.rf_wf _ _ _ hrf
    rcases who (by unfold Exec.In at q3; rwa [fe] at q3) q2 q1 with h | rfl
    · exact h
    · exact (W.ha.rf_self hrf (not_init_own he)).elim
  obtain rfl : z = .num m := by simpa [Exec.rv, Exec.acc?, he, Op.rv?, Op.mapR] using hm
  have hval : W.H.wv e = .num ((m % 2 ^ 32 + y % 2 ^ 32) % 2 ^ 32 % 2 ^ 32) := by
    rw [show W.H.wv e = ((Upd.atom (.alu (.add 32)) [y % 2 ^ (8 * 4)] 4).eval (.num m)).getD (.num m) by simp only [Exec.wv, he, Exec.acc?, Op.rmw_mapR]]
    rw [show (Upd.atom (.alu (.add 32)) [y % 2 ^ (8 * 4)] 4).eval (.num m) = some (.num ((m % 2 ^ 32 + y % 2 ^ 32) % 2 ^ 32 % 2 ^ 32)) from rfl, Option.getD_some]
  exact word_ends h28 fe hval (by omega) fun w l hl hw => (who hl hw.2.1 hw.1).resolve_left (not_init_last hw we (by unfold Exec.In; rwa [fe]) (not_init_own he))

/-- Each block has added to each of the two meetings' words. -/
theorem Ended.block_adds (E : W.Ended) (hg : (o, p) ∈ gates) {c : Nat} (hc : c < 148) : ∃ a ∈ W.adds o, W.H.ctaOf a = c := by
  obtain ⟨t, i, hi, hpc, t1⟩ : ∃ (t : Thread k) (i : Nat), i < (W.runs t).length ∧ W.pc t i = p ∧ t.1.val = c := by
    rcases gate_o hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨t, t1, t2, t3⟩ := W.thread c 0 0 hc (by decide) (by decide)
      have ht : t.2.val = 0 := by unfold wp at t2; unfold ln at t3; omega
      obtain ⟨i, hi, hpc⟩ := E.visits (t := t) t1132.1 rfl (mask0 t2) fun x hx => by
        obtain rfl := List.mem_singleton.1 hx
        refine shun_br line1129.1 line1129.2 (fun i h1 _ _ => ?_) (by decide)
        simp only [Term.eval, op_mov, op_ne, (tid_num h1.le).1, ht]; decide
      exact ⟨t, i, hi, hpc, t1⟩
    · obtain ⟨t, t1, t2, t3⟩ := W.thread c 8 0 hc (by decide) (by decide)
      obtain ⟨i, hi, hpc⟩ := E.visits (t := t) t5411.1 rfl (by rw [t2]; exact (by decide : ∀ r < 2, (196608 : Nat).testBit (2 * 8 + r) = true) _ (rk_lt t)) fun x hx => by
        obtain rfl := List.mem_singleton.1 hx
        refine shun_br line5407.1 line5407.2 (fun i h1 h2 h3 => ?_) (by decide)
        simp only [Term.eval, op_mov, op_ne, (on_day h3 (by decide) E h1).2.2, ln_num h1.le, t2, t3]; decide
      exact ⟨t, i, hi, hpc, t1⟩
  obtain ⟨v, pk, h1, -⟩ := gate_rec hg hi (E.past t i) hpc (E.valid hi)
  obtain ⟨a, ha⟩ := E.past t (i + 1) i (Nat.lt_succ_self i) ((own_of (List.getElem?_eq_getElem hi)).2 (by rw [h1]; rfl) : ownAt W.runs t i 0 0 = some (gateE k o t.1 v))
  obtain ⟨-, r1, r2⟩ := gate_room hg W
  refine ⟨a, ?_, by rw [cta_own ha, t1]⟩
  simp only [adds, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  obtain ⟨l, h1, -⟩ := gate_byte hg W (j := 0) (by decide)
  have h1 := List.mem_of_getElem? h1
  exact ⟨not_init_own ha, by simp [Exec.Writes, Exec.acc?, ha, Op.writes, Op.mapR], l, h1, by simp only [Exec.In, Exec.fp, ha]; exact h1⟩

open Classical in
/-- **The two meetings' words have their top bit turned.** -/
theorem Ended.gate_word (E : W.Ended) (hg : (o, p) ∈ gates) : ∀ b < 4, W.EndsAs (MegaMoe.buf (o + b)) (bits (2 ^ 31 * ((C.before + 1) % 2)) (8 * b) 8) := fun b hb w hw => by
  have h28 : o + 4 ≤ 28 := by rcases gate_o hg with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  obtain ⟨-, h1⟩ := gl_at W (v := bufA k + o) (w := 4) (by omega) (by omega)
  obtain ⟨l, h2, h3⟩ := h1 b hb
  rw [Nat.add_assoc, show k.allocLoc 1 (bufA k + (o + b)) = some (MegaMoe.buf (o + b)) from W.set.arr_loc .buffer (show o + b < 371311872 by omega)] at h3
  cases h3
  have hl := List.mem_of_getElem? h2
  have fp_ : ∀ {a}, a ∈ W.adds o → W.H.fp a = gl k (bufA k + o) 4 ∧ W.H.Writes a ∧ ¬W.H.IsInit a := fun {a} ha => by
    obtain ⟨t, i, n, h, -⟩ := (gate_adds hg).1 ha
    exact ⟨by simp only [Exec.fp, h, Ev.fp], by simp [Exec.Writes, Exec.acc?, h, Op.writes, Op.mapR], not_init_own h⟩
  obtain ⟨a0, h4, -⟩ := E.block_adds hg (c := 0) (by decide)
  obtain ⟨f1, f2, f3⟩ := fp_ h4
  have hwi : ¬W.H.IsInit w := not_init_last hw f2 (by unfold Exec.In; rwa [f1]) f3
  have hwa : w ∈ W.adds o := (gate_adds hg).2 (gate_writer hg hl hw.2.1 hw.1 hwi)
  have all : insert w ((W.adds o).filter (W.H.co · w)) = W.adds o := by
    ext a
    simp only [Finset.mem_insert, Finset.mem_filter]
    refine ⟨fun h => h.elim (fun h => h ▸ hwa) (·.1), fun ha => ?_⟩
    by_cases hne : a = w
    · exact .inl hne
    · obtain ⟨g1, g2, g3⟩ := fp_ ha
      have hal : W.H.In a (MegaMoe.buf (o + b)) := by unfold Exec.In; rwa [g1]
      exact .inr ⟨ha, (W.ha.wf.co_total a w g2 hw.1 ⟨_, hal, hw.2.1⟩ hne).resolve_right (hw.2.2 a g2 hal)⟩
  obtain ⟨-, n, h5, h6⟩ := gate_holds hg hwa
  rw [all] at h6
  have hs : ∑ e ∈ W.adds o, inc (W.H.ctaOf e) = 2 ^ 31 := by
    have hall : ∑ c ∈ Finset.range 148, inc c = 2 ^ 31 := by decide +kernel
    rw [← Finset.sum_image (f := inc) (g := W.H.ctaOf) fun a ha b hb h => adds_one hg ha hb h, ← hall]
    congr 1
    ext c
    rw [Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨a, ha, h⟩ => h ▸ adds_cta hg ha, fun h => E.block_adds hg h⟩
  rw [hs, turned] at h6
  refine ⟨b, n, by rw [(fp_ hwa).1]; exact h2, h5, byte_bits ?_ hb⟩
  rw [h6]; omega

/-- **The launch's last word** is 0 again. -/
theorem Ended.last_word (E : W.Ended) (h1 : 128 ≤ o) (h2 : o < 136) : W.EndsAs (MegaMoe.buf o) 0 := fun w hw => by
  obtain ⟨u, u1, u2, u3⟩ := W.thread 0 8 0 (by decide) (by decide) (by decide)
  obtain ⟨m1, -, -, m4, -, -⟩ := mark_tabs
  obtain ⟨s1, s2⟩ := mark_shun (W := W) u1 u2 u3
  have hm : (196608 : Nat).testBit (2 * wp u + rk u) = true := by rw [u2]; exact (by decide : ∀ r < 2, (196608 : Nat).testBit (2 * 8 + r) = true) _ (rk_lt u)
  obtain ⟨im, g1, g2⟩ := E.visits m1 rfl hm s1
  obtain ⟨ip, k1, k2⟩ := E.visits m4 rfl hm s2
  obtain ⟨ep, f1, f2, f3⟩ := (marks_of u1 u2 u3 g1 (E.past u _) g2 k1 (E.past u _) k2).zero
  obtain ⟨-, h3⟩ := exw_at W (o := 128) (e := 0) (by omega)
  obtain ⟨l, h4, h5⟩ := h3 (o - 128) (by omega)
  rw [show 128 + 8 * 0 + (o - 128) = o by omega, show k.allocLoc 1 (bufA k + o) = some (MegaMoe.buf o) from W.set.arr_loc .buffer (show o < 371311872 by omega)] at h5
  cases h5
  obtain rfl := f3 w _ (List.mem_of_getElem? h4) hw
  exact ⟨o - 128, 0, by rw [f1]; exact h4, f2, by simp [bits]⟩

/-- The one thread that counts and signals, and its two updates. -/
theorem Ended.counted (E : W.Ended) : ∃ (t : Thread k) (i5 i3 : Nat) (e5 e3 : W.E) (z5 z3 : Val), let O := 20 + 4 * (C.before % 2)
    W.H.ev e5 = .own t (t, i5) 0 (.acc ⟨gl k (bufA k + O) 4, .rmw (.strong (.relaxed, .release) .sys) (.atom (.alu (.add 32)) [(if C.before / 2 % 2 = 0 then 1 else 4294967295) % 2 ^ (8 * 4)] 4) none z5⟩) ∧
    W.H.ev e3 = .own t (t, i3) 0 (.acc ⟨gl k (bufA k + 16) 4, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 32)) [1 % 2 ^ (8 * 4)] 4) none z3⟩) ∧
    ∀ {w : W.E} {o : Nat}, 16 ≤ o → o < 28 → W.H.In w (MegaMoe.buf o) → W.H.Writes w → W.H.IsInit w ∨ (if o < 20 then w = e3 else w = e5) := by
  obtain ⟨hB, h64, h16⟩ := buf_room W
  obtain ⟨-, -, l3, l4, l5, -, -, -, l9, l10⟩ := sig_lines
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := count_line
  obtain ⟨t, w1, w2, w3⟩ := W.thread 0 0 0 (by decide) (by decide) (by decide)
  have ht : t.2.val = 0 := by unfold wp at w2; unfold ln at w3; omega
  have s0 : ∀ i < (W.runs t).length, W.Past t i → W.pc t i = 1142 → W.pc t (i + 1) = 5923 → False := shun_br line1142.1 line1142.2 (fun i h1 _ _ => by simp only [Term.eval, op_mov, op_ne, (tid_num h1.le).2, w1]; decide) (by decide)
  have sh : W.Shuns t [(1142, 5923), (1152, 1156)] ∧ W.Shuns t [(1142, 5923), (1160, 1166)] := by
    constructor <;> intro x hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;> rcases hx with rfl | rfl
    · exact s0
    · exact shun_br l9 l10 (fun i h1 _ _ => by simp only [Term.eval, op_mov, op_ne, (tid_num h1.le).1, ht]; decide) (by decide)
    · exact s0
    · exact shun_br c5 c6 (fun i h1 _ _ => by simp only [Term.eval, op_mov, op_ne, (tid_num h1.le).1, ht]; decide) (by decide)
  obtain ⟨i5, h5, p5⟩ := E.visits sig_tabs.1 rfl (mask0 w2) sh.1
  obtain ⟨i3, h3, p3⟩ := E.visits c1 rfl (mask0 w2) sh.2
  obtain ⟨b, hb⟩ : ∃ b, b = C.before % 2 ^ 32 := ⟨_, rfl⟩
  have hb32 : b < 2 ^ 32 := hb ▸ Nat.mod_lt _ (by decide)
  have k5 := before_known h5 (E.past t i5) (by omega)
  rw [← hb] at k5
  have N5 := W.nx (List.getElem?_eq_getElem h5)
  have N3 := W.nx (List.getElem?_eq_getElem h3)
  have a5 : (W.st t i5).val (env k d t) (.disp 857 64 0) = some (bufA k + (20 + 4 * (C.before % 2))) := by
    rw [rd_ok N5.win N5.lt32 N5.on.2 (by rw [show (W.st t i5).pc = 1155 from p5]; exact l4), sigA_eval k5 (buf h5.le (E.past t i5) (by omega) N5.lt) h64 hb32]; congr 1; omega
  have a3 : (W.st t i3).val (env k d t) (.disp 863 64 0) = some (bufA k + 16) := by
    obtain ⟨tm, h6, h7⟩ := (Option.any_eq_true _ _).1 c3
    rw [rd_ok N3.win N3.lt32 N3.on.2 (by rw [show (W.st t i3).pc = 1163 from p3]; exact h6), ← strip_eval, sameT_eq h7, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
    simp only [Term.eval, op_add, buf h3.le (E.past t i3) (by omega) N3.lt]; congr 1; omega
  obtain ⟨z5, y5, v5, r5⟩ := one_red' W (List.getElem?_eq_getElem h5) (E.valid h5) ((congrArg line p5).trans l3) a5 (by omega) (by omega) (by omega) (by decide)
  obtain ⟨z3, y3, v3, r3⟩ := one_red' W (List.getElem?_eq_getElem h3) (E.valid h3) ((congrArg line p3).trans c2) a3 (by omega) (by omega) (by omega) (by decide)
  have hy5 : y5 = if C.before / 2 % 2 = 0 then 1 else 4294967295 := by
    rw [rd_ok N5.win N5.lt32 N5.on.2 (by rw [show (W.st t i5).pc = 1155 from p5]; exact l5)] at v5
    have h1 := Option.some.inj v5
    have h2 := low_bit k5 hb32
    simp only [Term.eval] at h2
    simp only [Term.eval, sigB, h2, op_eq, op_sel] at h1
    rw [← h1, show C.before / 2 % 2 = b / 2 % 2 by omega]
    rcases Nat.mod_two_eq_zero_or_one (b / 2) with h | h <;> rw [h] <;> rfl
  have hy3 : y3 = 1 := by
    rw [rd_ok N3.win N3.lt32 N3.on.2 (by rw [show (W.st t i3).pc = 1163 from p3]; exact c4)] at v3
    exact (Option.some.inj v3).symm
  obtain ⟨e5, he5⟩ := E.past t (i5 + 1) i5 (Nat.lt_succ_self _) ((own_of (List.getElem?_eq_getElem h5)).2 (by rw [r5]; rfl) : ownAt W.runs t i5 0 0 = some _)
  obtain ⟨e3, he3⟩ := E.past t (i3 + 1) i3 (Nat.lt_succ_self _) ((own_of (List.getElem?_eq_getElem h3)).2 (by rw [r3]; rfl) : ownAt W.runs t i3 0 0 = some _)
  refine ⟨t, i5, i3, e5, e3, z5, z3, by rw [he5, hy5], by rw [he3, hy3], fun {w o} h1 h2 hin hw => ?_⟩
  by_cases hi0 : W.H.IsInit w
  · exact .inl hi0
  right
  obtain ⟨t', i', j', b', q1, q2, q3⟩ := sig_writer (q := 0) ⟨h1, h2⟩ (W.set.arr_loc .buffer (show o < 371311872 by omega)) hin hi0 hw
  obtain ⟨z1, z2, z3⟩ := counts_one q2 (past_of q1) (by rcases q3 with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> decide)
  obtain rfl : t' = t := thr_ext (z1.trans w1.symm) (z2.trans w2.symm) (z3.trans w3.symm)
  rcases q3 with ⟨q3, q4⟩ | ⟨q3, q4⟩
  · rw [ite_eq_left q3]
    obtain rfl : i' = i3 := (W.way t').visit_eq q4 p3 (by
      rw [cnt_at (a := 0) c1 (mask0 w2) sh.2 q2 (past_of q1) (by rw [q4]; rfl), cnt_at (a := 0) c1 (mask0 w2) sh.2 h3 (E.past _ _) (by rw [p3]; rfl)])
    obtain ⟨rfl, -⟩ := rec_one q1 (List.getElem?_eq_getElem h3) r3
    exact own_one (List.getElem?_eq_getElem h3) (by rw [r3]; rfl) q1 he3
  · rw [ite_eq_right (by omega)]
    obtain rfl : i' = i5 := (W.way t').visit_eq q4 p5 (by
      rw [cnt_at (a := 0) sig_tabs.1 (mask0 w2) sh.1 q2 (past_of q1) (by rw [q4]; rfl), cnt_at (a := 0) sig_tabs.1 (mask0 w2) sh.1 h5 (E.past _ _) (by rw [p5]; rfl)])
    obtain ⟨rfl, -⟩ := rec_one q1 (List.getElem?_eq_getElem h5) r5
    exact own_one (List.getElem?_eq_getElem h5) (by rw [r5]; rfl) q1 he5

/-- **The buffer's words are left as the next launch needs them.** -/
theorem Ended.words (E : W.Ended) : ∀ w ∈ after (C.before + 1), ∀ b < 4, W.EndsAs (MegaMoe.buf (w.1 + b)) (bits w.2 (8 * b) 8) := by
  obtain ⟨t, i5, i3, e5, e3, z5, z3, he5, he3, who⟩ := E.counted
  have at_ : ∀ {o l}, o + 4 ≤ 28 → l ∈ gl k (bufA k + o) 4 → ∃ b < 4, l = MegaMoe.buf (o + b) := fun {o l} ho hl => by
    obtain ⟨b, h1, h2⟩ := mem_gl hl
    rw [Nat.add_assoc, show k.allocLoc 1 (bufA k + (o + b)) = some (MegaMoe.buf (o + b)) from W.set.arr_loc .buffer (show o + b < 371311872 by omega)] at h2
    exact ⟨b, h1, (Option.some.inj h2).symm⟩
  -- the signal that turns, and the other
  have turn : ∀ {o v v'}, (o, v) ∈ after C.before → o = 20 + 4 * (C.before % 2) → (v + if C.before / 2 % 2 = 0 then 1 else 4294967295) % 2 ^ 32 = v' % 2 ^ 32 → ∀ b < 4, W.EndsAs (MegaMoe.buf (o + b)) (bits v' (8 * b) 8) := fun {o v v'} h1 h2 h3 => by
    subst h2
    exact add_ends h1 (by omega) he5 h3 fun {w l} hl hin hw => by
      obtain ⟨b, hb, rfl⟩ := at_ (by omega) hl
      have := who (o := _ + b) (by omega) (by omega) hin hw
      rwa [ite_eq_right (by omega)] at this
  have stay : ∀ {o v}, (o, v) ∈ after C.before → o = 20 + 4 * (1 - C.before % 2) → ∀ b < 4, W.EndsAs (MegaMoe.buf (o + b)) (bits v (8 * b) 8) := fun {o v} h1 h2 =>
    old_ends h1 (by omega) fun w l hl hin hw => by
      obtain ⟨b, hb, rfl⟩ := at_ (by omega) hl
      have := who (o := o + b) (by omega) (by omega) hin hw
      rw [ite_eq_right (by omega)] at this
      refine this.resolve_right fun h => ?_
      subst h
      simp only [Exec.In, Exec.fp, he5, Ev.fp] at hin
      obtain ⟨b', hb', h⟩ := at_ (by omega) hin
      injection h; omega
  intro w hw
  simp only [after, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact E.gate_word (o := 0) (.head _)
  · exact E.gate_word (o := 4) (.tail _ (.head _))
  · refine add_ends (o := 16) (v := C.before % 2 ^ 32) (y := 1) (by simp [after]) (by decide) he3 (by simp only; omega) fun {w l} hl hin hw => ?_
    obtain ⟨b, hb, rfl⟩ := at_ (by decide) hl
    have := who (o := 16 + b) (by omega) (by omega) hin hw
    rwa [ite_eq_left (by omega)] at this
  · rcases Nat.mod_two_eq_zero_or_one C.before with h | h
    · refine turn (o := 20) (v := if C.before % 4 = 1 ∨ C.before % 4 = 2 then 1 else 0) (by simp [after]) (by omega) ?_
      simp only; split <;> split <;> split <;> omega
    · have := stay (o := 20) (v := if C.before % 4 = 1 ∨ C.before % 4 = 2 then 1 else 0) (by simp [after]) (by omega)
      rwa [show (if C.before % 4 = 1 ∨ C.before % 4 = 2 then 1 else 0) = if (C.before + 1) % 4 = 1 ∨ (C.before + 1) % 4 = 2 then 1 else 0 by split <;> split <;> omega] at this
  · rcases Nat.mod_two_eq_zero_or_one C.before with h | h
    · have := stay (o := 24) (v := if C.before % 4 = 2 ∨ C.before % 4 = 3 then 1 else 0) (by simp [after]) (by omega)
      rwa [show (if C.before % 4 = 2 ∨ C.before % 4 = 3 then 1 else 0) = if (C.before + 1) % 4 = 2 ∨ (C.before + 1) % 4 = 3 then 1 else 0 by split <;> split <;> omega] at this
    · refine turn (o := 24) (v := if C.before % 4 = 2 ∨ C.before % 4 = 3 then 1 else 0) (by simp [after]) (by omega) ?_
      simp only; split <;> split <;> split <;> omega
end World
end Lachesis.MegaMoe
