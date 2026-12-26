import Kernels.MegaMoeEightGpus.PlacesC
import Kernels.MegaMoeEightGpus.FarewellAll

/-!
# The clears of the counts

Behind the farewell warp `w` of block `c` has one of the 384 counts, number `4 c + w - 4`, and the list of slots that goes with it: its lanes wait until the count is there (981), clear the slots (1005 to 1031), meet (1038), and each stores 0 at the count (1041). -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- The number of the count, and of the list, that a thread's warp clears: `8 e + q` for expert `e` and sender `q`. -/
def listOf (t : Thread k) : Nat := 4 * t.1.val + wp t - 4

theorem clear_ways : domOk 974 [(975, 1042)] = true ∧ domOk 981 [(982, 1042)] = true ∧ line 974 = (some (722, true), .bra 1042) ∧ look (bankAt 974) 722 = some (.binary (.setp .gt 32 false) clearListT (.lit 383)) := by decide +kernel
theorem clear_role : ∀ p ∈ List.range' 975 67, ∀ w < 16, ∀ r < 2, (roleAt p).testBit (2 * w + r) = true → w < 4 := by
  have h : ((List.range' 975 67).all fun p => (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || Nat.blt w 4) = true := by decide +kernel
  intro p hp w hw r hr hb
  have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h p hp) w (List.mem_range.2 hw)) r (List.mem_range.2 hr)
  rw [hb, Bool.not_true, Bool.false_or, blt_dec, decide_eq_true_eq] at this; exact this
theorem count1038 : ∀ q < tlen, potOk (tab [(0, 1039, 0), (1039, 1042, 1), (6487, 6492, 0)]) [(1038, 1)] q = true := tab_ok (by decide +kernel)
theorem line1041 : line 1041 = (none, .st .weak (.sp .global) 8 (.disp 774 64 17152) [.imm 0]) := by rfl
theorem list_num' {w c : Nat} (hw : w < 16) (hc : c < 148) (h : ((w + c * 2 ^ 2 % 2 ^ 32) % 2 ^ 32 + 4294967292) % 2 ^ 32 % 2 ^ 32 ≤ 383) : 4 ≤ 4 * c + w ∧ 4 * c + w < 388 := by omega
theorem list_num {w c : Nat} (h : 4 ≤ 4 * c + w ∧ 4 * c + w < 388) : ((w + c * 2 ^ 2 % 2 ^ 32) % 2 ^ 32 + 4294967292) % 2 ^ 32 = 4 * c + w - 4 := by omega
theorem list_term {ρ : Valuation} {w c : Nat} (h1 : ρ 284 = w) (h2 : ρ 3 = c) : clearListT.eval ρ = ((w + c * 2 ^ 2 % 2 ^ 32) % 2 ^ 32 + 4294967292) % 2 ^ 32 := by
  simp only [clearListT, Term.eval, op_add, op_mov, op_shl _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide), h1, h2]
theorem wait_term {ρ : Valuation} {B l : Nat} (h : ρ 1036 = B) (hE : clearListT.eval ρ = l) (hl : l < 384) (hB : B + At.size ≤ 2 ^ 64) :
    (Term.disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.binary (.and 32) clearListT (.lit 511)) (.lit 8))) (.lit 17152)) 64 0).eval ρ = B + (17152 + 8 * l) := by
  rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
  have e : (Term.binary (.and 32) clearListT (.lit 511)).eval ρ = l := by
    rw [show (Term.binary (.and 32) clearListT (.lit 511)).eval ρ = AluOp.apply (.and 32) [clearListT.eval ρ, 511] from rfl, hE, op_and, show l &&& 511 = l % 2 ^ 9 from Nat.and_two_pow_sub_one_eq_mod l 9]; omega
  generalize Term.binary (.and 32) clearListT (.lit 511) = T at e
  simp only [Term.eval, op_add, op_wide32, h, e]
  exact count_addr hB (by omega)

namespace World
/-- Who clears: four warps of the blocks from the second on. -/
theorem list_here {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 975 ≤ W.pc t i ∧ W.pc t i < 1042) : wp t < 4 ∧ 4 ≤ 4 * t.1.val + wp t ∧ listOf t < 384 ∧ clearListT.eval (W.ρ t i) = listOf t := by
  obtain ⟨d1, -, d3, d4⟩ := clear_ways
  have hw := clear_role _ (List.mem_range'_1.2 (by omega)) _ (W.wp_lt t) _ (rk_lt t) (role hi hp (by omega))
  obtain ⟨j, j1, j2, j3⟩ := (W.way t).since_dom d1 hi.le (show within _ (W.pc t i) = true by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact h) (show W.pc t i < tlen by unfold tlen; omega)
  have j2 : W.pc t j = 974 := j2
  have hj : j < (W.runs t).length := by omega
  have c := (took_br hj j2 d3 d4).2 fun h4 => by
    have h5 := j3 (j + 1) (by omega) j1
    rw [show (W.st t (j + 1)).pc = 1042 from h4] at h5; cases h5
  have e1 := (wp_num hj.le (hp.mono j1.le) (by omega)).1
  have e2 := (tid_num (W := W) hj.le).2
  rw [show (Term.binary (.setp .gt 32 false) clearListT (.lit 383)).eval (W.ρ t j) = AluOp.apply (.setp .gt 32 false) [clearListT.eval (W.ρ t j), 383] from rfl, list_term e1 e2, op_gt] at c
  have c := ite01 c
  have h2 := list_num' (W.wp_lt t) (W.set.cta t) (by omega)
  refine ⟨hw, h2.1, by unfold listOf; omega, ?_⟩
  rw [list_term (wp_num hi.le hp (by omega)).1 (tid_num (W := W) hi.le).2, list_num h2]; rfl

/-- Two warps that clear the same count are one. -/
theorem list_mate {t u : Thread k} (ht : wp t < 4 ∧ 4 ≤ 4 * t.1.val + wp t) (hu : wp u < 4 ∧ 4 ≤ 4 * u.1.val + wp u) (h : listOf t = listOf u) : Mate t u := by
  unfold listOf at h
  exact ⟨Fin.ext (by omega), by omega⟩

/-- **The wait for the count.** -/
theorem at981 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 981) :
    ∃ (c : Cond) (u0 u1 : Val) (pk : Nat), (W.runs t)[i] = ⟨[[.acc ⟨MegaMoeEightGpus.bytesOf k k.r (17152 + 8 * listOf t) 8, .read (.strong .relaxed .sys) (.test c) u0⟩], [.acc ⟨MegaMoeEightGpus.bytesOf k k.r (17152 + 8 * listOf t) 8, .read (.strong .relaxed .sys) (.wait c) u1⟩]], []⟩ ∧
      (∃ b q, c = .exits b q true) ∧ c.eval (.num 0) = some false ∧ (W.st t (i + 1)).regs 729 = some (u1.loaded 8 pk) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨-, h4, hl, hE⟩ := list_here hi hp (by omega)
  obtain ⟨-, -, -, -, t2, -⟩ := spin_lines
  have ha : (W.st t i).val (env k t) (.disp 728 64 0) = some (C.buffer k.r k.r + (17152 + 8 * listOf t)) := by
    rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 981 from hpc]; exact t2)]
    exact congrArg some (wait_term (buf_at hi.le hp (by omega) (by unfold tlen; omega)) hE hl (W.set.buf_low W.set.gpu).1)
  have hb := W.set.bytes_buf t W.set.gpu (o := 17152 + 8 * listOf t) (w := 8) (by unfold At.size; omega) (by decide) (by decide) (by omega)
  have hln := (congrArg line hpc).trans l981
  have hv := spin_valid hi hp (by omega) hln W.set.gpu (by decide) (by decide) (by unfold At.size; omega) (by omega) ha
  have hS := iter_two (e := env k t) (s := W.st t i) (u := 729) (y := 730) (x := 731) (m := 4294967296) (n := 18446744069414584320) (b := .imm 18446744069414584320) (o := .and 64) (c := .ne) (w := 64) (sg := false) rfl (fun _ => rfl) (fun z => rfl) (by decide)
  obtain ⟨c, u0, u1, pk, h2, h3, h5, h6⟩ := N.rec_spin (f := fun z => AluOp.apply (.setp .ne 64 false) [AluOp.apply (.and 64) [z, 18446744069414584320], 4294967296]) hln hv ha hb (by simp) hS (fun z => by simp only [TState.set, ite_true])
  refine ⟨c, u0, u1, pk, h2, h5, by rw [h3]; decide, ?_⟩
  rw [h6]; simp [TState.adv, TState.set]

/-- **The clear of the count.** -/
theorem at1041 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 1041) : (W.runs t)[i] = ⟨[[.acc ⟨MegaMoeEightGpus.bytesOf k k.r (17152 + 8 * listOf t) 8, .write .weak 0⟩]], []⟩ := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨-, h4, hl, hE⟩ := list_here hi hp (by omega)
  obtain ⟨h1, -⟩ := t1041
  have h3 := List.all_eq_true.1 h1 (.disp 774 64 17152, 8) (by rw [line1041]; exact .head _)
  rw [Bool.and_eq_true] at h3
  obtain ⟨tm, g4, g5⟩ := (Option.any_eq_true _ _).1 h3.2
  have h6 := rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 1041 from hpc]; exact g4)
  rw [sameT_eq g5, count_term (buf_at hi.le hp (by omega) (by unfold tlen; omega)) (buf_room W W.set.gpu).2.1 (by rw [hE]; exact hl), hE] at h6
  exact N.rec_st1 (y := 0) ((congrArg line hpc).trans line1041) h6 (W.set.bytes_buf t W.set.gpu (by unfold At.size; omega) (by decide) (by decide) (by omega)) rfl

/-- What a store at a plain line records. -/
theorem st_op {t : Thread k} {i j : Nat} {b : Access Loc Empty .thread} {a : W.E} (h : W.H.ev a = .own t (t, i) j (.acc b)) {sm : Strength Wr} {sp : Win} {w : Nat} {x : Src Nat} {xs : List (Src Nat)} (hl : line (W.pc t i) = (none, .st sm sp w x xs)) : ∃ n, b.op = .write sm n := by
  have hr := List.getElem?_eq_getElem (in_run h)
  have hv := valid_of_ev h (by simp) hr
  obtain ⟨_, n, _, e1, h2, h3⟩ := own_pos h
  cases e1
  rw [hr] at h2; cases h2
  obtain ⟨told, pick, hv⟩ := (W.nx hr).step_of hl hv
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
  obtain ⟨v, -, ls, -, ys, -, h4, -⟩ := hv
  rw [← h4] at h3
  obtain ⟨st, h4, h5⟩ := Option.bind_eq_some_iff.1 h3
  have h4 := List.mem_of_getElem? h4
  have h5 := List.mem_of_getElem? h5
  simp only [List.mem_singleton] at h4; subst h4
  obtain ⟨⟨l, n⟩, -, h6⟩ := List.mem_map.1 h5
  injection h6 with h6; subst h6
  exact ⟨_, rfl⟩
end World

theorem posts_strong : ∀ p ∈ [355, 392, 429, 480], ∃ w x xs, line p = (none, .st (.strong .relaxed .sys) (.sp .global) w x xs) := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨_, _, _, rfl⟩
theorem posts_lines : (siteL.all fun x => (Nat.ble x.2.2.2 17152 || Nat.ble 20224 x.2.2.1 || [355, 392, 429, 1041].contains x.1) && (Nat.ble x.2.2.2 21140224 || Nat.ble 47682304 x.2.2.1 || (480 :: rowLs.map (·.1)).contains x.1)) = true := by decide +kernel

namespace World
/-- **Which lines clear** a count, or a slot. -/
theorem zero_line {z : W.E} {o n : Nat} (hz : W.X.Act k.j W.me z) (hn : 0 < n) (hc : W.H.Clears (wordAt W.me o n) 0 z) (ho : 17152 ≤ o ∧ o < 20224 ∨ 21140224 ≤ o ∧ o < 47682304) :
    ∃ (t : Thread k) (i j : Nat) (b : Access Loc Empty .thread), W.H.ev z = .own t (t, i) j (.acc b) ∧ W.H.tcgen05 z = false ∧ W.H.fp z = wordAt k.r o n ∧ (o < 20224 ∧ W.pc t i = 1041 ∨ 21140224 ≤ o ∧ W.pc t i ∈ rowLs.map (·.1)) := by
  obtain ⟨t, i, j, b, h4, h5⟩ := of_act hz
  obtain ⟨t', r, j', fp, h6, h7⟩ := hc
  rw [show W.X.H.ev z = _ from h4] at h6
  obtain ⟨-, -, -, h9⟩ := Event.own.inj h6
  cases h9
  have hl : W.H.In z (bufOf k.r o) := by unfold Exec.In; rw [h7]; exact mem_word.2 ⟨0, hn, rfl⟩
  refine ⟨t, i, j, _, h4, h5, h7, ?_⟩
  rcases put_site (W := W) ⟨t, by simp [Exec.thOf, h4]⟩ (by simp [Exec.Writes, Exec.acc?, h4, Op.writes]) W.set.gpu hl with ⟨u, iu, ju, a, L, x, hx, h1, -, h2, h3⟩ | ⟨-, -, h⟩
  · have ev := L.ev
    rw [h4] at ev
    obtain ⟨e1, e2, -, -⟩ := Event.own.inj ev
    obtain rfl : t = u := eq_of_heq (Sigma.mk.inj e1).2
    obtain rfl : i = iu := congrArg Prod.snd e2
    have key := List.all_eq_true.1 posts_lines x hx
    simp only [Bool.and_eq_true, Bool.or_eq_true, ble_dec, decide_eq_true_eq, List.contains_iff_mem, h1] at key
    have no : W.pc t i ∉ [355, 392, 429, 480] := fun h => by
      obtain ⟨w, x, xs, hl⟩ := posts_strong _ h
      obtain ⟨n, h⟩ := st_op h4 hl
      cases h
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at no key
    rcases ho with ho | ho
    · left; refine ⟨ho.2, ?_⟩; omega
    · right; refine ⟨ho.1, ?_⟩
      exact (key.2.resolve_left (by omega)).resolve_left no.2.2.2
  · omega

/-- **Who clears a count**: the four lanes' warp whose number it is, each lane. -/
theorem count_clear_is {e : Fin 48} {q : Fin 8} {z : W.E} (hz : (W.X.letters (Run.counts C)).clear (W.me, e, q) k.j z) :
    ∃ (t : Thread k) (i j : Nat) (b : Access Loc Empty .thread), W.H.ev z = .own t (t, i) j (.acc b) ∧ W.pc t i = 1041 ∧ listOf t = 8 * e + q ∧ W.H.tcgen05 z = false := by
  have ho : At.count e q = 17152 + 64 * e + 8 * q := rfl
  have he := e.isLt; have hq := q.isLt
  obtain ⟨t, i, j, b, h1, h0, h2, ⟨-, h3⟩ | ⟨h3, -⟩⟩ := zero_line hz.1 (n := 8) (by decide) hz.2 (.inl (by change 17152 ≤ At.count e q ∧ At.count e q < 20224; omega))
  · refine ⟨t, i, j, b, h1, h3, ?_, h0⟩
    have h4 := sole_rec h1 (at1041 (in_run h1) (past_of h1) h3)
    have h5 : _ = At.count e q := (word_inj ((fp_word W.set.gpu h4).symm.trans h2) (by decide) (by decide)).2
    omega
  · have h3 : 21140224 ≤ At.count e q := h3
    omega

/-- **Who reads a count**: a lane that searches (588), or one of the warp that clears it (981). -/
theorem count_look_is (Kn : Experts W) {e : Fin 48} {q : Fin 8} {r : W.E} (hr : (W.X.letters (Run.counts C)).read (W.me, e, q) k.j r) :
    ∃ (t : Thread k) (i j : Nat) (b : Access Loc Empty .thread), W.H.ev r = .own t (t, i) j (.acc b) ∧ (W.pc t i = 588 ∨ W.pc t i = 981 ∧ listOf t = 8 * e + q) ∧ W.H.tcgen05 r = false := by
  have ho : At.count e q = 17152 + 64 * e + 8 * q := rfl
  have he := e.isLt; have hq := q.isLt
  obtain ⟨h1, _, _, _, fp, d, u, v, h2, h3⟩ := hr
  have h3 : W.H.fp r = wordAt k.r (At.count e q) 8 := h3
  obtain ⟨t, i, j, b, h4, h5⟩ := of_act h1
  rw [show W.X.H.ev r = _ from h4] at h2
  obtain ⟨-, -, -, h9⟩ := Event.own.inj h2
  cases h9
  have hl : W.H.In r (none, .heap k.r (At.count e q)) := by unfold Exec.In; rw [h3]; exact mem_word.2 ⟨0, by decide, by rw [Nat.add_zero]⟩
  have hlen : fp.length = 8 := by
    have := congrArg List.length ((fp_acc h4).symm.trans h3)
    rwa [List.length_map, word_length] at this
  have hi := in_run h4
  have hp := past_of h4
  have fin : ∀ P ∈ pollsT, W.pc t i ≠ P.p := fun P hP hpc => by
    obtain ⟨h48, c, u0, u1, pk, hr, -⟩ := at_poll hP hi hp hpc
    have hf : W.H.fp r = wordAt k.r (At.sum (P.off + ln t)) 8 := by
      rcases duo_ev h4 hi hr with ⟨-, h6⟩ | ⟨-, h6⟩ <;> rw [h6] at h4 <;> exact fp_word W.set.gpu h4
    have := (word_inj (hf.symm.trans h3) (by decide) (by decide)).2
    rw [ho] at this; unfold At.sum at this; omega
  refine ⟨t, i, j, _, h4, ?_, h5⟩
  rcases sys_line h4 (.inl (by simp [Exec.Reads, Exec.acc?, h4, Op.reads])) hl rfl with ⟨-, h6⟩ | ⟨h6, -⟩
  swap
  · rw [show fp.length = 4 from h6] at hlen; cases hlen
  simp only [reads8, List.mem_cons, List.not_mem_nil, or_false] at h6
  rcases h6 with h6 | h6 | h6 | h6 | h6 | h6 | h6
  · exact absurd h6 (fin _ (.head _))
  · exact absurd h6 (fin _ (.tail _ (.head _)))
  · exact .inl h6
  · refine .inr ⟨h6, ?_⟩
    obtain ⟨c, u0, u1, pk, hr, -⟩ := at981 hi hp h6
    have hf : W.H.fp r = wordAt k.r (17152 + 8 * listOf t) 8 := by
      rcases duo_ev h4 hi hr with ⟨-, h6⟩ | ⟨-, h6⟩ <;> rw [h6] at h4 <;> exact fp_word W.set.gpu h4
    have := (word_inj (hf.symm.trans h3) (by decide) (by decide)).2
    omega
  · exact absurd h6 (fin _ (.tail _ (.tail _ (.head _))))
  · exact absurd h6 (fin _ (.tail _ (.tail _ (.tail _ (.head _)))))
  · obtain ⟨-, -, ⟨x, y, z, l⟩, -⟩ := spin_lines
    obtain ⟨r', hr, ha⟩ := fetch_at Kn hi hp h6
    have := spin_fp h4 ((congrArg line h6).trans l) (o := 128 + 8 * r') (by rw [ha, Nat.add_assoc]) W.set.gpu (by unfold At.size; omega) (by decide) (by decide) (by omega)
    dsimp only at this
    subst this
    have := (word_inj ((fp_word W.set.gpu h4).symm.trans h3) (by decide) (by decide)).2
    omega

/-- **A count is cleared after somebody has read it, and after all who read it.** -/
theorem count_seen (Kn : Experts W) (S : Sums W) (O : Opened W) {e : Fin 48} {q : Fin 8} {z : W.E} (hz : (W.X.letters (Run.counts C)).clear (W.me, e, q) k.j z) :
    (∃ r, (W.X.letters (Run.counts C)).read (W.me, e, q) k.j r ∧ W.H.rv r ≠ .num 0) ∧ ∀ r, (W.X.letters (Run.counts C)).read (W.me, e, q) k.j r → W.H.ComesTo r z := by
  have ho : At.count e q = 17152 + 64 * e + 8 * q := rfl
  obtain ⟨t, i, j, b, h1, h2, h3, h4⟩ := count_clear_is hz
  have hi := in_run h1
  have hp := past_of h1
  obtain ⟨m, m1, m2, -⟩ := (W.way t).since_dom clear_ways.2.1 hi.le (by rw [show (W.st t i).pc = _ from h2]; decide) (by rw [show (W.st t i).pc = _ from h2]; decide)
  have m2 : W.pc t m = 981 := m2
  constructor
  · obtain ⟨c, u0, u1, pk, hr, ⟨b, q', rfl⟩, h0, -⟩ := at981 (by omega) (hp.mono m1.le) m2
    obtain ⟨r, g1⟩ := hp m m1 ((own_of (runs := W.X.all) (List.getElem?_eq_getElem (show m < (W.runs t).length by omega))).2 (by rw [hr]; rfl) : ownAt W.X.all t m 1 0 = some (.acc ⟨MegaMoeEightGpus.bytesOf k k.r (17152 + 8 * listOf t) 8, .read (.strong .relaxed .sys) (.wait (.exits b q' true)) u1⟩))
    have ans : (Cond.exits b q' true).eval u1 = some true := by simpa [Op.answers] using W.ha.blocks_answers g1 rfl
    refine ⟨r, ⟨act_of g1 (by simp [Exec.tcgen05, g1]), _, _, _, _, _, _, _, g1, ?_⟩, fun h => ?_⟩
    · refine (fp_word W.set.gpu g1).trans ?_
      rw [show 17152 + 8 * listOf t = At.count e q by omega]; rfl
    · have : W.H.rv r = u1 := by simp [Exec.rv, Exec.acc?, g1, Op.rv?, Option.bind]
      rw [this] at h; subst h; rw [h0] at ans; cases ans
  · intro r hr
    obtain ⟨u, n, j', b', g1, g2, g3⟩ := count_look_is Kn hr
    refine Exec.Ahead.comes ?_ (Run.same_address (X := W.X) W.set.gpu (n := 8) (by decide) hr.1 hz.1 hr.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2 hz.2.choose_spec.choose_spec.choose_spec.choose_spec.2)
    rcases g2 with g2 | ⟨g2, g4⟩
    · exact polls_over S O g1 h1 (by omega) (aft_clear hi hp (by omega)) g3 h4
    · have hm := list_mate ⟨(list_here (in_run g1) (past_of g1) (by omega)).1, (list_here (in_run g1) (past_of g1) (by omega)).2.1⟩ ⟨(list_here hi hp (by omega)).1, (list_here hi hp (by omega)).2.1⟩ (g4.trans h3.symm)
      have t1 := (W.way u).pot count1038 (in_run g1).le (a := 0) (by rw [show (W.st u n).pc = _ from g2]; decide) (by rw [show (W.st u n).pc = _ from g2]; decide)
      have t2 := (W.way t).pot count1038 hi.le (a := 1) (by rw [show (W.st t i).pc = _ from h2]; decide) (by rw [show (W.st t i).pc = _ from h2]; decide)
      simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at t1 t2
      exact warp_ahead hm (L := [1038]) (by decide +kernel) g1 h1 g3 h4 (by rw [g2]; decide) (by rw [cntL_sole, cntL_sole]; omega)
end World
end Lachesis.MegaMoeEightGpus
