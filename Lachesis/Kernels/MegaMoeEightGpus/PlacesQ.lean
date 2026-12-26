import Kernels.MegaMoeEightGpus.PlacesP
import Kernels.MegaMoeEightGpus.Pull3
import Kernels.MegaMoeEightGpus.SumsT

/-!
# The clears of the slots

Lane `l` of the warp that has list `8 e + q` clears its slots `l, 32 + l, ...` below the count that it has read at 981. Each slot has been read by a lane that searched for the row (623), and all who read are through with their turn when their tile is multiplied. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}
local notation "Nr" => rowsFor k C

theorem wait_way : domOk 623 [(624, 778)] = true := by decide +kernel
theorem rows_line : ∀ p ∈ rowLs.map (·.1), ∃ r, line p = (none, .st .weak (.sp .global) 4 (.disp r 64 21140224) [.imm 0]) := by
  intro p hp
  simp only [rowLs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
theorem list_adr {B N : Nat} (hN : N < 6635520) (hB : B + At.size ≤ 2 ^ 64) : ((B + N * (4 % 2 ^ 32)) % 2 ^ 64 + 21140224) % 2 ^ 64 = B + (21140224 + 4 * N) := by unfold At.size at hB; omega

namespace World
/-- The count that a lane which clears has read. -/
theorem count_got {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (h : 982 ≤ W.pc t i ∧ W.pc t i < 1042) : ∃ j < i, W.pc t j = 981 ∧ W.ρ t i 7948 = W.ρ t (j + 1) 7948 := by
  have T := W.way t
  obtain ⟨j, j1, j2, j3⟩ := T.since_dom clear_ways.2.1 hi.le (show within _ (W.pc t i) = true by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact h) (show W.pc t i < tlen by unfold tlen; omega)
  exact ⟨j, j1, j2, T.hold_ans (K := 981) (k := 0) (i := j + 1) (by decide) (by decide) j1 hi.le fun q h3 h4 h5 => by
    have := j3 q (by omega) h4.le; rw [h5] at this; exact absurd this (by decide)⟩

/-- **The clear of a slot**: the lane's, below the count that its warp has read. -/
theorem at_row {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) {v o : Nat} (hc : (W.pc t i, v, o) ∈ rowLs) :
    ∃ s, W.ρ t i v + o = 17280 * listOf t + s ∧ s < cntN (W.ρ t i) ∧ s < 17280 ∧ s % 32 = ln t ∧ (W.runs t)[i] = ⟨[[.acc ⟨MegaMoeEightGpus.bytesOf k k.r (21140224 + 4 * (17280 * listOf t + s)) 4, .write .weak 0⟩]], []⟩ := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hm : W.pc t i ∈ rowLs.map (·.1) := List.mem_map.2 ⟨_, hc, rfl⟩
  have key : ∀ q ∈ rowLs, 1003 < q.1 ∧ q.1 < 1038 ∧ (q.2.1 = 112288 ∧ q.2.2 = 0 ∧ headOf q.1 = 1003 ∨ q.2.1 = 112801 ∧ 1017 < q.1 ∧ q.2.2 ≤ 96 ∧ q.2.2 % 32 = 0 ∧ headOf q.1 = 1017) := by decide +kernel
  obtain ⟨p1, p2, hv⟩ := key _ hc
  simp only at p1 p2 hv
  obtain ⟨hC, s, hs, h32, e⟩ : HasWord (W.ρ t i) ∧ ∃ s < cntN (W.ρ t i), s % 32 = W.ρ t i 2 ∧ W.ρ t i v + o = fromN (W.ρ t i) + s := by
    rcases hv with ⟨rfl, rfl, hh⟩ | ⟨rfl, p3, h3, h4, hh⟩
    · obtain ⟨m, st⟩ := head_same W (q := 1003) hi.le N.lt hh p1 le_rfl
      obtain ⟨hC, j, a1, a2, -⟩ := (head1003 (i := i - (W.pc t i - 1003)) (by omega) (hp.mono (Nat.sub_le ..)) m).same st
      have hF := hC.left; have hl := hC.l
      exact ⟨hC, W.ρ t i 2 + 32 * j, by omega, by omega, by omega⟩
    · obtain ⟨m, st⟩ := head_same W (q := 1017) hi.le N.lt hh p3 (by decide)
      obtain ⟨hC, j, a1, -, a3⟩ := (head1017 (i := i - (W.pc t i - 1017)) (by omega) (hp.mono (Nat.sub_le ..)) m).same st
      have hF := hC.left; have hl := hC.l
      exact ⟨hC, W.ρ t i 2 + 32 * (leftN (W.ρ t i) % 4) + 128 * j + o, by omega, by omega, by omega⟩
  have hF := hC.left
  obtain ⟨-, w4, w5, w6⟩ := list_here hi hp (by omega)
  have hL : listN (W.ρ t i) = listOf t := (list_eval hC).1.symm.trans w6
  have hfr : fromN (W.ρ t i) = 17280 * listOf t := by unfold fromN; rw [hL]; omega
  rw [hfr] at e
  refine ⟨s, e, hs, by omega, by rw [h32]; exact ln_num hi.le, ?_⟩
  obtain ⟨r, hl⟩ := rows_line _ hm
  have h := List.all_eq_true.1 rows_ok _ hc
  rw [Bool.and_eq_true] at h
  have h := List.all_eq_true.1 h.2 (.disp r 64 21140224, 4) (by rw [hl]; exact .head _)
  rw [Bool.and_eq_true] at h
  obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 h.2
  have hB := W.set.buf_low W.set.gpu
  have ha : (W.st t i).val (env k t) (.disp r 64 21140224) = some (C.buffer k.r k.r + (21140224 + 4 * (17280 * listOf t + s))) := by
    rw [rd_ok N.win N.lt32 N.on.2 h1, ← strip_eval, sameT_eq h2, listRowT, show (21140224 : Int) = ((21140224 : Nat) : Int) from rfl, disp_eval]
    have ho : (bif Nat.beq o 0 then Term.var v else .binary (.add 32) (.var v) (.lit o)).eval (W.ρ t i) % 2 ^ 32 = 17280 * listOf t + s := by
      rw [beq_dec, Bool.cond_eq_ite]
      split
      · rename_i h0; simp only [decide_eq_true_eq] at h0; subst h0; simp only [Term.eval]; omega
      · simp only [Term.eval, op_add]; omega
    simp only [Term.eval, op_add, op_wide32, ho, buf_at hi.le hp (by omega) (by unfold tlen; omega)]
    exact congrArg some (list_adr (by omega) hB.1)
  exact N.rec_st1 (y := 0) hl ha (W.set.bytes_buf t W.set.gpu (by unfold At.size; omega) (by decide) (by decide) (by omega)) rfl

/-- What a count at 588 says once the ranks' counts are known to be read as they were written. -/
theorem counts_of (L : W.X.Lone) (V : W.X.Posted (Run.counts C)) : CountsRead W := fun t i hi hp hpc he hln => by
  obtain ⟨-, -, p, n, c, h1, h2, h3⟩ := heard588 hi hp hpc
  rw [Nat.mod_eq_of_lt (show W.ρ t i 106400 < 2 ^ 32 by omega)] at h1
  have rd : (W.X.letters (Run.counts C)).read (W.me, ⟨W.ρ t i 106400, he⟩, ⟨ln t, hln⟩) k.j p := ⟨act_of h1 (by simp [Exec.tcgen05, h1]), _, _, _, _, _, _, _, h1, fp_word W.set.gpu h1⟩
  have hv : W.H.rv p = .num n := by simp [Exec.rv, Exec.acc?, h1, Op.rv?, Op.mapR]
  have h4 := Run.Posted.count L V rd (by rw [show W.X.H.rv p = _ from hv]; exact fun h => high_one h2 (Val.num.inj h))
  obtain rfl := Val.num.inj (hv.symm.trans h4)
  have h5 : C.sent k.j (ln t) k.r (W.ρ t i 106400) ≤ 12288 := W.X.sent_le k.j ⟨ln t, hln⟩ k.r (W.ρ t i 106400)
  rw [h3]
  exact Nat.mod_eq_of_lt (show 2 ^ 32 + C.sent k.j (ln t) k.r (W.ρ t i 106400) < 2 ^ 64 by omega)

/-- **And at 981**: the lanes that clear a list know how long it is. -/
theorem list_known (L : W.X.Lone) (V : W.X.Posted (Run.counts C)) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 982 ≤ W.pc t i ∧ W.pc t i < 1042) {e : Fin 48} {q : Fin 8} (hl : listOf t = 8 * e + q) :
    cntN (W.ρ t i) = C.sent k.j q k.r e := by
  obtain ⟨m, m1, m2, m3⟩ := count_got hi h
  have hm : m < (W.runs t).length := by omega
  obtain ⟨c, u0, u1, pk, hr, ⟨b, q', rfl⟩, h0, h1⟩ := at981 hm (hp.mono m1.le) m2
  obtain ⟨r, g1⟩ := hp m m1 ((own_of (runs := W.X.all) (List.getElem?_eq_getElem hm)).2 (by rw [hr]; rfl) : ownAt W.X.all t m 1 0 = some (.acc ⟨MegaMoeEightGpus.bytesOf k k.r (17152 + 8 * listOf t) 8, .read (.strong .relaxed .sys) (.wait (.exits b q' true)) u1⟩))
  have ans_ : (Cond.exits b q' true).eval u1 = some true := by simpa [Op.answers] using W.ha.blocks_answers g1 rfl
  have hv : W.H.rv r = u1 := by simp [Exec.rv, Exec.acc?, g1, Op.rv?, Option.bind]
  have ho : At.count e q = 17152 + 64 * e + 8 * q := rfl
  have rd : (W.X.letters (Run.counts C)).read (W.me, e, q) k.j r := ⟨act_of g1 (by simp [Exec.tcgen05, g1]), _, _, _, _, _, _, _, g1, by
    refine (fp_word W.set.gpu g1).trans ?_
    rw [show 17152 + 8 * listOf t = At.count e q by omega]; rfl⟩
  have h4 : u1 = .num (2 ^ 32 + C.sent k.j q k.r e) := hv.symm.trans (Run.Posted.count L V rd (by rw [show W.X.H.rv r = _ from hv]; rintro rfl; rw [h0] at ans_; cases ans_))
  subst h4
  have h5 : C.sent k.j q k.r e ≤ 12288 := W.X.sent_le k.j q k.r e
  have h6 : W.ρ t (m + 1) 7948 = (2 ^ 32 + C.sent k.j q k.r e) % 2 ^ (8 * 8) := by
    rw [ans_is W hm (by decide) (by rw [m2]; decide), m2, show (Instr.dsts (line 981).2)[7948 - ans 981 0]? = some 729 from rfl, Option.bind_some, h1]; rfl
  unfold cntN; rw [m3, h6]; omega

/-- **Who clears a slot**: one lane of the warp whose list it is, and only below the count. -/
theorem slot_clear_is (L : W.X.Lone) (V : W.X.Posted (Run.counts C)) {e : Fin 48} {q : Fin 8} {s : Fin 17280} {z : W.E} (hz : (W.X.letters (Run.slots C)).clear (W.me, e, q, s) k.j z) :
    ∃ (t : Thread k) (i j : Nat) (b : Access Loc Empty .thread), W.H.ev z = .own t (t, i) j (.acc b) ∧ W.pc t i ∈ rowLs.map (·.1) ∧ listOf t = 8 * e + q ∧ s.val % 32 = ln t ∧ s.val < C.sent k.j q k.r e ∧ W.H.tcgen05 z = false := by
  have ho : At.slot e q s = 21140224 + 4 * (138240 * e + 17280 * q + s) := rfl
  have he := e.isLt; have hq := q.isLt; have hs := s.isLt
  obtain ⟨t, i, j, b, h1, h0, h2, ⟨h3, -⟩ | ⟨-, h3⟩⟩ := zero_line hz.1 (n := 4) (by decide) hz.2 (.inr (by change 21140224 ≤ At.slot e q s ∧ At.slot e q s < 47682304; omega))
  · have h3 : At.slot e q s < 20224 := h3
    omega
  · obtain ⟨⟨p, v, o⟩, h4, h5⟩ := List.mem_map.1 h3
    obtain rfl : p = W.pc t i := h5
    obtain ⟨s', a1, a2, a3, a4, hr⟩ := at_row (in_run h1) (past_of h1) h4
    have h4 := sole_rec h1 hr
    have h5 : _ = At.slot e q s := (word_inj ((fp_word W.set.gpu h4).symm.trans h2) (by decide) (by decide)).2
    have hp := (by decide : ∀ p ∈ rowLs.map (·.1), 982 ≤ p ∧ p < 1042) _ h3
    have hl : listOf t = 8 * e + q := by omega
    obtain rfl : s' = s := by omega
    exact ⟨t, i, j, b, h1, h3, hl, a4, list_known L V (in_run h1) (past_of h1) hp hl ▸ a2, h0⟩

theorem other4 : ∀ p ∈ [(3089, 2146, 28), (3092, 2147, 32)], rd (bankAt p.1) (.disp p.2.1 64 0) = some (.disp (.binary (.add 64) (.var 1036) (.lit p.2.2)) 64 0) := by decide +kernel
/-- **Who reads a slot**: a lane at 623. -/
theorem slot_look_is (O : Opened W) {o : Nat} (ho : 21140224 ≤ o) {r : W.E} (h1 : W.X.Act k.j W.me r) (h2 : W.H.Looks .sys (wordAt k.r o 4) r) :
    ∃ (t : Thread k) (i j : Nat) (b : Access Loc Empty .thread), W.H.ev r = .own t (t, i) j (.acc b) ∧ W.pc t i = 623 ∧ W.H.tcgen05 r = false := by
  obtain ⟨_, _, _, fp, d, u, v, h2, h3⟩ := h2
  obtain ⟨t, i, j, b, h4, h5⟩ := of_act h1
  rw [show W.X.H.ev r = _ from h4] at h2
  obtain ⟨-, -, -, h9⟩ := Event.own.inj h2
  cases h9
  have hl : W.H.In r (none, .heap k.r o) := by unfold Exec.In; rw [h3]; exact mem_word.2 ⟨0, by decide, by rw [Nat.add_zero]⟩
  have hlen : fp.length = 4 := by
    have := congrArg List.length ((fp_acc h4).symm.trans h3)
    rwa [List.length_map, word_length] at this
  have hi := in_run h4
  have hp := past_of h4
  have hB := W.set.buf_low W.set.gpu
  refine ⟨t, i, j, _, h4, ?_, h5⟩
  rcases sys_line h4 (.inl (by simp [Exec.Reads, Exec.acc?, h4, Op.reads])) hl rfl with ⟨h6, -⟩ | ⟨-, h6⟩
  · rw [show fp.length = 8 from h6] at hlen; cases hlen
  have two : ∀ {p a b : Nat}, W.pc t i = p → (p, a, b) ∈ [(3089, 2146, 28), (3092, 2147, 32)] → (∃ x y z, line p = (none, .spin (.strong .relaxed .sys) (.sp .global) 4 x (.disp a 64 0) y z true)) → False := fun {p a b} hpc hx ⟨x, y, z, l⟩ => by
    have N := W.nx (List.getElem?_eq_getElem hi)
    have hx' := other4 _ hx
    have hsm : b < 64 ∧ b % 4 = 0 ∧ 3089 ≤ p ∧ p < 6502 := by simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx; omega
    have hb := buf_at hi.le hp (show 118 ≤ W.pc t i by omega) (show W.pc t i < tlen by unfold tlen; omega)
    have ha : (W.st t i).val (env k t) (.disp a 64 0) = some (C.buffer k.r k.r + b) := by
      rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = p from hpc]; exact hx'), show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
      simp only [Term.eval, op_add, hb]
      exact congrArg some (by have := hB.1; unfold At.size at this; omega)
    have := spin_fp h4 ((congrArg line hpc).trans l) (o := b) ha W.set.gpu (by unfold At.size; omega) (by decide) (by decide) hsm.2.1
    dsimp only at this
    subst this
    have := (word_inj ((fp_word W.set.gpu h4).symm.trans h3) (by decide) (by decide)).2
    omega
  simp only [reads4, List.mem_cons, List.not_mem_nil, or_false] at h6
  rcases h6 with h6 | h6 | h6 | h6
  · exact h6
  · exfalso
    obtain ⟨-, -, c, u0, u1, hr, -⟩ := at1082 (uses_all W) O.begins hi hp h6
    have hf : W.H.fp r = wordAt k.r (At.signal (C.turn k.j)) 4 := by
      rcases duo_ev h4 hi hr with ⟨-, h6⟩ | ⟨-, h6⟩ <;> rw [h6] at h4 <;> exact fp_word W.set.gpu h4
    have := (word_inj (hf.symm.trans h3) (by decide) (by decide)).2
    have h7 := (C.turn k.j).isLt
    unfold At.signal at this; omega
  · exact (two h6 (.head _) ⟨_, _, _, l3089⟩).elim
  · exact (two h6 (.tail _ (.head _)) ⟨_, _, _, l3092⟩).elim

/-- **A slot is cleared after somebody has read it, and after all who read it**: its row is some turn's, whose lane has waited for it (623) before it counted the row (776), and all rows are counted before the farewell. -/
theorem slot_seen (L : W.X.Lone) (V : W.X.Posted (Run.counts C)) (N : Counted W.X) (S : Sums W) (O : Opened W) {e : Fin 48} {q : Fin 8} {s : Fin 17280} {z : W.E} (hz : (W.X.letters (Run.slots C)).clear (W.me, e, q, s) k.j z) :
    (∃ r, (W.X.letters (Run.slots C)).read (W.me, e, q, s) k.j r ∧ W.H.rv r ≠ .num 0) ∧ ∀ r, (W.X.letters (Run.slots C)).read (W.me, e, q, s) k.j r → W.H.ComesTo r z := by
  obtain ⟨t, i, j, b, h1, h2, -, -, h3, h4⟩ := slot_clear_is L V hz
  have ha := aft_clear (in_run h1) (past_of h1) ((by decide : ∀ p ∈ rowLs.map (·.1), 785 ≤ p ∧ p < 1088) _ h2)
  constructor
  · have T := counts_of L V
    obtain ⟨g1, g2⟩ := Arith.seat_onto (c := fun q : Fin 8 => C.sent k.j q k.r e) (fun q => by have : C.sent k.j q k.r e ≤ 12288 := W.X.sent_le k.j q k.r e; omega) h3
    generalize Arith.turn (fun q : Fin 8 => C.sent k.j q k.r e) q s = x at g1 g2
    have g1 : x < Nr e := g1
    obtain ⟨u, iu, a, y, d1, d2, d3, -, -⟩ := add_over S O h1 ha h4 e.isLt g1
    have hi := in_run d3
    have hp := past_of d3
    obtain ⟨x', b1, b2, b3, -, b5⟩ := turn_place S hi hp (by omega)
    obtain ⟨c1, c2⟩ := Arith.spot_inj b1 g1 (b5.symm.trans d2)
    obtain ⟨m, m1, m2, m3⟩ := (W.way u).since_dom wait_way hi.le (by rw [show (W.st u iu).pc = 776 from d1]; decide) (by rw [show (W.st u iu).pc = 776 from d1]; decide)
    have m2 : W.pc u m = 623 := m2
    have hm : m < (W.runs u).length := by omega
    have kk : ∀ v ∈ [(105889, 544), (106400, 570), (106402, 570)], W.ρ u iu v.1 = W.ρ u m v.1 := fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> exact held_own W _ rfl (by decide) m1.le hi.le m3 (by decide)
    have k1 : W.ρ u iu 105889 = W.ρ u m 105889 := kk (105889, 544) (by simp)
    have k2 : W.ρ u iu 106400 = W.ρ u m 106400 := kk (106400, 570) (by simp)
    have k3 : W.ρ u iu 106402 = W.ρ u m 106402 := kk (106402, 570) (by simp)
    have k4 : W.ρ u iu 106402 = cum Nr (W.ρ u iu 106400) := (seated S hi.le hp (.inl (by omega))).toHere.exp.st
    have hx : Arith.seat (sentTo k C (W.ρ u m)) (W.ρ u m 105889 - W.ρ u m 106402) = (q, s.val) := by
      rw [← k1, ← k3, k4, b3, c2, Nat.add_sub_cancel_left, show sentTo k C (W.ρ u m) = fun q : Fin 8 => C.sent k.j q k.r e from funext fun q => by unfold sentTo; rw [← k2, c1]]
      exact g2
    obtain ⟨-, -, e3⟩ := poll_seat S T hm (hp.mono m1.le) m2 hx
    obtain ⟨o, r, n, c, ho, f1, f2, f3, -⟩ := heard623 N hm (hp.mono m1) m2
    have Nx := W.nx (List.getElem?_eq_getElem hm)
    have f4 := rd_ok Nx.win Nx.lt32 Nx.on.2 (by rw [show (W.st u m).pc = 623 from m2]; exact wait623.2)
    rw [f1, e3, ← k2, c1] at f4
    obtain rfl : o = At.slot e q s := by have : C.buffer k.r k.r + o = C.buffer k.r k.r + At.slot e q s := Option.some.inj f4; omega
    refine ⟨r, ⟨act_of f2 (by simp [Exec.tcgen05, f2]), _, _, _, _, _, _, _, f2, fp_word W.set.gpu f2⟩, fun h => f3 ?_⟩
    have hv : W.H.rv r = .num n := by simp [Exec.rv, Exec.acc?, f2, Op.rv?, Op.mapR]
    rw [Val.num.inj (hv.symm.trans h)]; rfl
  · intro r hr
    obtain ⟨u, n, j', b', g1, g2, g3⟩ := slot_look_is O (Nat.le_add_right _ _) hr.1 hr.2
    exact Exec.Ahead.comes (polls_over S O g1 h1 (by omega) ha g3 h4) (Run.same_address (X := W.X) W.set.gpu (n := 4) (by decide) hr.1 hz.1 hr.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2 hz.2.choose_spec.choose_spec.choose_spec.choose_spec.2)

/-- **Only slots below the count are read.** -/
theorem slot_read_low (L : W.X.Lone) (V : W.X.Posted (Run.counts C)) (S : Sums W) (O : Opened W) {e : Fin 48} {q : Fin 8} {s : Fin 17280} {r : W.E} (hr : (W.X.letters (Run.slots C)).read (W.me, e, q, s) k.j r) : s.val < C.sent k.j q k.r e := by
  obtain ⟨t, i, j, b, h1, h2, -⟩ := slot_look_is O (Nat.le_add_right _ _) hr.1 hr.2
  have hi := in_run h1
  have hp := past_of h1
  obtain ⟨e', he, q', hq, s', hs, ha⟩ := poll623 S (counts_of L V) hi hp h2
  have hc : C.sent k.j q' k.r e' ≤ 12288 := W.sent_few hq e'
  have ho : At.slot e' q' s' = 21140224 + 4 * (138240 * e' + 17280 * q' + s') := rfl
  have N := W.nx (List.getElem?_eq_getElem hi)
  have h3 := rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 623 from h2]; exact wait623.2)
  rw [ha] at h3
  obtain ⟨fp, op⟩ := b
  have h4 := spin_fp h1 ((congrArg line h2).trans l623) h3 W.set.gpu (by unfold At.size; omega) (by decide) (by decide) (by omega)
  dsimp only at h4
  subst h4
  have h5 : _ = At.slot e q s := (word_inj ((fp_word W.set.gpu h1).symm.trans hr.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2) (by decide) (show 0 < 4 by decide)).2
  have h6 : At.slot e q s = 21140224 + 4 * (138240 * e + 17280 * q + s) := rfl
  have := q.isLt; have := s.isLt
  obtain ⟨rfl, rfl, rfl⟩ : e' = e ∧ q' = q ∧ s' = s := by omega
  exact hs
end World
end Lachesis.MegaMoeEightGpus
