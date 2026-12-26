import Kernels.MegaMoeEightGpus.Jobs13

/-!
# Behind the farewell all lanes have left their loops

Whoever is behind the farewell knows that every thread of warps 4 to 15 has come to its barrier; a consumer comes there from the end's letter. And before a second product both first counters are past its tile. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Arith Look Finset

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- Each consumer's load of the kind, its branch at the loop's end, and the lines from there on. -/
def byes : List (Nat × Nat × List (Nat × Nat)) := [(1223, 1226, [(1227, 1288)]), (1638, 1641, [(6483, 6486)]), (2101, 2103, [(2377, 2390)]), (2492, 2494, []), (3438, 3441, [(5767, 5777)])]
/-- That the kind is 0, as a branch tells it. -/
def isEnd (L : Nat) : Term := .binary (.setp .eq 32 false) (.var (ans L 0)) (.lit 0)
theorem bye_text : ∀ x ∈ byes, (headOf x.2.1 ≤ x.1 ∧ x.1 < x.2.1 ∧ x.2.1 < tlen ∧ 24 ≤ x.1) ∧ domOk x.2.1 x.2.2 = true ∧ infos.any (fun y => Nat.beq y.1 x.1 && Nat.beq y.2.1 0 && Nat.blt 0 y.2.2.1) = true := by decide +kernel
theorem bye_brs : brOk 1226 1288 (.binary (.setp .ne 32 false) (.var (ans 1223 0)) (.lit 0)) = true ∧ brOk 1641 6483 (isEnd 1638) = true ∧ brOk 2103 2377 (isEnd 2101) = true ∧ brOk 2494 2390 (isEnd 2492) = true ∧ brOk 3441 5767 (isEnd 3438) = true := by decide +kernel
theorem bye_lines : [1223, 1638, 2101, 2492, 3438].all (fun L => match line L with | (none, .ld .weak (.sp .shared) 4 ds _) => Nat.blt 0 ds.length | _ => false) = true := by decide +kernel
/-- Whose barrier line is which. -/
theorem con_bars : ((barLs 9).all fun p => Nat.ble 24 p && Nat.blt p tlen && (List.range 32).all fun j => !(roleAt p).testBit j || (Nat.beq p 1286 && Nat.beq (j / 2) 4) || (Nat.beq p 6485 && Nat.beq (j / 2) 5) || (Nat.beq p 2392 && Nat.beq (j / 2) 6) || (Nat.beq p 3247 && Nat.beq (j / 2) 7) || (Nat.beq p 5774 && Nat.ble 8 (j / 2))) = true := by decide +kernel
theorem in2392 : headOf 2392 = 2390 ∧ predT 2390 = [2378, 2389, 2494] ∧ (cutOf 2390).isSome := by decide +kernel
theorem in3247 : headOf 3247 = 3245 ∧ predT 3245 = [1108, 3244] ∧ (cutOf 3245).isSome ∧ brOk 1108 3245 (.binary (.setp .ne 32 false) (.unary .mov (.var 0)) (.lit 0)) = true := by decide +kernel
/-- No bar of a consumer's lies before its load. -/
theorem fore_loads : (∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1092, 0), (1211, 1227, 0), (1288, 1450, 0)]) [(1286, 1), (2392, 1), (3247, 1), (5774, 1), (6485, 1)] q = true) ∧
    (∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1094, 0), (1095, 1102, 0), (1450, 1952, 0)]) [(1286, 1), (2392, 1), (3247, 1), (5774, 1), (6485, 1)] q = true) ∧
    (∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1090, 0), (1102, 1104, 0), (1952, 1954, 0), (1959, 2377, 0)]) [(1286, 1), (2392, 1), (3247, 1), (5774, 1), (6485, 1)] q = true) ∧
    (∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1090, 0), (1102, 1104, 0), (1952, 1959, 0), (2394, 2626, 0)]) [(1286, 1), (2392, 1), (3247, 1), (5774, 1), (6485, 1)] q = true) ∧
    ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 5767, 0), (6492, 6502, 0)]) [(5777, 1)] q = true :=
  ⟨tab_ok (by decide +kernel), tab_ok (by decide +kernel), tab_ok (by decide +kernel), tab_ok (by decide +kernel), tab_ok (by decide +kernel)⟩

namespace World
/-! ## Before a second product -/

/-- **Behind a poll of a first counter** so many of its tickets are drawn. -/
theorem one_poll (U : W.X.Each Uses) (S : Sums W) (O : Opened W) {t : Thread k} {i q : Nat} (h : AskAt (W.pc t i) q) (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hb : W.ρ t i 139938 < 559) :
    12 * W.ρ t i 139938 + 12 ≤ (W.drawsOf 1 false q).card := by
  obtain ⟨c, u0, u1, h1, ⟨cb, cq, rfl⟩, h2⟩ := ask_rec hi (hp.mono (Nat.le_succ i)) h
  obtain ⟨r, hr⟩ := hp i (Nat.lt_succ_self i) ((own_of (runs := W.X.all) (List.getElem?_eq_getElem hi)).2 (by rw [h1]; rfl) : ownAt W.X.all t i 1 0 = some (askE k q (.wait (.exits cb cq true)) u1))
  have ans : (Cond.exits cb cq true).eval u1 = some true := by simpa [Op.answers] using W.ha.blocks_answers hr rfl
  obtain ⟨m, rfl⟩ : ∃ m, u1 = .num m := by cases u1 <;> first | exact ⟨_, rfl⟩ | cases ans
  rw [h2] at ans
  have h3 := of_decide_eq_true (Option.some.inj ans)
  generalize W.ρ t i 139938 = b at h3 hb
  have h4 : 12 * b + 12 ≤ m := by have := Nat.mod_le m (2 ^ 32); omega
  obtain ⟨a, ha, -, -, h5⟩ := poll_from U S O h hr (by omega)
  have := rank_lt ha
  omega
/-- **Whoever goes on to a second product of a tile** has seen both first counters past the tile. -/
theorem two_polls (U : W.X.Each Uses) (S : Sums W) (O : Opened W) {t : Thread k} {i : Nat} (hpc : W.pc t i = 3092) (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hb : W.ρ t i 139938 < 559) :
    ∀ q < 2, 12 * W.ρ t i 139938 + 12 ≤ (W.drawsOf 1 false q).card := fun q hq => by
  obtain ⟨g1, -, g3, g4⟩ := to_head W hi.le hpc (by decide)
  rw [show headOf 3092 = 3088 by decide +kernel] at g1 g3 g4
  have g5 := g3 (i - 3) (by omega) (by omega)
  rw [show 3088 + (i - 3 - (i - (3092 - 3088))) = 3089 by omega] at g5
  obtain ⟨-, -, -, g6⟩ := to_head W (show i - 3 ≤ _ by omega) g5 (by decide)
  rw [show headOf 3089 = 3088 by decide +kernel] at g6
  have e : W.ρ t (i - 3) 139938 = W.ρ t i 139938 := by
    rw [g4 139938 (.inl (by decide)), g6 139938 (.inl (by decide))]; congr 1
  interval_cases q
  · have := one_poll U S O (t := t) (i := i - 3) (q := 0) (.inl ⟨g5, rfl⟩) (by omega) (hp.mono (by omega)) (by omega)
    rw [e] at this; exact this
  · exact one_poll U S O (.inr ⟨hpc, rfl⟩) hi hp hb

/-! ## Every thread has come to its barrier -/
theorem aft_polled {e2 : W.E} {t : Thread k} {i2 j2 : Nat} {y2 : Ev Loc} (h2 : W.H.ev e2 = .own t (t, i2) j2 y2) (ht : Aft W t i2) :
    ∃ (z : Thread k) (j : Nat), j < (W.runs z).length ∧ W.Past z (j + 1) ∧ W.pc z j = 5784 := by
  obtain ⟨z, hc, hz, hl⟩ := W.thread t.1.val 8 0 (W.set.cta t) (by decide) (by decide)
  have w16 := W.wp_lt t
  rcases ht with ⟨h4, hn⟩ | ⟨h8, hn⟩
  · have t1 : wp t ∈ barW 1 := (in_bar _ w16).1 h4
    have z1 : wp z ∈ barW 1 := by rw [hz]; decide
    obtain ⟨_, _, _, _, _, q, _, _, hq⟩ := bar_back (b := 1) h2 t1 hn
    obtain ⟨iz, _, _, g1, g2, g3, g4, -⟩ := bar_heard hq (j := 1) (by decide) hc z1
    have h5 : W.pc z iz = 5803 := by
      have g3 : W.pc z iz = 530 ∨ W.pc z iz = 784 ∨ W.pc z iz = 3278 ∨ W.pc z iz = 5803 := by simpa [barLs] using g3
      have no : ∀ p ∈ [530, 784], W.pc z iz ≠ p := fun p hp h => by
        have := role g1 g2 (by rw [h]; exact (by decide : ∀ p ∈ [530, 784], 24 ≤ p ∧ p < 6503) p hp)
        rw [h, hz, not_ep p hp _ (rk_lt z)] at this; cases this
      rcases g3 with h | h | h | h
      · exact absurd h (no _ (by decide))
      · exact absurd h (no _ (by decide))
      · have := (ep_bars g1 (by rw [h]; decide)).1
        rw [h] at this
        have g4 : cntL (barLs 1) (W.st z) iz = 1 := g4
        rw [g4] at this; cases this
      · exact h
    obtain ⟨m, a1, a2, -⟩ := (W.way z).since_dom ep_last g1.le (by rw [show (W.st z iz).pc = _ from h5]; rfl) (by rw [show (W.st z iz).pc = _ from h5]; decide)
    obtain ⟨j, a3, a4⟩ := poll_there hz hl (by omega) (g2.mono a1.le) a2
    exact ⟨z, j, by omega, g2.mono (by omega), a4⟩
  · obtain ⟨m, a1, a2, -⟩ := (W.way t).last_visit (K := 5787) (i := i2) (n := 0) hn
    have a2 : W.pc t m = 5787 := a2
    have hi2 := in_run h2
    have hp2 := past_of h2
    have a3 : cntL (barLs 2) (W.st t) m < cntL (barLs 2) (W.st t) i2 := by
      have := cntL_mono (L := barLs 2) (st := W.st t) (show m + 1 ≤ i2 from a1)
      simp only [cntL] at this; rw [ite_eq_left (show (W.st t m).pc ∈ barLs 2 by rw [show (W.st t m).pc = _ from a2]; decide)] at this; omega
    obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero (show cntL (barLs 2) (W.st t) i2 ≠ 0 by omega)
    have z2 : wp z ∈ barW 2 := by rw [hz]; decide
    have t2 : wp t ∈ barW 2 := (in_bar _ w16).2.2 h8
    obtain ⟨_, _, _, _, _, q, _, _, hq⟩ := bar_back (b := 2) h2 t2 hn'
    obtain ⟨iz, _, _, g1, g2, g3, g4, -⟩ := bar_heard hq (j := cntL (barLs 2) (W.st t) m) (by omega) hc z2
    have g5 := last_same hc.symm h8 (by omega) (by omega) g1 (hp2.mono a1.le) g2 (.inr a2) g3 g4
    rw [a2] at g5
    obtain ⟨j, b3, b4⟩ := poll_there hz hl g1 g2 g5
    exact ⟨z, j, by omega, g2.mono (by omega), b4⟩
/-- **Whoever is past the farewell knows that every thread of warps 4 to 15 of every block has come to its barrier.** -/
theorem all_gone (U : W.X.Each Uses) (B : Begins W) {e2 : W.E} {t : Thread k} {i2 j2 : Nat} {y2 : Ev Loc} (h2 : W.H.ev e2 = .own t (t, i2) j2 y2) (ht : Aft W t i2) (v : Thread k) (hv : 4 ≤ wp v) :
    ∃ I, I < (W.runs v).length ∧ W.Past v I ∧ W.pc v I ∈ barLs 9 := by
  obtain ⟨z', j, hj, hp, hpc⟩ := aft_polled h2 ht
  have hg : (4, 5783) ∈ gates := by decide
  obtain ⟨r, c, m, hr, h5⟩ := gate_heard U hg B hj hp hpc
  obtain ⟨z, iz, n, a, g1, g2, g3, g4, g5, -⟩ := h5 _ (W.set.cta v)
  have hz := (gate_who hg g2 g3 g4).1
  have h1 := (ep_bars g2 (by rw [g4]; decide)).2
  rw [g4] at h1
  obtain ⟨_, _, _, _, _, q, _, _, hq⟩ := bar_back (b := 9) g5 (by rw [hz]; decide) h1
  obtain ⟨I, _, _, b1, b2, b3, -⟩ := bar_heard hq (j := 0) (by decide) (u := v) g1.symm ((in_bar _ (W.wp_lt v)).2.1 hv)
  exact ⟨I, b1, b2, b3⟩
/-- Whose line a barrier's is. -/
theorem bar_ends {v : Thread k} {I : Nat} (hI : I < (W.runs v).length) (hp : W.Past v I) (hpc : W.pc v I ∈ barLs 9) :
    W.pc v I = 1286 ∧ wp v = 4 ∨ W.pc v I = 6485 ∧ wp v = 5 ∨ W.pc v I = 2392 ∧ wp v = 6 ∨ W.pc v I = 3247 ∧ wp v = 7 ∨ W.pc v I = 5774 ∧ 8 ≤ wp v := by
  have h1 := List.all_eq_true.1 con_bars _ hpc
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h1
  have h2 := List.all_eq_true.1 h1.2 (2 * wp v + rk v) (List.mem_range.2 (by have := W.wp_lt v; have := rk_lt v; omega))
  rw [W.role hI hp h1.1, show (2 * wp v + rk v) / 2 = wp v by have := rk_lt v; omega] at h2
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, ble_dec, decide_eq_true_eq] at h2
  tauto

theorem side_num {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) : W.ρ t i 0 = rk t := by
  obtain ⟨-, h1, h2⟩ := (W.way t).inv hi
  rw [h2 _ (by decide)]
  change ((env k t).start.regs _).getD 0 = _; rw [W.set.initial t]; rfl
/-- **A scheduler comes to its barrier from behind its loops.** -/
theorem sched_end {t : Thread k} (h7 : wp t = 7) (h0 : rk t = 0) {I : Nat} (hI : I < (W.runs t).length) (hp : W.Past t I) (hpc : W.pc t I ∈ barLs 9) : ∃ J < I, W.pc t J = 3244 ∧ ∀ x, J ≤ x → x ≤ I → 3244 ≤ W.pc t x := by
  have h1 : W.pc t I = 3247 := by have := bar_ends hI hp hpc; omega
  obtain ⟨g1, g2, g3, -⟩ := to_head W hI.le h1 (by decide)
  rw [in3247.1] at g1 g2 g3
  obtain ⟨J, hJ⟩ := Nat.exists_eq_succ_of_ne_zero (not_first W (t := t) (i := I - (3247 - 3245)) (by rw [g2]; decide))
  rw [hJ] at g2 g3
  have hpr := came_from W (show J < _ by omega) g2 (by decide) (by decide) in3247.2.2.1
  rw [in3247.2.1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have h4 : W.pc t J = 3244 := hpr.resolve_left fun h => by
    obtain ⟨r, l1, l2⟩ := brOk_is in3247.2.2.2
    have h2 := (took_br (show J < (W.runs t).length by omega) h l1 l2).1 (by rw [g2]; decide)
    simp only [Term.eval, op_mov, op_ne, side_num (show J ≤ (W.runs t).length by omega), h0] at h2
    exact h2 (by decide)
  exact ⟨J, by omega, h4, fun x a b => by rcases Nat.eq_or_lt_of_le a with rfl | h; exacts [h4.ge, by have := g3 x h b; omega]⟩
end World
end Lachesis.MegaMoeEightGpus
