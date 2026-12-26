import Kernels.MegaMoeEightGpus.Told9

/-! # The second pass: each row and place at a place of its own

A lane's place in what the rank sends its expert is what its block read of the rank's word before its own add: the rows of the blocks that told theirs earlier; and as many more as lanes of its block came before it. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Finset

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem two_le_cntL {L : List Nat} {K K' : Nat} {st : Nat → State} (hK : K ∈ L) (hK' : K' ∈ L) (hne : K ≠ K') : ∀ i, cnt st K i + cnt st K' i ≤ cntL L st i
  | 0 => Nat.le_refl 0
  | i + 1 => by
    have := two_le_cntL (st := st) hK hK' hne i
    simp only [cnt, cntL]
    by_cases h : (st i).pc = K
    · rw [ite_eq_left h, ite_eq_right (by rw [h]; exact hne), ite_eq_left (by rw [h]; exact hK)]; omega
    · by_cases h' : (st i).pc = K'
      · rw [ite_eq_right h, ite_eq_left h', ite_eq_left (by rw [h']; exact hK')]; omega
      · rw [ite_eq_right h, ite_eq_right h']; omega
/-- The ways past a round: its test, or its last line; and the tests that no lane of the first 128 threads fails. -/
theorem turn_ways : ∀ x ∈ turns3, x.tg < tlen ∧ x.tg ≠ 0 ∧ (cutOf x.tg).isSome = true ∧ ∀ p ∈ predT x.tg, p = x.br ∨ p = x.re ∨ p ∈ [322, 364, 401] := by decide +kernel

namespace World
/-- A lane of the count takes none of the ways round (322, 364, 401). -/
theorem not_wide {u : Thread k} (hu : u.2.val < 128) {i : Nat} (hi : i < (W.runs u).length) (h : W.pc u i ∈ [322, 364, 401]) : W.pc u (i + 1) ≠ 437 := fun h' => by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩ := wide_tests
  have hv := (tid_num (W := W) hi.le (t := u)).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · have hc := (took_br hi h a1 a2).1 (by rw [h']; decide)
    simp only [Term.eval, op_gt, op_mov, hv] at hc
    rw [ite_eq_right (by omega)] at hc; exact hc rfl
  · have hc := (took_br hi h b1 b2).1 (by rw [h']; decide)
    simp only [Term.eval, op_gt, op_mov, hv] at hc
    rw [ite_eq_right (by omega)] at hc; exact hc rfl
  · have hc := (took_br hi h c1 c2).1 (by rw [h']; decide)
    simp only [Term.eval, op_gt, op_mov, hv] at hc
    rw [ite_eq_right (by omega)] at hc; exact hc rfl
/-- Whoever is behind a round has been at its test. -/
theorem teller_back {x : Turn3} (hx : x ∈ turns3) {u : Thread k} (hu : u.2.val < 128) {i : Nat} (hi : i ≤ (W.runs u).length) (h : W.pc u i = x.tg) : ∃ j < i, W.pc u j = x.br := by
  obtain ⟨h1, h2, h3, h4⟩ := turn_ways x hx
  obtain ⟨i, rfl⟩ := has_pred h h2 (by unfold tlen at h1; omega)
  obtain ⟨g1, g2, -, -, -, -, g3, -, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, -⟩ := turn_heads x hx
  rcases h4 _ (came_from W hi h h1 h2 h3) with h5 | h5 | h5
  · exact ⟨i, Nat.lt_succ_self i, h5⟩
  · obtain ⟨m1, m2, m3, -⟩ := (W.way u).at_ (q := x.br) (by omega) h5 (by unfold len; omega) (by omega) (by omega)
    exact ⟨_, by omega, m2⟩
  · exfalso
    by_cases h6 : x.tg = 437
    · exact not_wide hu hi h5 (h.trans h6)
    · have h7 : ∀ x ∈ turns3, x.tg ≠ 437 → ∀ p ∈ predT x.tg, p ∉ [322, 364, 401] := by decide +kernel
      exact h7 x hx h6 _ (came_from W hi h h1 h2 h3) h5
/-- **Whoever is at line 437 has been through all three rounds.** -/
theorem all_turns {u : Thread k} (hu : u.2.val < 128) {i : Nat} (hi : i ≤ (W.runs u).length) (h : W.pc u i = 437) : ∀ x ∈ turns3, ∃ j < i, W.pc u j = x.br := by
  have step : ∀ {x y : Turn3} (n : Nat), x ∈ turns3 → x.tg = y.head → y ∈ turns3 → n ≤ (W.runs u).length → W.pc u n = y.br → ∃ j < n, W.pc u j = x.br := fun {x y} n hx hxy hy hn h => by
    obtain ⟨g1, -, -, -, -, -, g3, -, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, -⟩ := turn_heads y hy
    obtain ⟨m1, m2, m3, -⟩ := (W.way u).at_ (q := y.head) hn h (by unfold len; omega) g1.le (by omega)
    obtain ⟨j, j1, j2⟩ := teller_back hx hu m3.le (m2.trans hxy.symm)
    exact ⟨j, by omega, j2⟩
  obtain ⟨c, c1, c2⟩ := teller_back (.tail _ (.tail _ (.head _))) hu hi h
  obtain ⟨b, b1, b2⟩ := step _ (.tail _ (.head _)) rfl (.tail _ (.tail _ (.head _))) (by omega) c2
  obtain ⟨a, a1, a2⟩ := step _ (.head _) rfl (.tail _ (.head _)) (by omega) b2
  intro x hx
  simp only [turns3, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  exacts [⟨a, by omega, a2⟩, ⟨b, by omega, b2⟩, ⟨c, c1, c2⟩]
/-- A thread's second meeting at barrier 0 is at line 440, if it is of the count's. -/
theorem bar0_second {u : Thread k} {i : Nat} (hi : i < (W.runs u).length) (h : W.pc u i ∈ barLs 0) (h1 : cntL (barLs 0) (W.st u) i = 1) : W.pc u i = 440 := by
  rcases bar0_far _ h with h2 | h2 | h2
  · have := bar0_num hi (by omega)
    rw [h2, h1] at this; exact absurd this (by decide)
  · exact h2
  · exfalso
    have hm : W.pc u i ∈ [319, 440, 851, 1044, 1054, 1076, 1086] := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    have a1 := (W.way u).dom late0 hi.le (i := i) (by
      change within _ (W.pc u i) = true
      rcases hm with h | h | h | h | h | h | h <;> rw [h] <;> first | rfl | omega) (by change W.pc u i < _; unfold tlen; omega)
    have a2 := (W.way u).dom tell_late1 hi.le (i := i) (by
      change within _ (W.pc u i) = true
      rcases hm with h | h | h | h | h | h | h <;> rw [h] <;> first | rfl | omega) (by change W.pc u i < _; unfold tlen; omega)
    have h3 := two_le_cntL (L := barLs 0) (K := 319) (K' := 440) (st := W.st u) (by decide) (by decide) (by decide) i
    omega

section
variable (U : W.X.Each Uses) (B : Begins W) (Kn : Experts W)
include U B Kn

/-- **Before a lane's second pass its block's count holds what the block read of the rank's word.** -/
theorem based {x : W.E} {t : Thread k} {i j e : Nat} {y : Ev Loc} (hx : W.H.ev x = .own t (t, i) j y) (tx : W.H.tcgen05 x = false) (hw : wp t < 4) (hpc : 440 < W.pc t i ∧ W.pc t i < 530) (he : e < 384) :
    ∃ y ∈ turns3, ∃ (w b : W.E) (u : Thread k) (iu n : Nat), W.pc u iu = y.st ∧ u.1.val = t.1.val ∧ wp u < 4 ∧ y.of u = e ∧ W.H.ev w = .own u (u, iu) 0 (.acc ⟨cword k t.1 e, .write .weak (n % 2 ^ 32)⟩) ∧ Tells W e b ∧ (W.H.ctaOf b).2 = t.1 ∧ W.H.rv b = .num n ∧ W.H.BasePath w x := by
  have mem : ∀ {v : Thread k}, wp v < 4 → wp v ∈ barW (0 : Fin 16).val := fun {v} h => by change wp v ∈ [0, 1, 2, 3]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hi := ev_len hx
  have c1 := bar0_num hi (by omega)
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at c1
  obtain ⟨u, u1, u2, u3⟩ := thread W t.1 (e % 128 / 32) (e % 32) (W.set.cta t) (by omega) (by omega)
  have ht : u.2.val = e % 128 := by have := tid_def u; omega
  obtain ⟨iu, f1, f2, f3, f4⟩ := bar_all (b := 0) (n := 1) hx (u := u) u1 (mem (by omega)) (mem hw) (by change 1 < cntL (barLs 0) _ _; omega)
  have h440 : W.pc u iu = 440 := bar0_second f1 f3 f4
  obtain ⟨m1, m2, m3, -⟩ := (W.way u).at_ (q := 437) f1.le h440 (by decide) edges_pass.2.2.2.2.2.2.2.1.le (by decide)
  obtain ⟨y, hy, hK⟩ := turn_for he
  have hof : y.of u = e := by unfold Turn3.of; omega
  obtain ⟨j', j1, j2⟩ := all_turns (by omega) (by omega) m2 y hy
  obtain ⟨g1, -, -, -, g2, -, g3, -, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, -⟩ := turn_heads y hy
  obtain ⟨n1, n2, n3, -⟩ := (W.way u).at_ (q := y.st) (by omega) j2 (by unfold len; omega) (by omega) (by omega)
  obtain ⟨i3, hi3⟩ : ∃ i3, i3 = j' - (y.br - y.st) := ⟨_, rfl⟩
  rw [← hi3] at n2 n3
  have n2 : W.pc u i3 = y.st := n2
  have hp3 := f2.mono (show i3 ≤ iu by omega)
  obtain ⟨w, hwe⟩ := there n3 (f2 i3 (by omega)) (at_st hy n3 hp3 n2)
  obtain ⟨b, n, b1, b2, b3, -, b4, -⟩ := read_held U B Kn hy n3 hp3 n2 g2 (by omega)
  rw [b4, u1, hof] at hwe
  rw [hof] at b1
  have hst : 319 < y.st := (by decide : ∀ x ∈ turns3, 319 < x.st) y hy
  exact ⟨y, hy, w, b, u, i3, n, n2, u1, by omega, hof, hwe, b1, b2.trans u1, b3, bar0_before hwe hx (by simp [Exec.tcgen05, hwe]) tx u1 (by omega) hw (by omega) (.inr (by omega))⟩
omit U B in
/-- The adds of the second pass, in the block's word. -/
theorem pass_tally {c e n : Nat} (he : e < 384) {w : W.E} {y : Turn3} (hy : y ∈ turns3) {u : Thread k} {iu : Nat} (h1 : W.pc u iu = y.st) (h2 : u.1.val = c) (h3 : wp u < 4) (h4 : y.of u = e) (hw : W.H.ev w = .own u (u, iu) 0 (.acc ⟨cword k c e, .write .weak (n % 2 ^ 32)⟩)) :
    W.H.Summed (cword k c e) (fun _ z => z = w) (countAdds W 460 c e) (n % 2 ^ 32) fun _ => 1 := by
  have ww : W.H.Writes w := by simp [Exec.Writes, Exec.acc?, hw, Op.writes, Op.mapR]
  have wf : W.H.fp w = cword k c e := fp_cword hw
  have tw : W.H.tcgen05 w = false := by simp [Exec.tcgen05, hw]
  have pw : W.H.proxy w = .generic := proxy_own hw (by simp)
  have ht : u.2.val < 128 := by unfold wp at h3; omega
  have hst : 319 < y.st ∧ y.st < 440 := (by decide : ∀ x ∈ turns3, 319 < x.st ∧ x.st < 440) y hy
  have lane3 : ∀ {x : W.E} {y' : Turn3} {v : Thread k} {j n' : Nat}, y' ∈ turns3 → W.pc v j = y'.st → v.1.val = c → y'.of v = e → W.H.ev x = .own v (v, j) 0 (.acc ⟨cword k c e, .write .weak n'⟩) → x = w := fun {x y' v j n'} g0 g1 g2 g3 g5 => by
    have hj := ev_len g5
    obtain ⟨-, g6, -⟩ := lane_low hj (past_of g5) g0 (by rw [g1]; simp)
    obtain ⟨rfl, g7⟩ := turn_ext g0 hy g6 ht (g3.trans h4.symm)
    obtain rfl : v = u := Prod.ext (Fin.ext (g2.trans h2.symm)) (Fin.ext g7)
    obtain rfl := only_once (turn_once y' hy).2.2.1 (by omega) hj (ev_len hw) g1 h1
    exact own_one (List.getElem?_eq_getElem hj) (by rw [at_st hy hj (past_of g5) g1]; rfl) g5 hw
  have before : ∀ {a : W.E}, CountAdd W 460 c e a → W.H.Cause w a ∧ w ≠ a := fun {a} ha => by
    have f := ha.facts
    obtain ⟨v, j, z, g1, g2, g3, -, -, -, -, g4⟩ := ha
    refine ⟨W.ha.base_cause (bar0_before hw g4 tw f.2.2.2.2.1 (h2.trans g2.symm) h3 g3 (by omega) (.inr (by omega))) pw f.2.2.2.2.2.1 (same_addr hw g4), fun h => ?_⟩
    rw [h, g4] at hw; cases hw
  exact
    { ne := wd_ne
      bits := wd_bits W
      base := fun _ _ x hx a ha hco => by
        subst hx
        have ha := mem_adds.1 ha
        obtain ⟨b1, b2⟩ := before ha
        obtain ⟨-, -, aw, af, -⟩ := ha.facts
        exact W.ha.co_cycle hco (W.ha.co_of_cause ww aw ⟨sm k c (4 * e), in_wd wf (by omega), in_wd af (by omega)⟩ b2 b1)
      start := fun x hx hf hs => by
        have hz : W.H.wv w = .num (n % 2 ^ 32) := by simp [Exec.wv, hw, Exec.acc?, Op.mapR]
        rw [W.ha.rv_eq hx (w := w) (fun l hl => by obtain ⟨w', hw'⟩ := W.ha.wf.rf_total x l hx hl; rw [← hs w' l hw']; exact hw') (wf.trans hf.symm) (.inr ⟨_, 8, hz, by rw [hf]; exact wd_bits W, by rw [hf, wd_length]; exact Nat.mod_lt _ (by decide)⟩), hz, wd_length]
        exact congrArg _ (Nat.mod_mod _ _).symm
      rmw := fun a ha => ⟨(mem_adds.1 ha).facts.2.1, (mem_adds.1 ha).facts.2.2.1, (mem_adds.1 ha).facts.2.2.2.1⟩
      step := fun a ha => (mem_adds.1 ha).facts.2.2.2.2.2.2.2
      atomic := fun a ha b hb => (mem_adds.1 ha).atomic (mem_adds.1 hb)
      src := fun a ha x l hrf => by
        have ha := mem_adds.1 ha
        obtain ⟨b1, b2⟩ := before ha
        obtain ⟨-, -, -, af, ta, pa, -, -⟩ := ha.facts
        obtain ⟨v, j, z, g1, g2, g3, -, -, -, -, g4⟩ := ha
        obtain ⟨xw, -, xl, al⟩ := W.ha.wf.rf_wf _ _ _ hrf
        obtain ⟨o, ho, rfl⟩ := wd_in af al
        have hwl : W.H.In w (sm k c o) := in_wd wf ho
        by_cases hix : W.H.IsInit x
        · exact (W.ha.no_read_init hrf hix ww hwl (not_init_own hw) b2 b1).elim
        -- nothing from before the store is left
        have old : ∀ {t' : Thread k} {i' j' : Nat} {op : Op Empty .thread}, W.H.ev x = .own t' (t', i') j' (.acc ⟨cword k c e, op⟩) → W.H.proxy x = .generic → W.H.BasePath x w → x ≠ w → False := fun {_ _ _ _} hx' px hb hne =>
          W.ha.no_read_overwritten hrf ww hwl (Ne.symm hne) b2 b1 (W.ha.co_of_cause xw ww ⟨_, xl, hwl⟩ hne (W.ha.base_cause hb px pw (same_addr hx' hw)))
        rcases count_write Kn xl hix xw (by omega) with h | h | h | h | h <;> rw [ho] at *
        · exfalso
          obtain ⟨v', j', q1, q2, q3, q4, q5⟩ := h
          obtain ⟨z0, u0, iz, z1, z2, z3, z4, z5, z6⟩ := zeroed hw tw (by omega) he
          rw [h2] at z1 z5
          obtain rfl := thr_ext (q2.trans z1.symm) (q3.trans z2.symm) (q4.trans z3.symm)
          have : 153 + 3 * (e / 32) < 187 := by omega
          obtain rfl := once_before z277 (by decide) (zero_once (e / 32) (by omega)) (by omega) (ev_len q5) (ev_len z5) q1 z4
          have hj := ev_len q5
          obtain rfl := own_one (List.getElem?_eq_getElem hj) (by rw [(at_zero (by omega) hj (past_of q5) q1).2]; rfl) q5 z5
          refine old q5 (proxy_own q5 (by simp)) z6 fun h => ?_
          rw [h, hw] at q5
          obtain ⟨e1, e2, -⟩ := Event.own.inj q5
          obtain rfl := k.th_inj e1
          have e2 : iu = j' := congrArg Prod.snd e2
          rw [← e2] at q1; omega
        · exfalso
          have f := h.facts
          obtain ⟨v', j', _, q1, q2, q3, -, -, -, -, q5⟩ := h
          exact old q5 f.2.2.2.2.2.1 (bar0_before q5 hw f.2.2.2.2.1 tw (q2.trans h2.symm) q3 h3 (by omega) (.inl (by omega))) fun h => by rw [h, hw] at q5; cases q5
        · obtain ⟨y', hy', v', j', n', q1, q2, q3, q5⟩ := h
          exact .inl (lane3 hy' q1 q2 q3 q5)
        · exact .inr (mem_adds.2 h)
        · exact (W.ha.not_cause_rf hrf (h g4 ta pa g3 (by omega) g2)).elim }
end

/-- A lane's place in what the rank sends its expert, as it is made: event `a` is the lane's add, `b` its block's. -/
structure Placed (W : World k C) (t : Thread k) (s : Nat) (a b : W.E) : Prop where
  add : CountAdd W 460 t.1 (expertAt k C (item t)) a
  item_ : itemOf W a = item t
  tell : Tells W (expertAt k C (item t)) b
  cta : (W.H.ctaOf b).2 = t.1
  lane : ln t < 30
  num : ∃ (n : Nat) (F : Finset W.E), W.H.rv b = .num n ∧ (∀ x, x ∈ F ↔ CountAdd W 460 t.1 (expertAt k C (item t)) x ∧ W.H.co x a) ∧ s = n % 2 ^ 32 + F.card

/-- As many lanes of the block came before as `F` says, so with the lane itself they are of the block's. -/
theorem adds_few (Kn : Experts W) {c e : Nat} {a : W.E} {F : Finset W.E} (ha : CountAdd W 460 c e a) (hF : ∀ x, x ∈ F ↔ CountAdd W 460 c e x ∧ W.H.co x a) : F.card < (cell k C c e).card := by
  classical
  have hna : a ∉ F := fun h => W.ha.wf.co_irrefl a ((hF a).1 h).2
  have all : ∀ x ∈ insert a F, CountAdd W 460 c e x := fun x hx => by
    rcases mem_insert.1 hx with rfl | hx
    · exact ha
    · exact ((hF x).1 hx).1
  have h4 : (insert a F).card ≤ (cell k C c e).card := card_le_card_of_injOn (itemOf W) (fun x hx => adds_cell (all x (mem_coe.1 hx))) fun x hx y hy h => adds_item Kn (.inr rfl) (all x (mem_coe.1 hx)) (all y (mem_coe.1 hy)) h
  rw [card_insert_of_notMem hna] at h4; omega

/-- What an atomic update gives is what its event read. -/
theorem _root_.Lachesis.MegaMoeEightGpus.Nx.atom_gives {e : Env Nat Loc} {ρ : Valuation} {s s' : State} {r : Rec} (N : Nx e ρ s r s') (hv : Valid e s r s') {sem : Strength (Rd × Wr)} {sp : Win} {w x : Nat} {o : AtomOp} {a : Src Nat} {srcs : List (Src Nat)} (hl : line s.pc = (none, .atom sem sp w o x a srcs)) :
    ∃ l xs u pk, r = ⟨[[.acc ⟨l, .rmw sem (.atom o xs w) (some .ret) u⟩]], []⟩ ∧ s'.regs x = some (u.loaded w pk) := by
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  simp only [Instr.step] at h
  replace h := Option.bind_eq_some_iff.1 h; obtain ⟨v, -, h⟩ := h
  replace h := Option.bind_eq_some_iff.1 h; obtain ⟨l, -, h⟩ := h
  replace h := Option.bind_eq_some_iff.1 h; obtain ⟨ys, -, h⟩ := h
  replace h := Option.bind_eq_some_iff.1 h; obtain ⟨_, -, h⟩ := h
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨l, _, told.own 0, pick.num 0, h1.symm, by rw [← h2]; simp [TState.adv, TState.set]⟩

theorem placed_at (U : W.X.Each Uses) (B : Begins W) (Kn : Experts W) {t : Thread k} {i p : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) (hh : headOf p = 445) (hl : 460 < p) : ∃ a b, Placed W t (W.ρ t i 3780) a b := by
  classical
  obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi hpc (q := 460) (by omega) hl
  have hp' := hp.mono m2.le
  obtain ⟨w1, w2, w3, w4, v, hrc⟩ := count_at Kn m1 hp' (.inr m3)
  obtain ⟨a, ha⟩ := there m1 (hp _ m2) hrc
  have hv := valid_of_ev ha (by simp) (List.getElem?_eq_getElem m1)
  have l460 := count_lines.2.2.2.2.2
  obtain ⟨l, xs, z, pk, g1, g2⟩ := (W.nx (List.getElem?_eq_getElem m1)).atom_gives hv ((congrArg line m3).trans l460)
  rw [hrc] at g1
  obtain rfl : v = z := by simp at g1; exact g1.2.2
  have hA : CountAdd W 460 t.1 (expertAt k C (item t)) a := ⟨t, _, v, m3, rfl, w1, w2, w3, rfl, w4, ha⟩
  obtain ⟨y, hy, w, b, u, iu, n, q1, q2, q3, q4, q5, q6, q7, q8, -⟩ := based U B Kn ha hA.facts.2.2.2.2.1 w1 (by omega) w4
  have hb := (pass_tally Kn w4 hy q1 q2 q3 q4 q5).before W.ha a (mem_adds.2 hA)
  rw [sum_const, smul_eq_mul, Nat.mul_one, wd_length] at hb
  obtain ⟨F, hF⟩ : ∃ F, F = (countAdds W 460 t.1 (expertAt k C (item t))).filter (W.H.co · a) := ⟨_, rfl⟩
  have hFa : ∀ x, x ∈ F ↔ CountAdd W 460 t.1 (expertAt k C (item t)) x ∧ W.H.co x a := fun x => by rw [hF, mem_filter, mem_adds]
  have hr : W.H.rv a = .num ((n % 2 ^ 32 + F.card) % 2 ^ (8 * 4)) := by rw [hb, hF]
  have hz : v = .num ((n % 2 ^ 32 + F.card) % 2 ^ (8 * 4)) := by rw [← hr]; simp [Exec.rv, Exec.acc?, ha, Op.rv?, Op.mapR]
  refine ⟨a, b, hA, itemOf_own ha, q6, q7, w2, n, F, q8, hFa, ?_⟩
  have h2 := adds_few Kn hA hFa
  have h3 := cell_card (k := k) (C := C) (c := t.1) (e := expertAt k C (item t))
  have h4 : n % 2 ^ 32 ≤ 12288 := by
    obtain ⟨_, -, -, -, -, h1, -⟩ := told_base U B Kn q6 q8
    have := sent_low W (d := expertAt k C (item t) / 48) (e := expertAt k C (item t) % 48)
    rw [items_sent W.set] at h1; omega
  rw [show (3780 : Nat) = ans 460 0 from rfl, m4 0 (by decide), l460]
  change ((W.st t _).regs 330).getD 0 = _
  rw [g2, hz, Option.getD_some]
  simp only [Val.loaded]
  omega

theorem Placed.count (Kn : Experts W) {t : Thread k} {s : Nat} {a b : W.E} (P : Placed W t s a b) : ∃ (n : Nat) (F : Finset W.E), W.H.rv b = .num n ∧ (∀ x, x ∈ F ↔ CountAdd W 460 t.1 (expertAt k C (item t)) x ∧ W.H.co x a) ∧ s = n % 2 ^ 32 + F.card ∧ F.card < (cell k C t.1 (expertAt k C (item t))).card := by
  obtain ⟨n, F, h1, h2, h3⟩ := P.num
  exact ⟨n, F, h1, h2, h3, adds_few Kn P.add h2⟩

section
variable (U : W.X.Each Uses) (B : Begins W) (Kn : Experts W)
include U B Kn
/-- The place is below what the rank sends the expert. -/
theorem Placed.low {t : Thread k} {s : Nat} {a b : W.E} (P : Placed W t s a b) : s < C.sent k.j k.r (expertAt k C (item t) / 48) (expertAt k C (item t) % 48) := by
  obtain ⟨n, F, h1, -, h3, h4⟩ := P.count Kn
  obtain ⟨-, -, -, -, -, h5, -⟩ := told_base U B Kn P.tell h1
  rw [P.cta, items_sent W.set] at h5; omega

/-- Two rows and places of one expert are not put at one place. -/
theorem Placed.one {t u : Thread k} {s : Nat} {a b a' b' : W.E} (P : Placed W t s a b) (Q : Placed W u s a' b') (he : expertAt k C (item t) = expertAt k C (item u)) : t = u := by
  classical
  obtain ⟨n, F, h1, h2, h3, h4⟩ := P.count Kn
  obtain ⟨n', F', g1, g2, g3, g4⟩ := Q.count Kn
  have hT := P.tell
  have hT' := Q.tell
  rw [← he] at hT' g2 g4
  by_cases hb : b = b'
  · subst hb
    have hc : t.1.val = u.1.val := P.cta.symm.trans Q.cta
    obtain rfl : n = n' := Val.num.inj (h1.symm.trans g1)
    have hA := P.add
    have hA' := Q.add
    rw [← he] at hA'
    rw [← hc] at hA' g2
    have hin : ∀ {z}, CountAdd W 460 t.1 (expertAt k C (item t)) z → W.H.In z (sm k t.1 (4 * expertAt k C (item t))) := fun hz => in_wd hz.facts.2.2.2.1 (by omega)
    have hlt : ∀ {x y : W.E} {G H : Finset W.E}, CountAdd W 460 t.1 (expertAt k C (item t)) x → CountAdd W 460 t.1 (expertAt k C (item t)) y → (∀ z, z ∈ G ↔ CountAdd W 460 t.1 (expertAt k C (item t)) z ∧ W.H.co z x) → (∀ z, z ∈ H ↔ CountAdd W 460 t.1 (expertAt k C (item t)) z ∧ W.H.co z y) → W.H.co x y → G.card < H.card := fun {x y G H} hx hy hG hH hco => by
      refine card_lt_card ⟨fun z hz => ?_, fun h => W.ha.wf.co_irrefl x ((hG x).1 (h ((hH x).2 ⟨hx, hco⟩))).2⟩
      obtain ⟨z1, z2⟩ := (hG z).1 hz
      exact (hH z).2 ⟨z1, W.ha.wf.co_trans _ _ _ z2 hco ⟨_, hin z1, hin hy⟩⟩
    have haa : a = a' := by
      by_contra hne
      rcases W.ha.wf.co_total a a' hA.facts.2.2.1 hA'.facts.2.2.1 ⟨_, hin hA, hin hA'⟩ hne with h | h
      · have := hlt hA hA' h2 g2 h; omega
      · have := hlt hA' hA g2 h2 h; omega
    subst haa
    exact thr_item hc P.lane Q.lane (P.item_.symm.trans Q.item_)
  · exfalso
    have hin : ∀ {z}, Tells W (expertAt k C (item t)) z → W.H.In z (none, .heap k.r (768 + 8 * expertAt k C (item t) + 0)) := fun hz => by unfold Exec.In; rw [hz.facts.2.2.2.1]; exact mem_word.2 ⟨0, by decide, rfl⟩
    have far : ∀ {x y : W.E} {p q : Nat}, Tells W (expertAt k C (item t)) x → Tells W (expertAt k C (item t)) y → W.H.rv x = .num p → W.H.rv y = .num q → W.H.co x y → p % 2 ^ 32 + (cell k C (W.H.ctaOf x).2 (expertAt k C (item t))).card ≤ q % 2 ^ 32 := fun {x y p q} hx hy hp hq hco => by
      obtain ⟨F, k1, k2, -⟩ := told_base U B Kn hx hp
      obtain ⟨G, l1, l2, -⟩ := told_base U B Kn hy hq
      have hxF : x ∉ F := fun h => W.ha.wf.co_irrefl x ((k1 x).1 h).2
      rw [k2, l2, Nat.add_comm, ← sum_insert (f := fun b => (cell k C (W.H.ctaOf b).2 (expertAt k C (item t))).card) hxF]
      refine sum_le_sum_of_subset fun z hz => ?_
      rcases mem_insert.1 hz with rfl | hz
      · exact (l1 z).2 ⟨hx, hco⟩
      · obtain ⟨z1, z2⟩ := (k1 z).1 hz
        exact (l1 z).2 ⟨z1, W.ha.wf.co_trans _ _ _ z2 hco ⟨_, hin z1, hin hy⟩⟩
    rcases W.ha.wf.co_total b b' hT.facts.2.2.1 hT'.facts.2.2.1 ⟨_, hin hT, hin hT'⟩ hb with h | h
    · have := far hT hT' h1 g1 h; rw [P.cta] at this; omega
    · have := far hT' hT g1 h1 h; rw [Q.cta] at this; omega
end
end World
end Lachesis.MegaMoeEightGpus
