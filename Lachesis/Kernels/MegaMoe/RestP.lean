import Kernels.MegaMoe.RestC
import Kernels.MegaMoe.ToldP
import Kernels.MegaMoe.Places

/-! # Which row a lane of the first part pulls -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u : Thread k} {i j : Nat} {N : Nat → Nat}

namespace World
/-- A lane's place among its expert's rows is its row's, among all rows, less those of the experts before. -/
theorem spot_is (TN : Totals W N) (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 663) : W.ρ t i 109986 = W.ρ t i 105121 - W.ρ t i 105634 := by
  have T := W.way t
  obtain ⟨j0, g1, g2, g3⟩ := T.since_dom pull_doms.2.2.1 hi.le (by rw [show (W.st t i).pc = 663 from hpc]; decide) (T.pc_lt hi)
  have hK : W.pc t j0 = 634 := g2
  obtain ⟨m, rfl⟩ := has_pred hK (by decide)
  have hm : m < (W.runs t).length := by omega
  have hpr := came_from W hm hK (by decide) (by decide +kernel)
  rw [pull_heads.2.2.2.2.2.2.1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with h | h
  swap
  · exfalso
    have := (places TN _ t m le_rfl hm (hp.mono (by omega)) (.inr (by rw [h]; decide))).1
    omega
  have e3 := edge_far W hm h hK rfl pull5.2.2.2.2.2.2.1 (by decide)
  have hh := here TN.toLanes hm (hp.mono (by omega)) (by rw [h]; decide)
  have h17 := cum_le N TN.small (W.ρ t m 105632 + 1) (by omega)
  have kk : ∀ v ∈ [105121, 105634, 109986], W.ρ t i v = W.ρ t (m + 1) v := fun v hv => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact held_own W (H := 395) (by simp) g1.le hi.le g3 (by decide)
    · exact held_own W (H := 416) (by simp) g1.le hi.le g3 (by decide)
    · exact held_own W (H := 634) (by simp) g1.le hi.le g3 (by decide)
  have k1 : ∀ v ∈ [105121, 105634], W.ρ t (m + 1) v = W.ρ t m v := fun v hv => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact held_own W (H := 395) (D := [(634, 635)]) (by simp) (Nat.le_succ m) hm (fun q h1 h2 => by rw [show q = m + 1 by omega, hK]; decide) (by decide)
    · exact held_own W (H := 416) (D := [(634, 635)]) (by simp) (Nat.le_succ m) hm (fun q h1 h2 => by rw [show q = m + 1 by omega, hK]; decide) (by decide)
  simp only [Term.eval, op_mov] at e3
  rw [op_sub _ _ _ (by omega)] at e3
  rw [kk 109986 (by simp), kk 105121 (by simp), kk 105634 (by simp), k1 105121 (by simp), k1 105634 (by simp), e3]; omega

/-- The word that a lane waits for: `poll663`, saying which. -/
theorem poll_slot (TN : Totals W N) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 663) :
    addrT.eval (W.ρ t i) = bufA k + 21140224 + 4 * (17280 * W.ρ t i 105632 + W.ρ t i 109986) := by
  have G := (places TN _ t i le_rfl hi hp (.inr (by rw [hpc]; decide))).2
  have hh : headOf 663 ≤ 634 := line663.2.2.1.le
  have hNe := TN.each _ (show W.ρ t i 105632 < 16 from Nat.lt_succ_of_le G.e)
  have hc := G.c
  obtain ⟨s1, s2, s3⟩ := sums639 TN hi hp hpc (by decide) (by decide) G fun u i' h1 h2 h3 h4 => by
    refine (places TN _ u i' le_rfl h2 h3 (.inr ?_)).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
    rcases h4 with h4 | h4 | h4 <;> rw [h4] <;> decide
  have s3 := s3 (by decide)
  have hh' : ∀ {q}, 634 ≤ q → headOf 663 ≤ q := fun h => hh.trans h
  -- the quotient
  have q645 : W.ρ t i 5260 = W.ρ t i 109986 := by
    obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi hpc (q := 645) (hh' (by decide)) (by decide)
    obtain ⟨n', vs, g1, g2, g3⟩ := alu_gives m1 (hp.mono m2.le) (by rw [m3]; exact line645.1)
    have Nx := W.nx (List.getElem?_eq_getElem m1)
    have v1 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg 470) (by rw [show (W.st t _).pc = 645 from m3]; exact line645.2.1)
    have v2 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg 476) (by rw [show (W.st t _).pc = 645 from m3]; exact line645.2.2)
    simp only [List.mapM_cons, List.mapM_nil, v1, v2, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at g2
    have k1 : W.ρ t i 109986 = W.ρ t (i - (663 - 645)) 109986 := (W.way t).still' (q := 645) hi.le hpc (by decide) (hh' (by decide)) (by decide) (t := .var 109986) (by decide)
    have k2 : W.ρ t i 5212 = W.ρ t (i - (663 - 645)) 5212 := (W.way t).still' (q := 645) hi.le hpc (by decide) (hh' (by decide)) (by decide) (t := .var 5212) (by decide)
    rw [← g2] at g3
    simp only [Term.eval, ← k1, ← k2, s1] at g3
    have := div_is g3 (by decide)
    rw [show (5260 : Nat) = ans 645 0 from rfl, m4 0 (by decide), line645.1]
    change ((W.st t (i - (663 - 645) + 1)).regs 481).getD 0 = _
    rw [g1, Option.getD_some, this, show 1 % 2 ^ 32 = 1 by rfl, Nat.div_one, Nat.mod_eq_of_lt (by omega), k1]
  have zero : AluOp.apply (.sub 32) [W.ρ t i 109986, AluOp.apply (.mulLo 32) [W.ρ t i 5260, W.ρ t i 5212]] = 0 := by
    rw [q645, s1, op_mul, Nat.mul_one, Nat.mod_eq_of_lt (by omega), op_sub _ _ _ le_rfl, Nat.sub_self]; rfl
  have q653 : W.ρ t i 5324 = 0 := by
    obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi hpc (q := 653) (hh' (by decide)) (by decide)
    obtain ⟨n', vs, g1, g2, g3⟩ := alu_gives m1 (hp.mono m2.le) (by rw [m3]; exact line653.1)
    have Nx := W.nx (List.getElem?_eq_getElem m1)
    have v1 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg 485) (by rw [show (W.st t _).pc = 653 from m3]; exact line653.2.1)
    have v2 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg 488) (by rw [show (W.st t _).pc = 653 from m3]; exact line653.2.2)
    have v0 : (W.st t (i - (663 - 653))).val (env k d t) (.imm 0) = some 0 := rfl
    simp only [List.mapM_cons, List.mapM_nil, v0, v1, v2, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at g2
    have kk : ∀ v ∈ [109986, 5260, 5212, 5292], W.ρ t i v = W.ρ t (i - (663 - 653)) v := fun v hv =>
      (W.way t).still' (q := 653) hi.le hpc (by decide) (hh' (by decide)) (by decide) (t := .var v) (by revert v; decide)
    rw [← g2] at g3
    simp only [Term.eval, ← kk 109986 (by simp), ← kk 5260 (by simp), ← kk 5212 (by simp), ← kk 5292 (by simp), s3, zero, op_add] at g3
    rw [show (5324 : Nat) = ans 653 0 from rfl, m4 0 (by decide), line653.1]
    change ((W.st t (i - (663 - 653) + 1)).regs 489).getD 0 = _
    rw [g1, Option.getD_some]; exact fns_one g3
  have hb := buf hi.le hp (by rw [hpc]; decide) (by rw [hpc]; decide)
  have hB := (buf_room W).2.1
  rw [addrT, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
  simp only [seatT, Term.eval, zero, q653, s3, popc_one, G.a, op_sel, op_lt, op_add, op_mad, op_wide32, hb, q645]
  simp only [ite_self]
  exact addr_num G.e (hc.trans_le hNe) hB

/-- Row `x` is the `s`th of expert `e` in the table of rows. -/
def Listed (W : World k d C) (e s x : Nat) : Prop := ∃ (u : Thread k) (j : Nat) (a : W.E), W.pc u j = 335 ∧ row u = x ∧ C.expert x = e ∧ W.ρ u j 2708 = s ∧ j < (W.runs u).length ∧ W.Past u j ∧
  W.H.ev a = .own u (u, j) 0 (.acc ⟨gl k (bufA k + 21140224 + 4 * (17280 * e + s)) 4, .write (.strong .relaxed .sys) (x + 1)⟩)
theorem listed_one {e s x x' : Nat} (h : W.Listed e s x) (h' : W.Listed e s x') : x = x' := by
  obtain ⟨u, j, a, h1, rfl, h3, h4, h5, h6, -⟩ := h
  obtain ⟨u', j', a', g1, rfl, g3, g4, g5, g6, -⟩ := h'
  rw [(row_slot h5 g5 h6 g6 h1 g1 (h3.trans g3.symm) (h4.trans g4.symm)).1]

/-- A store of the table that reaches a place is of the row listed there. -/
theorem listed_of {w : W.E} {u : Thread k} {j j' : Nat} {y : Ev Loc} {l : Loc} {e s : Nat} (he : e < 16) (hs : s < 17280) (hw : W.H.ev w = .own u (u, j) j' y) (hpc : W.pc u j = 335) (hl : W.H.In w l) (hl' : l ∈ gl k (bufA k + 21140224 + 4 * (17280 * e + s)) 4) :
    ∃ x < 17280, W.Listed e s x ∧ W.H.ev w = .own u (u, j) 0 (.acc ⟨gl k (bufA k + 21140224 + 4 * (17280 * e + s)) 4, .write (.strong .relaxed .sys) (x + 1)⟩) := by
  have hi := in_run hw
  have hp := past_of hw
  obtain ⟨-, d1, -, -, d4⟩ := at335 hi hp hpc
  have d6 : row u < 17280 := Nat.lt_of_lt_of_le d1 (out_room W).2.2.2
  obtain ⟨-, -, a4⟩ := in_place hw hpc hl
  obtain ⟨p1, p2⟩ := places_meet a4 hl' (low_place hi hp hpc) hs
  clear a4 hl'
  rw [p1, p2] at d4
  refine ⟨row u, d6, ?_⟩
  unfold Listed
  generalize gl k (bufA k + 21140224 + 4 * (17280 * e + s)) 4 = fp at d4 ⊢
  obtain ⟨rfl, rfl⟩ := rec_one hw (List.getElem?_eq_getElem hi) (by rw [d4])
  exact ⟨⟨u, j, w, hpc, rfl, p1, p2, hi, hp, hw⟩, hw⟩

/-- **What a pull reads of the table is the row listed at its place**, and one. -/
theorem row_read (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hpc : W.pc t i = 663) {e s : Nat} (he : W.ρ t i 105632 = e) (hs : W.ρ t i 105121 - W.ρ t i 105634 = s) : ∃ x < 17280, W.Listed e s x ∧ W.ρ t (i + 1) 5404 = x + 1 := by
  have TN := told_all_right W
  have hpi := hp.mono (Nat.le_succ i)
  obtain ⟨-, -, -, -, -, a6⟩ := lines_row
  have hadr := poll_slot TN hi hpi hpc
  have G := (places TN _ t i le_rfl hi hpi (.inr (by rw [hpc]; decide))).2
  have hc := G.c
  have h15 := G.e
  rw [spot_is TN hi hpi hpc, hs, he] at hadr
  rw [spot_is TN hi hpi hpc, hs, he] at hc
  have hNe := TN.each e (by omega)
  have N' := W.nx (List.getElem?_eq_getElem hi)
  have hva := rd_ok N'.win N'.lt32 N'.on.2 (a := .disp 497 64 0) (by rw [show (W.st t i).pc = 663 from hpc]; exact line663.2.1)
  rw [hadr] at hva
  obtain ⟨-, h64, h16⟩ := buf_room W
  have hroom : bufA k ≤ bufA k + 21140224 + 4 * (17280 * e + s) ∧ bufA k + 21140224 + 4 * (17280 * e + s) + 4 ≤ bufA k + 22246144 ∧ (bufA k + 21140224 + 4 * (17280 * e + s)) % 4 = 0 := by omega
  obtain ⟨v, hv⟩ : ∃ v, v = bufA k + 21140224 + 4 * (17280 * e + s) := ⟨_, rfl⟩
  have hlow : bufA k + 21140224 ≤ v := by omega
  rw [← hv] at hva hroom
  clear hadr
  have hl : line (W.pc t i) = _ := (congrArg line hpc).trans a6
  have hvalid := spin_valid hi hl (by omega) ⟨v, hva, hroom.1, by omega, hroom.2.2, by decide⟩
  obtain ⟨r, n, c, q1, q2, q3⟩ := spin_head hi hp hl (by decide) hva hroom.1 (by omega) hroom.2.2 (by decide) hvalid
  obtain ⟨f1, f2, f3⟩ := read_facts q1
  have hreg : W.ρ t (i + 1) 5404 = n % 2 ^ 32 := by
    rw [ans_is W hi (by decide) (by rw [hpc]; decide), hpc, a6]
    change ((W.st t (i + 1)).regs 498).getD 0 = _
    rw [q3, Option.getD_some, show 8 * 4 = 32 by rfl]
  have hne : n % 2 ^ 32 ≠ 0 := fun h0 => by
    rw [op_eq, ite_eq_left (by rw [h0]; rfl)] at q2; cases q2
  have hin : ∀ l, W.H.In r l ↔ l ∈ gl k v 4 := fun l => by unfold Exec.In; rw [f1]
  obtain ⟨hlen, hg⟩ := gl_at W hroom.1 (show v + 4 ≤ bufA k + 371311872 by omega)
  -- who wrote it: the host, or a store of a row at this place
  have src : ∀ {w l}, W.H.rf w l r → W.H.IsInit w ∨ ∃ (x : Nat) (u : Thread k) (j : Nat), x < 17280 ∧ W.Listed e s x ∧ W.H.ev w = .own u (u, j) 0 (.acc ⟨gl k v 4, .write (.strong .relaxed .sys) (x + 1)⟩) := fun {w l} hrf => by
    obtain ⟨hw, -, hl, hl'⟩ := W.ha.wf.rf_wf _ _ _ hrf
    by_cases hiw : W.H.IsInit w
    · exact .inl hiw
    right
    obtain ⟨j2, k1, k2⟩ := mem_gl ((hin l).1 hl')
    obtain ⟨u', i', j', b', rc, g1, g2, g3, g4, g5, g6 | ⟨y, g6, g7, g8, g9⟩ | ⟨g6, -, -⟩⟩ := writer (o := v + j2 - bufA k) hl hiw hw (by rw [show bufA k + (v + j2 - bufA k) = v + j2 by omega]; exact k2) (by omega)
    · exfalso
      obtain ⟨st, k3, k4⟩ := g5
      obtain ⟨sm, k5⟩ := zero_write W g2 g3 g6.1 k3 k4
      rcases b' with ⟨fp, op⟩
      simp only at k5; subst k5
      obtain ⟨c2, p2⟩ := write_ordinary g1
      exact W.ha.not_cause_rf hrf (W.ha.base_cause (polls_over q1 g1 (.inr hpc) g6.2 c2) (proxy_own q1 (by simp)) p2)
    · exfalso
      have := (by decide : ∀ x ∈ putL, x.2.2 ≤ 21140224 ∨ 22246144 ≤ x.2.1) y g6
      omega
    · obtain ⟨x, h8, h9, h10⟩ := listed_of (e := e) (s := s) (by omega) (by omega) g1 g6 hl (by rw [← hv]; exact (hin l).1 hl')
      exact ⟨x, u', i', h8, h9, by rw [hv]; exact h10⟩
  rw [hreg]
  rcases one_source W.ha f2 (fun {w l} hrf => (src hrf).imp_right fun ⟨x, u, j, _, _, h7⟩ => ⟨.inl (.of_acc q1 h7 (.inr ⟨by simp [ScopeIncludes, scope?, acc?, q1, Op.scope?, Op.mapR], by simp [ScopeIncludes, scope?, acc?, h7, Op.scope?, Op.mapR]⟩)), fun l' hl' => by simp only [Exec.In, Exec.fp, h7, Ev.fp]; exact (hin l').1 hl'⟩) with h0 | ⟨w, hwi, hw⟩
  · exfalso
    refine hne (Nat.le_zero.1 (byte_le (w := 4) (Nat.mod_lt _ (by decide)) fun i0 hi0 => .inl ?_))
    obtain ⟨e0, l, hrf, hal, g1 | ⟨t', j2, j', y, rc, g1, -⟩⟩ := byte_from W f1 f2 f3 hroom.1 (by omega) hi0
    · have hz := KLaunch.Holds.init W.set.admits (W.set.host.words.2 (v + i0 - bufA k) (by omega) (by omega)) (j := 0) (l := l) (by decide) (by
        rw [show inBuffer k (v + i0 - bufA k) + 0 = v + i0 by unfold inBuffer; change bufA k + _ + 0 = _; omega]; exact hal)
      have := g1.2 _ hz
      interval_cases i0 <;> omega
    · exact (not_init_own g1 (h0 _ _ hrf)).elim
  · obtain ⟨l0, k3, -⟩ := hg 0 (by decide)
    obtain ⟨x, u, j, hx', hx, h7⟩ := (src (hw l0 ((hin l0).2 (List.mem_of_getElem? k3)))).resolve_left hwi
    refine ⟨x, hx', hx, ?_⟩
    have afp : W.H.fp w = gl k v 4 := by simp only [Exec.fp, h7, Ev.fp]
    have awv : W.H.wv w = .num (x + 1) := by simp [Exec.wv, h7, Exec.acc?, Op.mapR]
    have hrv : W.H.rv r = W.H.wv w := W.ha.rv_eq f2 hw (by rw [f1, afp]) (.inr ⟨_, 8, awv, fun l hl => ?_, by rw [f1, hlen]; omega⟩)
    · rw [f3, awv] at hrv; rw [Val.num.inj hrv]; omega
    · rw [f1] at hl
      obtain ⟨j, -, h5⟩ := mem_gl hl
      obtain ⟨_, _, _, _, _, _, _, hsp, -⟩ := id W.he
      obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte h5
      rw [hsp]; rfl
end World
end Lachesis.MegaMoe
