import Kernels.MegaMoeEightGpus.DataTop
import Kernels.MegaMoeEightGpus.DataSown
import Kernels.MegaMoeEightGpus.PoolM
import Kernels.MegaMoeEightGpus.NumQ
import Kernels.MegaMoeEightGpus.EpiQ
import Kernels.MegaMoeEightGpus.LackB2

/-! # The weight that a lane hears is its row's -/

namespace Lachesis.MegaMoeEightGpus.Num
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World
open Lachesis.MegaMoeEightGpus.Epi (segT tk tailL once path1 first_task)

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {own : Bool} {p q x c : Nat} {t u : Thread k} {i i' : Nat}

theorem given_byte (S : Launches) (m b : Nat) : given S m b < 256 := by
  unfold given
  cases S.init m b with
  | none => decide
  | some v => exact v.isLt
theorem word_bytes (S : Launches) (m b : Nat) : MegaMoeEightGpus.word S m b < 2 ^ 32 ∧ ∀ β < 4, bits (MegaMoeEightGpus.word S m b) (8 * β) 8 = given S m (b + β) := by
  have h0 := given_byte S m b
  have h1 := given_byte S m (b + 1)
  have h2 := given_byte S m (b + 2)
  have h3 := given_byte S m (b + 3)
  have e : MegaMoeEightGpus.word S m b = given S m b + 256 * given S m (b + 1) + 65536 * given S m (b + 2) + 16777216 * given S m (b + 3) := by
    unfold MegaMoeEightGpus.word; simp [List.range_succ]; omega
  rw [e]
  refine ⟨by omega, fun β hβ => ?_⟩
  unfold bits
  rcases (by omega : β = 0 ∨ β = 1 ∨ β = 2 ∨ β = 3) with rfl | rfl | rfl | rfl <;> norm_num <;> omega
theorem word_eq {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : ∀ β < 4, bits a (8 * β) 8 = bits b (8 * β) 8) : a = b := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  unfold bits at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  omega

/-- **What a lane loads of the ring's weights** is its row's. -/
theorem weight_loaded (F : Finished W) (TN : ToldAll W) {c0 ω : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hx : (W.pc t i, c0) ∈ wtLd) (hω : ω < 2 ^ 32)
    (HW : ∀ β < 4, W.Wrote (buf k (1492753152 + 4 * (192 * W.ρ t i 27612 + wtRow (wp t) (ln t) c0) + β)) (bits ω (8 * β) 8)) : W.ρ t (i + 1) (ans (W.pc t i) 0) = ω := by
  have hp0 := hp.mono (Nat.le_succ i)
  obtain ⟨h8, n, h1, h2, h3, hb, d, ad, hln, ha⟩ := weight_at TN hi hp0 hx
  have hc : c0 ≤ 64 := (by decide : ∀ x ∈ wtLd, x.2 ≤ 64) _ hx
  have hr : wtRow (wp t) (ln t) c0 < 192 := by have := W.wp_lt t; have := ln_lt t; unfold wtRow; omega
  generalize hy : 192 * W.ρ t i 27612 + wtRow (wp t) (ln t) c0 = y at *
  have hy' : y < 122880 := by omega
  have hsz : At.size = 3699186432 := rfl
  obtain ⟨v, pk, hrec, hreg⟩ := (W.nx (List.getElem?_eq_getElem hi)).rec_ld1 (show line (W.st t i).pc = _ from hln) ha (W.set.bytes_buf t W.set.gpu (by omega) (by decide) (by decide) (by omega))
  obtain ⟨e, he⟩ := there hi (hp i (Nat.lt_succ_self i)) hrec
  have me : W.Mine e := mine_own he
  have hre : W.H.Reads e := by simp [Exec.Reads, Exec.acc?, he, Op.reads, Op.mapR]
  have hnw : ¬W.H.Writes e := by simp [Exec.Writes, Exec.acc?, he, Op.writes, Op.mapR]
  have hrv : W.H.rv e = v := by simp [Exec.rv, Exec.acc?, he, Op.rv?, Op.mapR]
  have fpe : W.H.fp e = (MegaMoeEightGpus.bytesOf k k.r (1492753152 + 4 * y) 4).map k.byte := by unfold Exec.fp; rw [he]; rfl
  have gets : ∀ β < 4, ∀ w, W.H.rf w (buf k (1492753152 + 4 * y + β)) e → LeavesAt W.X w (buf k (1492753152 + 4 * y + β)) (bits ω (8 * β) 8) := fun β hβ w hrf =>
    wrote_read F.uses (by unfold MegaMoeEightGpus.Shared At.token At.sharedInner; omega) (HW β hβ) me hrf hnw fun a ma wa la =>
      pooled_first F.rooms.front F.totals.toSums TN F.opened (.inr ⟨by omega, by omega⟩) ma me wa (.inl hre) hnw la (W.ha.wf.rf_wf _ _ _ hrf).2.2.2
  have fpl : ∀ l, W.H.In e l → ∃ β < 4, l = buf k (1492753152 + 4 * y + β) := fun l hl => by
    unfold Exec.In at hl; rw [fpe] at hl
    obtain ⟨l0, h4, rfl⟩ := List.mem_map.1 hl
    exact bufRun_byte W.set W.set.gpu l0 h4
  obtain ⟨z, hz⟩ := read_num hre fun w l hrf => by
    obtain ⟨β, hβ, rfl⟩ := fpl l (W.ha.wf.rf_wf _ _ _ hrf).2.2.2
    exact ⟨_, gets β hβ w hrf⟩
  have hbits : ∀ β < 4, bits z (8 * β) 8 = bits ω (8 * β) 8 := fun β hβ => by
    have hn : (W.H.fp e)[β]? = some (buf k (1492753152 + 4 * y + β)) := by
      rw [fpe, show MegaMoeEightGpus.bytesOf k k.r (1492753152 + 4 * y) 4 = bufRun k k.r (1492753152 + 4 * y) 4 from rfl, bufRun_fp W.set W.set.gpu, List.getElem?_map, List.getElem?_range hβ]; rfl
    obtain ⟨w, hrf⟩ := W.ha.wf.rf_total e _ hre (List.mem_of_getElem? hn)
    have := get_part hrf (gets β hβ w hrf) (by exact space_none W _ _ ▸ rfl) ⟨z, hz⟩ hn
    rw [hz] at this
    exact Option.some.inj this
  obtain rfl : v = .num z := hrv.symm.trans hz
  have hans : W.ρ t (i + 1) (ans (W.pc t i) 0) = z % 2 ^ 32 := by
    have hl := (W.way t).pc_lt hi
    rw [ans_is W hi (by unfold ans; unfold len at hl; change W.pc t i < _ at hl; omega) ⟨le_rfl, by unfold ans; omega⟩, Nat.sub_self, hln]
    change ((W.st t (i + 1)).regs d).getD 0 = _
    rw [hreg]; rfl
  rw [hans]
  refine word_eq (Nat.mod_lt _ (by decide)) hω fun β hβ => ?_
  rw [← hbits β hβ]
  unfold bits
  rcases (by omega : β = 0 ∨ β = 1 ∨ β = 2 ∨ β = 3) with rfl | rfl | rfl | rfl <;> norm_num <;> omega

/-! ## Up to the shuffles -/

/-- The rounds' heads behind the weights: the line of the load, the first row less the lane's, the head, the register's number there, what it was before, the branch that leaves the load out, and the end of the stretch. -/
def wtL : List (Nat × Nat × Nat × Nat × Term × Nat × Nat) := [(3511, 0, 3512, 145312, .lit 1065353216, 3508, 4060), (4063, 32, 4064, 148384, .var 145312, 4059, 4610), (4611, 64, 4612, 151456, .var 148384, 4609, 5124)]
def heldOk (x : Nat × Nat × Nat × Nat × Term × Nat × Nat) : Bool := match x with
  | (pl, c, H, v, u, br, E) => decide ((pl, c) ∈ wtLd) && decide (predT H = [br, pl]) && (cutOf H).isSome && (List.range len).all (fun q => !ownBy q v || Nat.beq q H) && domOk H [(H + 1, E)] && decide ((v, some (.var (ans pl 0))) ∈ edge pl H) && decide ((v, some u) ∈ edge br H)
theorem held_ok : (wtL.all heldOk) = true := by decide +kernel
theorem held_far : line 3508 = (none, .bra 3512) ∧ line 3507 = (some (2802, true), .bra 3509) ∧ look (bankAt 3507) 2802 = some (.binary (.setp .lt 32 false) (.var 27604) (.lit 3)) ∧ headOf 3508 ≤ 3507 ∧
    line 4059 = (some (3399, true), .bra 4064) ∧ (look (bankAt 4059) 3399).any (fun t => sameT (strip t) (.binary (.setp .gt 32 false) (.var 27604) (.lit 2))) = true ∧
    line 4609 = (some (3992, true), .bra 4612) ∧ (look (bankAt 4609) 3992).any (fun t => sameT (strip t) (.binary (.setp .gt 32 false) (.var 27604) (.lit 2))) = true := by decide +kernel
theorem held_at : ∀ x ∈ wtL, x.1 + 1 = x.2.2.1 ∧ 3505 ≤ x.2.2.2.2.2.1 ∧ x.2.2.2.2.2.1 < x.1 ∧ x.2.2.2.2.2.2 ≤ 5124 ∧ x.2.2.1 < x.2.2.2.2.2.2 ∧ 100000 ≤ x.2.2.2.1 ∧ x.2.1 ≤ 64 := by decide

/-- **From within a round's stretch back to its weight**: by the load in a task of the ring's rows, and past it among the rank's own. -/
theorem held_back {pl c0 H v br E : Nat} {u0 : Term} (hx : (pl, c0, H, v, u0, br, E) ∈ wtL) (hi : i < (W.runs t).length) (hp : W.Past t i) (h1 : H ≤ W.pc t i) (h2 : W.pc t i < E) :
    ∃ j, j < i ∧ W.rnd t j = W.rnd t i ∧ (W.pc t j = pl ∧ W.ρ t j 27604 % 2 ^ 32 < 3 ∧ W.ρ t i v = W.ρ t (j + 1) (ans pl 0) ∨ W.pc t j = br ∧ 2 < W.ρ t j 27604 % 2 ^ 32 ∧ W.ρ t i v = u0.eval (W.ρ t j)) := by
  have ok := List.all_eq_true.1 held_ok _ hx
  unfold heldOk at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨hwt, hpr⟩, hcut⟩, hown⟩, hdom⟩, e1⟩, e2⟩ := ok
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := held_at _ hx
  dsimp only at b1 b2 b3 b4 b5 b6 b7
  have T := W.way t
  have hEl : E < tlen := by unfold tlen; omega
  -- the head
  obtain ⟨m, m1, m2, m3⟩ : ∃ m ≤ i, W.pc t m = H ∧ ∀ q, m < q → q ≤ i → H < W.pc t q ∧ W.pc t q < E := by
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · exact ⟨i, le_rfl, h.symm, fun q a b => by omega⟩
    · obtain ⟨m, a1, a2, a3⟩ := T.since_dom hdom hi.le (by change within _ (W.pc t i) = true; simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega) (by change W.pc t i < _; omega)
      refine ⟨m, a1.le, a2, fun q a b => ?_⟩
      have := a3 q a b
      simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at this
      change H + 1 ≤ W.pc t q ∧ W.pc t q < E at this; omega
  have hv : W.ρ t i v = W.ρ t m v := T.hold (H := H) (fun q hq h => by
      have := List.all_eq_true.1 hown q (List.mem_range.2 hq)
      rw [h, Bool.not_true, Bool.false_or, Nat.beq_eq] at this; exact this) b6 m1 hi.le fun q a b => by have := (m3 q a b).1; change W.pc t q ≠ H; omega
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := by
    cases m with
    | zero => exfalso; rcases T.code.cases with ⟨-, h0⟩ | ⟨-, h0⟩ <;> (have h1' := T.pc0; rw [h0] at h1'; change W.pc t 0 = _ at h1'; omega)
    | succ j => exact ⟨j, rfl⟩
  have hj : j < (W.runs t).length := by omega
  have hc := came_from W hj m2 (by omega) (by omega) hcut
  rw [hpr] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  have hrn : W.rnd t j = W.rnd t i := by
    have hw : 8 ≤ wp t := epi_warp hi hp (.inl (by omega))
    rw [Epi.rnd_is hw, Epi.rnd_is hw]
    refine T.cnt_same (by omega) fun q q1 q2 q3 => ?_
    have q3 : W.pc t q = 3436 := q3
    rcases Nat.lt_or_ge j q with h | h
    · rcases Nat.eq_or_lt_of_le (show j + 1 ≤ q from h) with rfl | h
      · omega
      · have := (m3 q h q2.le).1; omega
    · obtain rfl : q = j := by omega
      omega
  refine ⟨j, by omega, hrn, ?_⟩
  rcases hc with hc | hc
  · refine .inr ⟨hc, ?_, ?_⟩
    · have key : ∀ {tm : Term}, tm.eval (W.ρ t j) ≠ 0 → sameT (strip tm) (.binary (.setp .gt 32 false) (.var 27604) (.lit 2)) = true → 2 < W.ρ t j 27604 % 2 ^ 32 := fun {tm} h h' => by
        rw [← strip_eval, sameT_eq h'] at h
        simp only [Term.eval, op_gt] at h
        by_contra hn
        exact h (ite_eq_right (by omega))
      obtain ⟨f1, f2, f7, f8, f3, f4, f5, f6⟩ := held_far
      simp only [wtL, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
      rcases hx with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · have g3 := T.passed1 (i := j) (p := 3508) hj.le hc (by decide) f8 (by decide) f2 f7 (by decide)
        simp only [Term.eval, op_lt] at g3
        by_contra hn
        rw [ite_eq_left (by omega)] at g3; cases g3
      · obtain ⟨tm, g1, g2⟩ := (Option.any_eq_true _ _).1 f4
        exact key ((took_br hj hc f3 g1).1 (by rw [m2]; decide)) g2
      · obtain ⟨tm, g1, g2⟩ := (Option.any_eq_true _ _).1 f6
        exact key ((took_br hj hc f5 g1).1 (by rw [m2]; decide)) g2
    · rw [hv, T.enters' hj hc m2 rfl e2]
      simp only [wtL, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
      rcases hx with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> rfl
  · refine .inl ⟨hc, low_kind hj (by rw [show W.pc t j = pl from hc]; exact List.all_eq_true.1 low_kinds _ (List.mem_append_left _ (List.mem_map.2 ⟨_, hwt, rfl⟩))), ?_⟩
    rw [hv, T.enters' hj hc m2 rfl e1]
    have hl := T.pc_lt hj
    have hl : W.pc t j < len := hl
    rw [ans_is W hj (v := ans pl 0) (by unfold ans; unfold len at hl; omega) (by rw [hc]; unfold ans; omega), hc]
    simp only [Term.eval, bump]
    rw [ite_eq_left (by unfold ans; omega)]

/-- **In a stretch the register has the row's weight**: from the ring, or 1 among the rank's own rows. -/
theorem held_is (F : Finished W) {pl c0 H v br E n b s ω c' : Nat} {u0 : Term} (hx : (pl, c0, H, v, u0, br, E) ∈ wtL) (hi : i < (W.runs t).length) (hp : W.Past t i) (h1 : H ≤ W.pc t i) (h2 : W.pc t i < E) (hn : W.rnd t i = n + 1) (J : W.Tasked c' n (kindOf own false) b s) (hc : ld t.1 = ld c')
    (hω : if own then ω = one else ω < 2 ^ 32 ∧ ∀ β < 4, W.Wrote (buf k (1492753152 + 4 * (192 * b + wtRow (wp t) (ln t) c0) + β)) (bits ω (8 * β) 8)) : W.ρ t i v = ω := by
  have S := F.totals.toSums
  have kinds : ∀ {j}, j < (W.runs t).length → W.Past t j → W.rnd t j = n + 1 → 3505 ≤ W.pc t j → W.pc t j < 5124 → W.ρ t j 27604 = kindOf own false ∧ W.ρ t j 27612 = b := fun {j} a1 a2 a3 a4 a5 => by
    have hw : 8 ≤ wp t := epi_warp a1 a2 (.inl (by omega))
    obtain ⟨n1, d1, d2, -⟩ := first_task F.told a1 a2 ⟨hw, W.wp_lt t⟩ (by simp only [path1, within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega)
    obtain rfl : n1 = n := by omega
    exact ⟨post_pair S d2.1 J.1 hc, post_pair S d2.2.1 J.2.1 hc⟩
  cases own with
  | false =>
    obtain ⟨hω, HW⟩ : ω < 2 ^ 32 ∧ _ := hω
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := held_at _ hx
    dsimp only at b1 b2 b3 b4 b5 b6 b7
    obtain ⟨j, j1, j2, j3⟩ := held_back hx hi hp h1 h2
    have hr := fun h h' => kinds (j1.trans hi) (hp.mono j1.le) (j2.trans hn) h h'
    rcases j3 with ⟨a1, a2, a3⟩ | ⟨a1, a2, -⟩
    · rw [a3, ← a1]
      have hwt : (pl, c0) ∈ wtLd := (by decide : ∀ x ∈ wtL, (x.1, x.2.1) ∈ wtLd) _ hx
      refine weight_loaded F F.told (j1.trans hi) (hp.mono j1) (c0 := c0) (by rw [a1]; exact hwt) hω ?_
      rw [(hr (by omega) (by omega)).2]; exact HW
    · rw [(hr (by omega) (by omega)).1] at a2; exact absurd a2 (by decide)
  | true =>
    obtain rfl : ω = one := hω
    have up : ∀ {i}, i < (W.runs t).length → W.Past t i → W.rnd t i = n + 1 → ∀ {pl c0 H v br E : Nat} {u0 : Term}, (pl, c0, H, v, u0, br, E) ∈ wtL → H ≤ W.pc t i → W.pc t i < E → ∃ j, j < i ∧ W.rnd t j = n + 1 ∧ W.pc t j = br ∧ W.ρ t i v = u0.eval (W.ρ t j) := fun {i} hi hp hn {pl c0 H v br E u0} hx h1 h2 => by
      obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := held_at _ hx
      dsimp only at b1 b2 b3 b4 b5 b6 b7
      obtain ⟨j, j1, j2, j3⟩ := held_back hx hi hp h1 h2
      rcases j3 with ⟨a1, a2, -⟩ | ⟨a1, -, a3⟩
      · rw [(kinds (j1.trans hi) (hp.mono j1.le) (j2.trans hn) (by omega) (by omega)).1] at a2; exact absurd a2 (by decide)
      · exact ⟨j, j1, j2.trans hn, a1, a3⟩
    have one1 : ∀ {i}, i < (W.runs t).length → W.Past t i → W.rnd t i = n + 1 → 3512 ≤ W.pc t i → W.pc t i < 4060 → W.ρ t i 145312 = one := fun hi hp hn h1 h2 => by
      obtain ⟨j, -, -, -, h⟩ := up hi hp hn (.head _) h1 h2
      exact h
    have one2 : ∀ {i}, i < (W.runs t).length → W.Past t i → W.rnd t i = n + 1 → 4064 ≤ W.pc t i → W.pc t i < 4610 → W.ρ t i 148384 = one := fun hi hp hn h1 h2 => by
      obtain ⟨j, a, b, c, h⟩ := up hi hp hn (.tail _ (.head _)) h1 h2
      exact h.trans (one1 (a.trans hi) (hp.mono a.le) b (by omega) (by omega))
    simp only [wtL, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact one1 hi hp hn h1 h2
    · exact one2 hi hp hn h1 h2
    · obtain ⟨j, a, b, c, h⟩ := up hi hp hn (.tail _ (.tail _ (.head _))) h1 h2
      exact h.trans (one2 (a.trans hi) (hp.mono a.le) b (by omega) (by omega))

/-! ## The shuffles -/

/-- A lane's shuffle of weights, for row `e` of its two in piece `x` of its half. -/
def Piece.ear (g : Piece) (e : Nat) : Nat := if e = 0 then g.w0 else g.w1
def earOk (g : Piece) (x e : Nat) : Bool := wtL.any fun y => match y with
  | (_, c, H, v, _, _, E) => let p := g.ear e
    inside g p && together p && Nat.ble H p && Nat.blt p E && Nat.beq c (32 * (x / 4)) && Nat.blt x 12 && Nat.blt p g.h0.byWeight && Nat.blt p g.h1.byWeight &&
    match line p with | (none, .shfl .idx a q s r (.imm 31) _) => !Nat.beq a q && (match rd (bankAt p) s, rd (bankAt p) r with | some z, some z' => sameT (strip z) (.var v) && usesOnly [2] z' && (List.range 32).all (fun l => Nat.beq (z'.eval fun _ => l) (2 * (l % 4) + e + 8 * (x % 4))) | _, _ => false) | _ => false
theorem ears_ok : (pieces.zipIdx.all fun (g, x) => earOk g x 0 && earOk g x 1) = true := by decide +kernel

/-- **What a lane hears is the weight of its row**: of row `e` of the two that it has in piece `x` of the half. -/
theorem heard_weight (F : Finished W) {g : Piece} {x0 e b s w l n c1 c' ω : Nat} (hgx : (g, x0) ∈ pieces.zipIdx) (he : e < 2) (H : Here W c1 w l n t i) (hc : ld c1 = ld c') (h1 : g.ear e < W.pc t i) (h2 : W.pc t i < g.hi) (J : W.Tasked c' n (kindOf own false) b s)
    (hω : if own then ω = one else ω < 2 ^ 32 ∧ ∀ β < 4, W.Wrote (buf k (1492753152 + 4 * (192 * b + (96 * ((w - 8) / 4) + (8 * x0 + (2 * (l % 4) + e)))) + β)) (bits ω (8 * β) 8)) : W.ρ t i (ans (g.ear e) 0) = ω := by
  have hg : g ∈ pieces := List.fst_mem_of_mem_zipIdx hgx
  have ok := List.all_eq_true.1 ears_ok _ hgx
  dsimp only at ok
  rw [Bool.and_eq_true] at ok
  have ok : earOk g x0 e = true := by rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl <;> [exact ok.1; exact ok.2]
  unfold earOk at ok
  obtain ⟨⟨pl, c0, H0, v, u0, br, E⟩, hx, ok⟩ := List.any_eq_true.1 ok
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hin, htog⟩, hHp⟩, hpE⟩, rfl⟩, hx12⟩, -⟩, -⟩, hmt⟩ := ok
  split at hmt
  swap
  · cases hmt
  rename_i a q s0 r m hln0
  rw [Bool.and_eq_true] at hmt
  obtain ⟨haq, hmt⟩ := hmt
  have haq : a ≠ q := fun h => by rw [h, Nat.beq_refl] at haq; cases haq
  split at hmt
  swap
  · cases hmt
  rename_i z z' hz hz'
  simp only [Bool.and_eq_true] at hmt
  obtain ⟨⟨hsz, honly⟩, hidx⟩ := hmt
  obtain ⟨j, j1, Hj, j2, j3⟩ := H.back hg hin h1 h2
  have hl32 : l < 32 := by rw [← H.lane]; exact ln_lt t
  have hq : z'.eval (W.ρ t j) = 2 * (l % 4) + e + 8 * (x0 % 4) := by
    have := List.all_eq_true.1 hidx l (List.mem_range.2 hl32)
    rw [Nat.beq_eq] at this
    rw [← this]
    exact uses_eval (fun v hv => by rw [List.mem_singleton.1 hv, ln_num Hj.lt.le, Hj.lane]) honly
  have hln : line (W.pc t j) = (none, .shfl .idx a q s0 r (.imm 31) m) := (congrArg line j2).trans hln0
  obtain ⟨n0, ⟨u, i', u1, u2, u3, u4, u5, u6, u7, u8⟩, hreg⟩ := shfl_idx Hj.lt Hj.past (H.past j j1) hln haq (by rw [j2]; exact hz) (by rw [j2]; exact hz') (by rw [hq]; omega)
  have hgv := (W.way t).gave Hj.lt (k := 0) (r := a) (by rw [show line (W.st t j).pc = _ from hln]; rfl) (by decide)
  rw [show (W.st t j).pc = g.ear e from j2, hreg, Option.getD_some] at hgv
  rw [j3 0 (by decide), hgv, u8, ← strip_eval, sameT_eq hsz]
  -- the mate, and its task
  have hm : Mate t u := ⟨u1.symm, u2.symm⟩
  have hlu : line (W.pc u i') = (none, .shfl .idx a q s0 r (.imm 31) m) := by rw [u7]; exact hln
  have hpu : W.pc u i' = g.ear e := u7.trans j2
  have hsame := (((prem W).meet hm Hj.lt u4 Hj.past u5 (W.clean Hj.past) (W.clean u5) (by rw [hln]; rfl) (by rw [hlu]; rfl) trivial u6.symm)).1
  have hT : tk W t j = tk W u i' := by
    have h7 : ∀ K ∈ barLs 2, together K = true := by decide +kernel
    exact Nat.le_antisymm (cntL_les (by decide) fun K hK => (hsame.1.cnt K (h7 K hK)).le) (cntL_les (by decide) fun K hK => (hsame.1.cnt K (h7 K hK)).ge)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := held_at _ hx
  dsimp only at b1 b2 b3 b4 b5 b6 b7
  have hwu : 8 ≤ wp u := epi_warp u4 u5 (.inl (by omega))
  have hrn : W.rnd u i' = n + 1 := by rw [Epi.turn_tk u4.le hwu (.inl ⟨by omega, by omega⟩), ← hT, Hj.task]
  have hcu : u.1.val = c1 := (congrArg Fin.val u1).trans H.cta
  have hlt : ω < 2 ^ 32 := by cases own <;> simp only [Bool.false_eq_true, ite_true, ite_false] at hω <;> [exact hω.1; (rw [hω]; decide)]
  have := held_is F hx u4 u5 (by omega) (by omega) hrn J (by rw [hcu]; exact hc) (ω := ω) (by
    cases own with
    | true => exact hω
    | false =>
      refine ⟨hω.1, ?_⟩
      have e1 : wtRow (wp u) (ln u) (32 * (x0 / 4)) = 96 * ((w - 8) / 4) + (8 * x0 + (2 * (l % 4) + e)) := by
        have h3 : ln u = _ := u3.trans hq
        rw [h3, u2, H.warp]; unfold wtRow; omega
      rw [e1]; exact hω.2)
  show W.ρ u i' v % 2 ^ 32 = ω
  rw [this]; exact Nat.mod_eq_of_lt hlt

/-- **The weight of the row at place `p`**, as the epilogue finds it. -/
theorem weight_there (F : Finished W) (A : Sits W own p q x c) : if own then (workOf k C q x c).weight = one else (workOf k C q x c).weight < 2 ^ 32 ∧ ∀ β < 4, W.Wrote (buf k (1492753152 + 4 * p + β)) (bits (workOf k C q x c).weight (8 * β) 8) := by
  cases own with
  | true =>
    obtain ⟨-, -, rfl, -⟩ : q = k.r ∧ p = x ∧ c = 6 ∧ x < k.rows := A
    rfl
  | false =>
    obtain ⟨_, _, -, -, -, -, -, -, hc⟩ : ∃ (u : Thread k) (i : Nat), _ := id A
    have hw : workOf k C q x c = routed k.S k.j q x c (C.expert k.j q x c) := by unfold workOf; rw [ite_eq_right (by omega)]
    rw [hw]
    have G := ring_facts F
    obtain ⟨h1, h2⟩ := word_bytes k.S (MegaMoeEightGpus.source k.j q) (At.weight - At.token + 4 * (6 * x + c))
    refine ⟨h1, fun β hβ => ?_⟩
    change W.Wrote _ (bits (MegaMoeEightGpus.word k.S (MegaMoeEightGpus.source k.j q) (At.weight - At.token + 4 * (6 * x + c))) (8 * β) 8)
    rw [h2 β hβ]
    exact ⟨(ring_written F G A).2.2 β hβ, fun w m h => (ring_leaves F G A m h).2.2 β hβ⟩
end Lachesis.MegaMoeEightGpus.Num
