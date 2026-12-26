import Kernels.MegaMoe.NumO

/-! # Each lane hears the weights of its rows, and its numbers are the layer's -/

namespace Lachesis.MegaMoe.Num
open Lachesis.MegaMoe Front Flow Warp Exec World Epi

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t u : Thread k} {i i' j : Nat} {c w l T : Nat}

/-- Two lanes at one meeting are in one task. -/
theorem mate_task (hm : Mate t u) (hi : i < (W.runs t).length) (hi' : i' < (W.runs u).length) (hp : W.Past t i) (hp' : W.Past u i') (h1 : (line (W.pc t i)).2.mask.isSome) (h2 : (line (W.pc u i')).2.mask.isSome) (h : (W.st t i).meets = (W.st u i').meets) : tk W t i = tk W u i' := by
  have hsame := (((prem W).meet hm hi hi' hp hp' (W.clean hp) (W.clean hp') h1 h2 trivial h)).1
  have h7 : ∀ K ∈ barLs 2, together K = true := by decide +kernel
  exact Nat.le_antisymm (cntL_les (by decide) fun K hK => (hsame.1.cnt K (h7 K hK)).le) (cntL_les (by decide) fun K hK => (hsame.1.cnt K (h7 K hK)).ge)

/-- The four loads of weights: the line, the first row less the lane's, the head where the register is the block's own number, that number, and the branch that leaves the load out. -/
def wtL : List (Nat × Nat × Nat × Nat × Nat) := [(2990, 0, 2991, 141472, 2987), (3338, 32, 3339, 142752, 3334), (3895, 64, 3896, 146336, 3891), (4438, 96, 4439, 149920, 4434)]
/-- What a lane of row `c + lane` finds at the branch. -/
def farT (c : Nat) : Term := .binary (.setp .gt 32 false) (bif Nat.beq c 0 then .var 2 else .binary (.add 32) (.var 2) (.lit c)) (.lit 119)
def wtOk (x : Nat × Nat × Nat × Nat × Nat) : Bool := match x with
  | (pl, c, H, v, br) => Nat.beq H (pl + 1) && decide (predT H = [br, pl]) && (cutOf H).isSome && (List.range len).all (fun q => !ownBy q v || Nat.beq q H) && decide ((v, some (.var (ans pl 0))) ∈ edge pl H) && Nat.ble c 96 && wtLd.any (Nat.beq pl) &&
      (match line br with | (some (r, true), .bra q) => Nat.beq q H && (match look (bankAt br) r with | some z => sameT (strip z) (farT c) | none => false) | _ => false) &&
      (match line pl with | (none, .ld .weak (.sp .global) 4 [_] a) => (match rd (bankAt pl) a with | some z => sameT (strip z) (wtT (wtRow c)) | none => false) | _ => false) && within path1 pl
theorem wts_ok : (wtL.all wtOk) = true := by decide +kernel

/-- **At the head behind a load of weights** a lane of the half has its row's weight. -/
theorem weight_head {pl c H v br : Nat} (hx : (pl, c, H, v, br) ∈ wtL) (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = H) (hln : ln t + c < 120) : ∃ j, j + 1 = i ∧ W.pc t j = pl ∧ W.ρ t i v = W.ρ t (j + 1) (ans pl 0) := by
  have ok := List.all_eq_true.1 wts_ok _ hx
  unfold wtOk at ok
  simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq, ble_dec] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, hpr⟩, hcut⟩, -⟩, hedge⟩, h96⟩, hwt⟩, hbr⟩, -⟩, -⟩ := ok
  have T := W.way t
  have small : ∀ x ∈ wtL, x.1 + 1 < len ∧ 24 ≤ x.2.2.2.2 ∧ x.2.2.2.2 ≠ x.1 ∧ x.2.2.2.2 + 1 ≠ x.1 + 1 := by decide
  obtain ⟨hlen, h24, hne, hne'⟩ := small _ hx
  dsimp only at hlen h24 hne hne'
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := by
    cases i with
    | zero => exfalso; have h9 : W.pc t 0 = 0 := T.pc0; omega
    | succ j => exact ⟨j, rfl⟩
  have hj : j < (W.runs t).length := by omega
  have hpj : W.Past t j := hp.mono (Nat.le_succ j)
  have h1 := came_from W hj hpc hlen hcut
  rw [hpr] at h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
  rcases h1 with h1 | h1
  · -- the branch is for lanes past the half
    exfalso
    split at hbr
    · rename_i r q hl
      rw [Bool.and_eq_true, Nat.beq_eq] at hbr
      obtain ⟨rfl, hbr⟩ := hbr
      split at hbr
      · rename_i z hz
        have h2 := (took_br hj h1 hl hz).1 (by rw [hpc]; omega)
        rw [← strip_eval, sameT_eq hbr] at h2
        have hl2 : W.ρ t j 2 = ln t := ln_num hj.le
        have h3 := ln_lt t
        unfold farT at h2
        apply h2
        cases hc : Nat.beq c 0 with
        | true => rw [Nat.beq_eq] at hc; subst hc; simp only [Nat.beq_refl, Bool.cond_true, Flow.Term.eval, op_gt, hl2]; rw [ite_eq_right (by omega)]
        | false => simp only [hc, Bool.cond_false, Flow.Term.eval, op_gt, op_add, hl2]; rw [ite_eq_right (by omega)]
      · cases hbr
    · cases hbr
  · refine ⟨j, rfl, h1, ?_⟩
    rw [T.enters' hj h1 hpc rfl hedge]
    obtain ⟨x0, a0, hl⟩ : ∃ x a, line pl = (none, .ld .weak (.sp .global) 4 [x] a) := by
      have : (wtL.all fun x => match line x.1 with | (none, .ld .weak (.sp .global) 4 [_] _) => true | _ => false) = true := by decide +kernel
      have := List.all_eq_true.1 this _ hx
      dsimp only at this
      split at this
      · exact ⟨_, _, ‹_›⟩
      · cases this
    have hg := T.gave hj (k := 0) (r := x0) (by rw [show line (W.st t j).pc = _ from (congrArg line h1).trans hl]; rfl) (by decide)
    rw [show (W.st t j).pc = pl from h1] at hg
    rw [hg]
    show bump pl (W.st t (j + 1)) (W.ρ t j) (ans pl 0) = _
    simp only [bump]
    rw [ite_eq_left (by unfold ans; omega), Nat.sub_self, show line pl = _ from hl]; rfl

/-- **What a lane loads of the pool's weights** in a task for block `b`: its row's. -/
theorem weight_load (TN : Totals W (rowsOf C (rows k))) {pl c H v br b ω : Nat} (hx : (pl, c, H, v, br) ∈ wtL) (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hpc : W.pc t i = pl) (hln : ln t + c < 120) {n s : Nat} (hn : World.rnd W t i = n + 1) (hj : Job W t.1 n 1 b s) (hω : ω < 2 ^ 32)
    (HW : ∀ β < 4, W.Wrote (buf (246381312 + 4 * (240 * b + (120 * ((wp t - 8) / 4) + ln t + c)) + β)) (bits ω (8 * β) 8)) : W.ρ t (i + 1) (ans pl 0) = ω := by
  have ok := List.all_eq_true.1 wts_ok _ hx
  unfold wtOk at ok
  simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq, ble_dec] at ok
  obtain ⟨⟨⟨⟨⟨-, h96⟩, -⟩, -⟩, hl⟩, hpath⟩ := ok
  have hpi : W.Past t i := hp.mono (Nat.le_succ i)
  obtain ⟨n1, a1, a2, a3, -, -, hw8⟩ := epi_job TN hi hpi (.inl (by rw [hpc]; exact hpath))
  obtain rfl : n1 = n := by omega
  have hb : W.ρ t i 23468 = b := post_pair a2.2.1 hj.2.1 rfl
  rw [hb] at a3
  have h118 : 118 ≤ W.pc t i := by rw [hpc]; exact (by decide : ∀ x ∈ wtL, 118 ≤ x.1) _ hx
  have hN := W.nx (List.getElem?_eq_getElem hi)
  have hbf := World.buf hi.le hpi h118 hN.lt
  have h284 : W.ρ t i 284 = wp t := (fit hi.le hpi (by omega)).1.base 284 rfl
  have h64 := (buf_room W).2.1
  split at hl
  swap
  · cases hl
  rename_i x0 a0 hln0
  split at hl
  swap
  · cases hl
  rename_i z hz
  have h32 := ln_lt t
  have hrow : 240 * b + (120 * ((wp t - 8) / 4) + ln t + c) ≤ 21119 := by omega
  have hva : (W.st t i).val (env k d t) a0 = some (bufA k + (246381312 + 4 * (240 * b + (120 * ((wp t - 8) / 4) + ln t + c)))) := by
    rw [rd_ok hN.win hN.lt32 hN.on.2 (by rw [show (W.st t i).pc = pl from hpc]; exact hz), ← strip_eval, sameT_eq hl, wtT_eval (wtRow_eval h284 hw8 (ln_num hi.le) h32 hb a3 h96) hrow hbf h64]
    congr 1; omega
  exact pool_word TN hi hp hpc hln0 hva (fun β hβ => .inr (by omega)) hω HW
/-- A lane's shuffle of weights. -/
def earOk (g : Piece) (x e : Nat) : Bool := wtL.any fun y => match y with
  | (pl, c, H, v, br) => let p := if e = 0 then g.w0 else g.w1
    inside g p && together p && domOk H [(H + 1, p + 1)] && Nat.blt H p && Nat.ble c (8 * x) && Nat.ble (8 * x + 8) (c + 32) && Nat.ble x 14 &&
    match line p with | (none, .shfl .idx a q s r (.imm 31) _) => !Nat.beq a q && (match rd (bankAt p) s, rd (bankAt p) r with | some z, some z' => sameT (strip z) (.var v) && only 2 z' && (List.range 32).all (fun l => Nat.beq (z'.eval fun _ => l) (2 * (l % 4) + e + (8 * x - c))) | _, _ => false) | _ => false
theorem ears_ok : (pieces.zipIdx.all fun (g, x) => earOk g x 0 && earOk g x 1) = true := by decide +kernel

def Piece.ear (g : Piece) (e : Nat) : Nat := if e = 0 then g.w0 else g.w1

/-- **What a lane hears is the weight of its row**: of row `e` of the two that it has in piece `x` of the half. -/
theorem heard_weight (TN : Totals W (rowsOf C (rows k))) {g : Piece} {x e b ω s : Nat} (hgx : (g, x) ∈ pieces.zipIdx) (he : e < 2) (H : Here W c w l T t i) (h1 : g.ear e < W.pc t i) (h2 : W.pc t i < g.hi) (hj : Job W c T 1 b s) (hω : ω < 2 ^ 32)
    (HW : ∀ β < 4, W.Wrote (buf (246381312 + 4 * (240 * b + (120 * ((w - 8) / 4) + (8 * x + (2 * (l % 4) + e)))) + β)) (bits ω (8 * β) 8)) : W.ρ t i (ans (g.ear e) 0) = ω := by
  have hg : g ∈ pieces := List.fst_mem_of_mem_zipIdx hgx
  have ok := List.all_eq_true.1 ears_ok _ hgx
  dsimp only at ok
  rw [Bool.and_eq_true] at ok
  have ok : earOk g x e = true := by rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl <;> [exact ok.1; exact ok.2]
  unfold earOk at ok
  obtain ⟨⟨pl, c0, H0, v, br⟩, hx, ok⟩ := List.any_eq_true.1 ok
  dsimp only at ok
  rw [show (if e = 0 then g.w0 else g.w1) = g.ear e from rfl] at ok
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨hin, htog⟩, hdom⟩, hHp⟩, hc1⟩, hc2⟩, hx14⟩, hmt⟩ := ok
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
  have hq : z'.eval (W.ρ t j) = 2 * (l % 4) + e + (8 * x - c0) := by
    have := List.all_eq_true.1 hidx l (List.mem_range.2 hl32)
    rw [Nat.beq_eq] at this
    rw [only_eval honly, ln_num Hj.lt.le, Hj.lane]; exact this
  have hln : line (W.pc t j) = (none, .shfl .idx a q s0 r (.imm 31) m) := (congrArg line j2).trans hln0
  obtain ⟨n0, ⟨u, i', u1, u2, u3, u4, u5, u6, u7, u8⟩, hreg⟩ := shfl_idx Hj.lt Hj.past (H.past j j1) hln haq (by rw [j2]; exact hz) (by rw [j2]; exact hz') (by rw [hq]; omega)
  have hgv := (W.way t).gave Hj.lt (k := 0) (r := a) (by rw [show line (W.st t j).pc = _ from hln]; rfl) (by decide)
  rw [show (W.st t j).pc = g.ear e from j2, hreg, Option.getD_some] at hgv
  rw [j3 0 (by decide), hgv, u8, ← strip_eval, sameT_eq hsz]
  -- the mate, and its load
  have hm : Mate t u := ⟨u1.symm, u2.symm⟩
  have hlu : line (W.pc u i') = (none, .shfl .idx a q s0 r (.imm 31) m) := by rw [u7]; exact hln
  have hT := mate_task hm Hj.lt u4 Hj.past u5 (by rw [hln]; rfl) (by rw [hlu]; rfl) u6.symm
  have hpu : W.pc u i' = g.ear e := u7.trans j2
  have Tu := W.way u
  have okw := List.all_eq_true.1 wts_ok _ hx
  unfold wtOk at okw
  simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at okw
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hHpl, -⟩, -⟩, hown⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hpath⟩ := okw
  obtain ⟨j4, k1, k2, k3⟩ := Tu.since_dom hdom u4.le (by change within _ (W.pc u i') = true; rw [hpu]; simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega) (Tu.pc_lt u4)
  have k2 : W.pc u j4 = H0 := k2
  have k3' : ∀ m, j4 < m → m ≤ i' → H0 < W.pc u m ∧ W.pc u m ≤ g.ear e := fun m a b => by
    have := k3 m a b
    simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at this
    change H0 + 1 ≤ W.pc u m ∧ W.pc u m < g.ear e + 1 at this; omega
  have hv5 : 100000 ≤ v := (by decide : ∀ x ∈ wtL, 100000 ≤ x.2.2.2.1) _ hx
  have hvv : W.ρ u i' v = W.ρ u j4 v := Tu.hold (H := H0) (fun q hq h => by
      have := List.all_eq_true.1 hown q (List.mem_range.2 hq)
      rw [h, Bool.not_true, Bool.false_or, Nat.beq_eq] at this; exact this) hv5 k1.le u4.le fun m a b => by have := (k3' m a b).1; change W.pc u m ≠ H0; omega
  have hlu' : ln u = 2 * (l % 4) + e + (8 * x - c0) := u3.trans hq
  obtain ⟨j5, rfl, l1, l2⟩ := weight_head hx (k1.trans u4) (u5.mono k1.le) k2 (by omega)
  show W.ρ u i' v % 2 ^ 32 = ω
  rw [hvv, l2]
  have hjl : j5 < (W.runs u).length := by omega
  have hpl : W.Past u (j5 + 1) := u5.mono k1.le
  have wu : 8 ≤ wp u := epi_warp hjl (hpl.mono (Nat.le_succ _)) (by rw [l1]; exact (by decide : ∀ x ∈ wtL, 2739 ≤ x.1 ∧ x.1 < 5406) _ hx)
  have hear : g.ear e < g.hi := (inside_iff hin).2.1
  have hgh : g.hi ≤ 4852 := (by decide : ∀ g ∈ pieces, g.hi ≤ 4852) g hg
  have hT2 : tk W u i' = tk W u j5 := cntL_flat (by omega) fun m a b h => by
    have big := (by decide : ∀ q ∈ barLs 2, 4902 < q) _ h
    change 4902 < W.pc u m at big
    rcases Nat.eq_or_lt_of_le a with rfl | a
    · rw [l1] at big; omega
    · rcases Nat.eq_or_lt_of_le (show j5 + 1 ≤ m from a) with rfl | a
      · rw [k2] at big; omega
      · have := (k3' m a b.le).2; omega
  have hTT : tk W u j5 = T := hT2.symm.trans (hT.symm.trans Hj.task)
  have hrn : World.rnd W u j5 = T + 1 := by
    rw [rnd_is wu, task_no hjl.le (.inl (by rw [l1]; exact (by decide : ∀ x ∈ wtL, 2919 ≤ x.1 ∧ x.1 < 4904) _ hx))]
    exact congrArg (· + 1) hTT
  have hwu : wp u = w := u2.trans H.warp
  have hcu : u.1.val = c := (congrArg Fin.val u1).trans H.cta
  rw [weight_load TN hx hjl hpl l1 (by omega) hrn (by rw [hcu]; exact hj) hω (by rw [hwu, show 120 * ((w - 8) / 4) + ln u + c0 = 120 * ((w - 8) / 4) + (8 * x + (2 * (l % 4) + e)) by omega]; exact HW)]
  exact Nat.mod_eq_of_lt hω
end Lachesis.MegaMoe.Num
#print axioms Lachesis.MegaMoe.Num.weight_head
#print axioms Lachesis.MegaMoe.Num.heard_weight
