import Kernels.MegaMoeEightGpus.Pull

/-! # Where a warp stands among the experts

A warp's turn has a pull number. From the expert that it stands at, the warp goes on through the experts, keeping where the expert's rows start and end among all, and the blocks before them (544–571), until the number is before the end: so it is one of the expert's rows. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- The rows of the first `m` experts. -/
def cum (N : Nat → Nat) (m : Nat) : Nat := ∑ e ∈ Finset.range m, N e
theorem cum_succ (N : Nat → Nat) (e : Nat) : cum N (e + 1) = cum N e + N e := Finset.sum_range_succ ..
theorem cum_mono (N : Nat → Nat) {a b : Nat} (h : a ≤ b) : cum N a ≤ cum N b := Arith.sum_mono N h

local notation "N" => rowsFor k C

theorem World.cum_le (W : World k C) {m : Nat} (h : m ≤ 48) : cum N m ≤ 98304 := (cum_mono _ h).trans (rows_small W.set)
theorem World.off_low (W : World k C) {m : Nat} (h : m ≤ 48) : Arith.off N m ≤ 559 := (Arith.off_mono h).trans (Arith.off_le (rows_small W.set))

/-- Lane `q` of a warp at expert `e` waits for how many of its rows rank `q` sends; the others hold 0. -/
def share (k : Job) (C : Calls) (l e : Nat) : Nat := if l < 8 then C.sent k.j l k.r e else 0
/-- What the lanes that wait for a rank's count read is right. -/
def CountsRead (W : World k C) : Prop := ∀ (t : Thread k) (i : Nat), i < (W.runs t).length → W.Past t (i + 1) → W.pc t i = 588 → W.ρ t i 106400 < 48 → ln t < 8 → W.ρ t (i + 1) (ans 588 0) = 2 ^ 32 + C.sent k.j (ln t) k.r (W.ρ t i 106400)
theorem Totals.counts (T : Totals W) : CountsRead W := T.count

/-- Expert `e`, where its rows end and start among all rows, and the blocks before it. -/
structure AtE (k : Job) (C : Calls) (e en st bl : Nat) : Prop where
  lt : e < 48
  en : en = cum (rowsFor k C) (e + 1)
  st : st = cum (rowsFor k C) e
  bl : bl = Arith.off (rowsFor k C) e
/-- Or none yet. -/
def AtN (k : Job) (C : Calls) (e en st bl : Nat) : Prop := e = 4294967295 ∧ en = 0 ∧ st = 0 ∧ bl = 0 ∨ AtE k C e en st bl

/-- What holds at the heads of the scan, line 544's own numbers; of a count, if those who wait for one read it. -/
structure Come (k : Job) (C : Calls) (ok : Prop) (l : Nat) (ρ : Valuation) : Prop where
  num : ρ 105889 ≤ 98896
  start : ρ 105895 ≤ ρ 105889
  same : ρ 105893 = ρ 105890
  exp : AtN k C (ρ 105890) (ρ 105891) (ρ 105895) (ρ 105896)
  held : ρ 105890 < 48 → ρ 105892 = Arith.per (rowsFor k C (ρ 105890)) ∧ (ok → ρ 105894 = share k C l (ρ 105890))
/-- At each step of the scan. -/
structure Step (k : Job) (C : Calls) (ρ : Valuation) : Prop where
  past : ρ 106144 ≤ ρ 105889
  exp : AtN k C (ρ 106145) (ρ 106144) (ρ 106146) (ρ 106147)
/-- Where the scan ends: at an expert among whose rows the number is, -/
structure Here (k : Job) (C : Calls) (ρ : Valuation) : Prop where
  exp : AtE k C (ρ 106400) (ρ 106401) (ρ 106402) (ρ 106403)
  low : ρ 106402 ≤ ρ 105889
  high : ρ 105889 < ρ 106401
/-- or behind all. -/
def Out (k : Job) (C : Calls) (ρ : Valuation) : Prop := ρ 106400 = 48 ∧ cum (rowsFor k C) 48 ≤ ρ 105889
/-- Behind the scan the warp has its expert's numbers too. -/
structure Seated (k : Job) (C : Calls) (ok : Prop) (l : Nat) (ρ : Valuation) : Prop extends Here k C ρ where
  per : ρ 106912 = Arith.per (rowsFor k C (ρ 106400))
  count : ok → ρ 106913 = share k C l (ρ 106400)

/-- The heads behind line 591, before the next turn. -/
def turnHeads : List Nat := [591, 595, 659, 682, 710, 722, 760, 777, 6487]
/-- What holds at each head of a turn. -/
structure Scan (k : Job) (C : Calls) (ok : Prop) (l q : Nat) (ρ : Valuation) : Prop where
  come : q ∈ [544, 548, 570] → Come k C ok l ρ
  step : q = 548 → Step k C ρ
  done : q = 570 → Here k C ρ ∨ Out k C ρ
  read : q = 590 → Here k C ρ ∧ ρ 4740 = Arith.per (rowsFor k C (ρ 106400)) ∧ (ok → ρ 106656 = share k C l (ρ 106400))
  seat : q ∈ turnHeads → Seated k C ok l ρ

theorem Come.cong {ok : Prop} {l : Nat} {ρ ρ' : Valuation} (h : Come k C ok l ρ) (he : ∀ v, 105889 ≤ v → v ≤ 105896 → ρ' v = ρ v) : Come k C ok l ρ' := by
  obtain ⟨a, b, c, d, e⟩ := h
  constructor <;> simp only [he 105889 (by decide) (by decide), he 105890 (by decide) (by decide), he 105891 (by decide) (by decide), he 105892 (by decide) (by decide), he 105893 (by decide) (by decide), he 105894 (by decide) (by decide), he 105895 (by decide) (by decide), he 105896 (by decide) (by decide)] <;> assumption
theorem Here.cong {ρ ρ' : Valuation} (h : Here k C ρ) (he : ∀ v ∈ [105889, 106400, 106401, 106402, 106403], ρ' v = ρ v) : Here k C ρ' := by
  obtain ⟨a, b, c⟩ := h
  constructor <;> simp only [he 105889 (by simp), he 106400 (by simp), he 106401 (by simp), he 106402 (by simp), he 106403 (by simp)] <;> assumption
theorem Seated.cong {ok : Prop} {l : Nat} {ρ ρ' : Valuation} (h : Seated k C ok l ρ) (he : ∀ v ∈ [105889, 106400, 106401, 106402, 106403, 106912, 106913], ρ' v = ρ v) : Seated k C ok l ρ' where
  toHere := h.toHere.cong fun v hv => he v (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv ⊢; omega)
  per := by rw [he 106912 (by simp), he 106400 (by simp)]; exact h.per
  count ok := by rw [he 106913 (by simp), he 106400 (by simp)]; exact h.count ok

theorem blk_raw {n : Nat} (h : n < 4294967105) : (n + 191) % 2 ^ 32 % 2 ^ 32 * (2863311531 % 2 ^ 32) / 2 ^ 32 % 2 ^ 32 / 2 ^ 7 = Arith.blk n := by
  rw [← Arith.blk_value h, Nat.mod_mod, show 2863311531 % 2 ^ 32 = 2863311531 from rfl]
  generalize hx : (n + 191) % 2 ^ 32 = x
  have hx : x < 2 ^ 32 := by omega
  have : x * 2863311531 / 2 ^ 32 < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt this]
/-- **From an expert to the next**, as lines 549–568 have it. -/
theorem AtN.next (W : World k C) {e en st bl n : Nat} (h : AtN k C e en st bl) (h48 : (e + 1) % 2 ^ 32 < 48) (hn : n = N ((e + 1) % 2 ^ 32)) :
    AtE k C ((e + 1) % 2 ^ 32) ((n + en) % 2 ^ 32) en ((((en - st) % 2 ^ 32 + 191) % 2 ^ 32 % 2 ^ 32 * (2863311531 % 2 ^ 32) / 2 ^ 32 % 2 ^ 32 / 2 ^ 7 + bl) % 2 ^ 32) ∧ (n + en) % 2 ^ 32 = n + en := by
  have key : ∃ m, (e + 1) % 2 ^ 32 = m ∧ en = cum N m ∧ st ≤ en ∧ Arith.off N m = Arith.blk (en - st) + bl := by
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨h1, rfl, rfl, rfl⟩
    · exact ⟨0, rfl, rfl, le_rfl, rfl⟩
    · refine ⟨e + 1, by omega, rfl, cum_mono _ (Nat.le_succ e), ?_⟩
      rw [Arith.off_succ, cum_succ, Nat.add_sub_cancel_left, Nat.add_comm]
  obtain ⟨m, h1, h2, h3, h4⟩ := key
  rw [h1] at hn h48 ⊢
  have c1 := W.cum_le (show m + 1 ≤ 48 from h48)
  have c2 := W.off_low (show m ≤ 48 from h48.le)
  have c3 := cum_succ N m
  have h5 : (n + en) % 2 ^ 32 = n + en := by omega
  refine ⟨⟨h48, by omega, h2, ?_⟩, h5⟩
  rw [show (en - st) % 2 ^ 32 = en - st by omega, blk_raw (by omega)]
  omega

theorem World.sent_few (W : World k C) {s : Nat} (hs : s < 8) (e : Nat) : C.sent k.j s k.r e ≤ 12288 := W.X.sent_le k.j ⟨s, hs⟩ k.r e

namespace World
/-- A head's own number on the way from head to head, but where it is set. -/
theorem carried (W : World k C) {t : Thread k} {i p q v : Nat} (hi : i < (W.runs t).length) (hq : W.pc t (i + 1) = q) (hs : ∀ m ≤ p - headOf p, W.pc t (i - m) = p - m) (H : Nat)
    (hv : headOfVar v = some H) (hv' : 100000 ≤ v) (hH : (cutOf H).isSome) (hne : q ≠ H) : W.ρ t (i + 1) v = W.ρ t (i - (p - headOf p)) v := by
  refine (W.way t).same hv hv' (by omega) hi fun m h1 h2 h3 => ?_
  have h3 : W.pc t m = H := h3
  rcases Nat.lt_or_eq_of_le h2 with h2 | rfl
  · have h4 := hs (i - m) (by omega)
    rw [show i - (i - m) = m by omega, h3] at h4
    have := no_head (p := p) (q := p - (i - m)) (by have := headOf_le p; omega) (by omega)
    rw [← h4] at this; rw [this] at hH; cases hH
  · exact hne (hq.symm.trans h3)

/-- A thread's block and warp, in its numbers. -/
theorem who_num {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 24 ≤ W.pc t i ∧ W.pc t i < 6503) : W.ρ t i 3 = t.1.val ∧ W.ρ t i 284 = wp t := by
  refine ⟨?_, (fit hi hp h).1.base 284 rfl⟩
  rw [((W.way t).inv hi).2.2 3 (by decide)]
  change ((env k t).start.regs _).getD 0 = _
  rw [W.set.initial t]; rfl

theorem scan_preds : predT 544 = [543, 781] ∧ predT 548 = [547, 569] ∧ predT 570 = [545, 551, 569] ∧ predT 590 = [582, 589] ∧ predT 591 = [573, 590] ∧
    (∀ q ∈ turnHeads, q ≠ 591 → ∀ p ∈ predT q, headOf p ∈ turnHeads) ∧ headOf 547 = 544 ∧ headOf 545 = 544 ∧ headOf 569 = 548 ∧ headOf 551 = 548 ∧ headOf 582 = 570 ∧ headOf 589 = 570 ∧ headOf 573 = 570 ∧ headOf 590 = 590 ∧ headOf 781 = 777 := by decide +kernel
theorem scan_owns : (∀ v ∈ List.range' 105889 8, headOfVar v = some 544) ∧ (∀ v ∈ List.range' 106400 4, headOfVar v = some 570) ∧ (∀ v ∈ [106912, 106913], headOfVar v = some 591) ∧ (∀ H ∈ [544, 570, 591], (cutOf H).isSome) := by decide +kernel
theorem test545 : line 545 = (some (406, true), .bra 570) ∧ look (bankAt 545) 406 = some (.binary (.setp .lt 32 false) (.var 105889) (.var 105891)) := by decide +kernel
theorem test551 : line 551 = (some (409, true), .bra 570) ∧ look (bankAt 551) 409 = some (.binary (.setp .gt 32 false) (.binary (.add 32) (.var 106145) (.lit 1)) (.lit 47)) := by decide +kernel
theorem test569 : line 569 = (some (422, true), .bra 548) ∧ look (bankAt 569) 422 = some (.binary (.setp .ge 32 false) (.var 105889) (.binary (.add 32) (.var 4604) (.unary .mov (.var 106144)))) := by decide +kernel
theorem test571 : line 571 = (some (423, true), .bra 782) ∧ look (bankAt 571) 423 = some (.binary (.setp .gt 32 false) (.var 106400) (.lit 47)) := by decide +kernel
theorem test573 : line 573 = (some (424, true), .bra 591) ∧ look (bankAt 573) 424 = some (.binary (.setp .eq 32 false) (.var 105890) (.var 106400)) := by decide +kernel
theorem test582 : line 582 = (some (425, true), .bra 590) ∧ look (bankAt 582) 425 = some (.binary (.setp .gt 32 false) (.unary .mov (.var 2)) (.lit 7)) := by decide +kernel

theorem count_low {x n : Nat} (h : n ≤ 12288) (hx : x = 2 ^ 32 + n) : x % 2 ^ 64 % 2 ^ 32 = n := by omega
theorem first_num {w c : Nat} (hw : w < 16) (hc : c < 148) : (w + c * 2 ^ 2 % 2 ^ 32) % 2 ^ 32 = 4 * c + w := by omega

/-- **Where a warp stands, at every head of a turn.** -/
theorem scan_ok (S : Sums W) {t : Thread k} : ∀ {i}, i ≤ (W.runs t).length → W.pc t i < tlen → (cutOf (W.pc t i)).isSome → W.Past t i → Scan k C (CountsRead W) (ln t) (W.pc t i) (W.ρ t i) := by
  have T := W.way t
  intro i0 hi0 hl0 hc0
  refine T.heads (fun q i => W.Past t i → Scan k C (CountsRead W) (ln t) q (W.ρ t i)) (fun _ _ => ⟨by simp, by simp, by simp, by simp, by simp [turnHeads]⟩) (fun {i p q} hi hpr h hq hc hle hs ih hp => ?_) hi0 hl0 hc0
  have h : W.pc t i = p := h
  have hq : W.pc t (i + 1) = q := hq
  have hs : ∀ m ≤ p - headOf p, W.pc t (i - m) = p - m := hs
  have hpi := hp.mono (Nat.le_succ i)
  replace ih := ih (hp.mono (by omega))
  have hln : W.ρ t i 2 = ln t := ln_num hi.le
  have hpl : p < len := by rw [← h]; exact T.pc_lt hi
  -- a number of the last head is as it was there
  have now : ∀ v, 100000 ≤ v → W.ρ t i v = W.ρ t (i - (p - headOf p)) v := fun v hv => by
    rcases Nat.lt_or_eq_of_le (headOf_le p) with h1 | h1
    · exact (at_head W hi.le h hpl rfl h1).2 v (.inl hv)
    · rw [h1, Nat.sub_self]; rfl
  obtain ⟨own1, own2, own3, own4⟩ := scan_owns
  have k1 : q ≠ 544 → ∀ v, 105889 ≤ v → v ≤ 105896 → W.ρ t (i + 1) v = W.ρ t (i - (p - headOf p)) v := fun h1 v h2 h3 => carried W hi hq hs 544 (own1 v (by simp; omega)) (by omega) (own4 _ (by simp)) h1
  have k2 : q ≠ 570 → ∀ v, 106400 ≤ v → v ≤ 106403 → W.ρ t (i + 1) v = W.ρ t (i - (p - headOf p)) v := fun h1 v h2 h3 => carried W hi hq hs 570 (own2 v (by simp; omega)) (by omega) (own4 _ (by simp)) h1
  have k3 : q ≠ 591 → ∀ v ∈ [106912, 106913], W.ρ t (i + 1) v = W.ρ t (i - (p - headOf p)) v := fun h1 v h2 => carried W hi hq hs 591 (own3 v h2) (by simp at h2; omega) (own4 _ (by simp)) h1
  have k12 : q ≠ 544 → q ≠ 570 → ∀ v ∈ [105889, 106400, 106401, 106402, 106403], W.ρ t (i + 1) v = W.ρ t (i - (p - headOf p)) v := fun h1 h2 v hv => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | hv
    · exact k1 h1 _ (by decide) (by decide)
    · exact k2 h2 _ (by omega) (by omega)
  obtain ⟨p1, p2, p3, p4, p5, p6, q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := scan_preds
  by_cases h544 : q = 544
  · subst h544
    refine ⟨fun _ => ?_, by simp, by simp, by simp, by simp [turnHeads]⟩
    rw [p1] at hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl
    · have e1 := edge_far W hi h hq (edge_eq% 543 544) (v := 105889) (by find) (by decide)
      have e2 := edge_far W hi h hq (edge_eq% 543 544) (v := 105890) (by find) (by decide)
      have e3 := edge_far W hi h hq (edge_eq% 543 544) (v := 105891) (by find) (by decide)
      have e4 := edge_far W hi h hq (edge_eq% 543 544) (v := 105893) (by find) (by decide)
      have e5 := edge_far W hi h hq (edge_eq% 543 544) (v := 105895) (by find) (by decide)
      have e6 := edge_far W hi h hq (edge_eq% 543 544) (v := 105896) (by find) (by decide)
      obtain ⟨w1, w2⟩ := who_num hi.le hpi (by rw [h]; decide)
      simp only [Term.eval, op_mov, op_add, w1, w2, op_shl _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide)] at e1 e2 e3 e4 e5 e6
      rw [first_num (W.wp_lt t) (W.set.cta t)] at e1
      have := W.wp_lt t; have := W.set.cta t
      exact ⟨by omega, by omega, by rw [e4, e2], .inl ⟨e2, e3, e5, e6⟩, fun h => by omega⟩
    · have K := (ih.seat (by rw [q9]; simp [turnHeads]))
      have e1 := edge_far W hi h hq (edge_eq% 781 544) (v := 105889) (by find) (by decide)
      have e2 := edge_far W hi h hq (edge_eq% 781 544) (v := 105890) (by find) (by decide)
      have e3 := edge_far W hi h hq (edge_eq% 781 544) (v := 105891) (by find) (by decide)
      have e4 := edge_far W hi h hq (edge_eq% 781 544) (v := 105893) (by find) (by decide)
      have e5 := edge_far W hi h hq (edge_eq% 781 544) (v := 105895) (by find) (by decide)
      have e6 := edge_far W hi h hq (edge_eq% 781 544) (v := 105896) (by find) (by decide)
      have e7 := edge_far W hi h hq (edge_eq% 781 544) (v := 105892) (by find) (by decide)
      have e8 := edge_far W hi h hq (edge_eq% 781 544) (v := 105894) (by find) (by decide)
      simp only [Term.eval, op_mov, op_add] at e1 e2 e3 e4 e5 e6 e7 e8
      rw [now _ (by decide)] at e1 e2 e3 e4 e5 e6 e7 e8
      obtain ⟨⟨⟨a1, a2, a3, a4⟩, a5, a6⟩, a7, a8⟩ := K
      have hc := W.cum_le (show _ + 1 ≤ 48 from a1)
      rw [← a2] at hc
      refine ⟨by omega, by omega, by rw [e4, e2], .inr ?_, fun _ => ⟨by rw [e7, a7, e2], fun ok => by rw [e8, a8 ok, e2]⟩⟩
      rw [e2, e3, e5, e6]; exact ⟨a1, a2, a3, a4⟩
  by_cases h548 : q = 548
  · subst h548
    rw [p2] at hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl
    · have K := ih.come (by rw [q1]; simp)
      have e1 := edge_far W hi h hq (edge_eq% 547 548) (v := 106144) (by find) (by decide)
      have e2 := edge_far W hi h hq (edge_eq% 547 548) (v := 106145) (by find) (by decide)
      have e3 := edge_far W hi h hq (edge_eq% 547 548) (v := 106146) (by find) (by decide)
      have e4 := edge_far W hi h hq (edge_eq% 547 548) (v := 106147) (by find) (by decide)
      have hb := T.passed1 (i := i) (p := 547) (q := 545) (r := 406) (u := 570) hi.le h (by decide) (by rw [q1]; decide) (by decide) test545.1 test545.2 (by decide)
      simp only [Term.eval, op_mov, op_lt] at e1 e2 e3 e4 hb
      have hb := ite01 hb
      have K' : Come k C (CountsRead W) (ln t) (W.ρ t (i + 1)) := K.cong fun v h1 h2 => k1 (by decide) v h1 h2
      have f1 := k1 (by decide) 105889 (by decide) (by decide)
      rw [now _ (by decide)] at e1 e2 e3 e4
      rw [now _ (by decide), now 105891 (by decide)] at hb
      refine ⟨fun _ => K', fun _ => ⟨?_, by rw [e1, e2, e3, e4]; exact K.exp⟩, by simp, by simp, by simp [turnHeads]⟩
      rw [e1, f1]
      have h1 := K.num
      have h2 : W.ρ t (i - (547 - headOf 547)) 105891 ≤ 98304 := by
        rcases K.exp with ⟨-, h2, -⟩ | h2
        · rw [h2]; decide
        · rw [h2.en]; exact W.cum_le h2.lt
      omega
    · have K := ih.come (by rw [q3]; simp)
      have K2 := ih.step q3
      have e1 := edge_far W hi h hq (edge_eq% 569 548) (v := 106144) (by find) (by decide)
      have e2 := edge_far W hi h hq (edge_eq% 569 548) (v := 106145) (by find) (by decide)
      have e3 := edge_far W hi h hq (edge_eq% 569 548) (v := 106146) (by find) (by decide)
      have e4 := edge_far W hi h hq (edge_eq% 569 548) (v := 106147) (by find) (by decide)
      have hb := (took_br hi h test569.1 test569.2).1 (by rw [hq]; decide)
      have hx := T.passed1 (i := i) (p := 569) (q := 551) (r := 409) (u := 570) hi.le h (by decide) (by rw [q3]; decide) (by decide) test551.1 test551.2 (by decide)
      simp only [Term.eval, op_mov, op_add, op_gt, op_ge, op_hi, op_shr _ _ _ (show 7 ≤ 32 by decide) (show 7 < 2 ^ 32 by decide)] at e1 e2 e3 e4 hb hx
      have hb := ite10 hb
      have hx := ite01 hx
      have hn := told563 S hi hpi h (by rw [q3]; decide) (by decide) (by decide) (e := (W.ρ t i 106145 + 1) % 2 ^ 32) (by omega) rfl
      have K' : Come k C (CountsRead W) (ln t) (W.ρ t (i + 1)) := K.cong fun v h1 h2 => k1 (by decide) v h1 h2
      have f1 := k1 (by decide) 105889 (by decide) (by decide)
      have K3 := K2.exp
      rw [← now _ (by decide), ← now _ (by decide), ← now _ (by decide), ← now _ (by decide)] at K3
      obtain ⟨g1, g2⟩ := K3.next W (by omega) hn
      have hc := W.cum_le (show _ + 1 ≤ 48 from g1.lt)
      rw [← g1.en] at hc
      have h1 := K.num
      rw [← now _ (by decide)] at h1 f1
      refine ⟨fun _ => K', fun _ => ⟨?_, .inr ?_⟩, by simp, by simp, by simp [turnHeads]⟩
      · rw [e1, f1]; omega
      · rw [e1, e2, e3, e4]
        have hle : W.ρ t i 106146 ≤ W.ρ t i 106144 := by
          rcases K3 with ⟨-, h1, h2, -⟩ | h1
          · rw [h1, h2]
          · rw [h1.en, h1.st]; exact cum_mono _ (Nat.le_succ _)
        rw [op_sub _ _ _ hle]
        exact g1
  by_cases h570 : q = 570
  · subst h570
    rw [p3] at hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    have K' : Come k C (CountsRead W) (ln t) (W.ρ t (i + 1)) := (ih.come (by rcases hpr with rfl | rfl | rfl <;> simp [q2, q3, q4])).cong fun v h1 h2 => k1 (by decide) v h1 h2
    have f1 := k1 (by decide) 105889 (by decide) (by decide)
    refine ⟨fun _ => K', by simp, fun _ => ?_, by simp, by simp [turnHeads]⟩
    rcases hpr with rfl | rfl | rfl
    · have K := ih.come (by rw [q2]; simp)
      have e1 := edge_far W hi h hq (edge_eq% 545 570) (v := 106400) (by find) (by decide)
      have e2 := edge_far W hi h hq (edge_eq% 545 570) (v := 106401) (by find) (by decide)
      have e3 := edge_far W hi h hq (edge_eq% 545 570) (v := 106402) (by find) (by decide)
      have e4 := edge_far W hi h hq (edge_eq% 545 570) (v := 106403) (by find) (by decide)
      have hb := (took_br hi h test545.1 test545.2).1 (by rw [hq]; decide)
      simp only [Term.eval, op_lt] at e1 e2 e3 e4 hb
      have hb := ite10 hb
      rw [now _ (by decide)] at e1 e2 e3 e4
      rw [now _ (by decide), now 105891 (by decide)] at hb
      left
      have h1 := K.num
      rcases K.exp with ⟨-, h2, -⟩ | h2
      · rw [h2] at hb; exact absurd hb (Nat.not_lt_zero _)
      · have h3 := W.cum_le (show _ + 1 ≤ 48 from h2.lt)
        rw [← h2.en] at h3
        refine ⟨?_, ?_, ?_⟩
        · rw [e1, e2, e3, e4, K.same]; exact h2
        · rw [e3, f1]; exact K.start
        · rw [e2, f1]; omega
    · have K := ih.come (by rw [q4]; simp)
      have K2 := ih.step q4
      have e1 := edge_far W hi h hq (edge_eq% 551 570) (v := 106400) (by find) (by decide)
      have hb := (took_br hi h test551.1 test551.2).1 (by rw [hq]; decide)
      simp only [Term.eval, op_add, op_gt] at e1 hb
      have hb := ite10 hb
      rw [now _ (by decide)] at e1 hb
      right
      rcases K2.exp with ⟨h2, -⟩ | h2
      · rw [h2] at hb; exact absurd hb (by decide)
      · have h3 := h2.lt
        have h4 : W.ρ t (i - (551 - headOf 551)) 106145 = 47 := by omega
        refine ⟨by rw [e1, h4]; rfl, ?_⟩
        have h5 := h2.en
        rw [h4] at h5
        rw [f1, ← h5]; exact K2.past
    · have K := ih.come (by rw [q3]; simp)
      have K2 := ih.step q3
      have e1 := edge_far W hi h hq (edge_eq% 569 570) (v := 106400) (by find) (by decide)
      have e2 := edge_far W hi h hq (edge_eq% 569 570) (v := 106401) (by find) (by decide)
      have e3 := edge_far W hi h hq (edge_eq% 569 570) (v := 106402) (by find) (by decide)
      have e4 := edge_far W hi h hq (edge_eq% 569 570) (v := 106403) (by find) (by decide)
      have hb := (took_br hi h test569.1 test569.2).2 (by rw [hq]; decide)
      have hx := T.passed1 (i := i) (p := 569) (q := 551) (r := 409) (u := 570) hi.le h (by decide) (by rw [q3]; decide) (by decide) test551.1 test551.2 (by decide)
      simp only [Term.eval, op_mov, op_add, op_gt, op_ge, op_hi, op_shr _ _ _ (show 7 ≤ 32 by decide) (show 7 < 2 ^ 32 by decide)] at e1 e2 e3 e4 hb hx
      have hb := ite01 hb
      have hx := ite01 hx
      have hn := told563 S hi hpi h (by rw [q3]; decide) (by decide) (by decide) (e := (W.ρ t i 106145 + 1) % 2 ^ 32) (by omega) rfl
      have K3 := K2.exp
      have K4 := K2.past
      rw [← now _ (by decide), ← now _ (by decide), ← now _ (by decide), ← now _ (by decide)] at K3
      obtain ⟨g1, g2⟩ := K3.next W (by omega) hn
      have hc := W.cum_le (show _ + 1 ≤ 48 from g1.lt)
      rw [← g1.en] at hc
      have h1 := K.num
      rw [← now _ (by decide)] at h1 f1
      rw [← now _ (by decide), ← now _ (by decide)] at K4
      left
      refine ⟨?_, by rw [e3, f1]; exact K4, by rw [e2, f1]; omega⟩
      rw [e1, e2, e3, e4]
      have hle : W.ρ t i 106146 ≤ W.ρ t i 106144 := by
        rcases K3 with ⟨-, h1, h2, -⟩ | h1
        · rw [h1, h2]
        · rw [h1.en, h1.st]; exact cum_mono _ (Nat.le_succ _)
      rw [op_sub _ _ _ hle]
      exact g1
  by_cases h590 : q = 590
  · subst h590
    refine ⟨by simp, by simp, by simp, fun _ => ?_, by simp [turnHeads]⟩
    rw [p4] at hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    have here : headOf p = 570 → 571 < p → p < 590 → Here k C (W.ρ t (i - (p - headOf p))) := fun h0 h1 h2 => (ih.done h0).resolve_right fun ⟨h3, _⟩ => by
      have hx := T.passed1 (i := i) (p := p) (q := 571) (r := 423) (u := 782) hi.le h hpl (by omega) h1 test571.1 test571.2 (by rcases hpr with rfl | rfl <;> decide)
      simp only [Term.eval, op_gt] at hx
      rw [now _ (by decide), h3] at hx
      exact absurd hx (by decide)
    have go : ∀ (h1 : headOf p = 570) (h2 : 580 < p) (h3 : p < 590), Here k C (W.ρ t (i + 1)) ∧ W.ρ t (i + 1) 4740 = Arith.per (rowsFor k C (W.ρ t (i + 1) 106400)) ∧ W.ρ t (i + 1) 106400 = W.ρ t i 106400 ∧ W.ρ t i 106400 < 48 := fun h1 h2 h3 => by
      have K := here h1 (by omega) (by omega)
      have g1 := k2 (by decide) 106400 (by decide) (by decide)
      have g2 : W.ρ t i 106400 < 48 := by rw [now _ (by decide)]; exact K.exp.lt
      refine ⟨K.cong (k12 (by decide) (by decide)), ?_, by rw [g1, now _ (by decide)], g2⟩
      rw [keep_ans W hi (by decide) (.inl (by rw [h]; unfold ans; omega)), g1, ← now _ (by decide)]
      exact told580 S hi hpi h (by omega) h2 (by omega) g2
    rcases hpr with rfl | rfl
    · obtain ⟨g1, g2, g3, g4⟩ := go q5 (by decide) (by decide)
      refine ⟨g1, g2, fun _ => ?_⟩
      have e1 := edge_far W hi h hq (edge_eq% 582 590) (v := 106656) (by find) (by decide)
      have hb := (took_br hi h test582.1 test582.2).1 (by rw [hq]; decide)
      simp only [Term.eval, op_mov, op_gt, hln] at e1 hb
      have hb := ite10 hb
      rw [e1, share, ite_eq_right (by omega)]
    · obtain ⟨g1, g2, g3, g4⟩ := go q6 (by decide) (by decide)
      refine ⟨g1, g2, fun ok => ?_⟩
      have e1 := edge_far W hi h hq (edge_eq% 589 590) (v := 106656) (by find) (by decide)
      have hx := T.passed1 (i := i) (p := 589) (q := 582) (r := 425) (u := 590) hi.le h (by decide) (by rw [q6]; decide) (by decide) test582.1 test582.2 (by decide)
      simp only [Term.eval, op_mov, op_gt, hln] at e1 hx
      have hx := ite01 hx
      have hl32 := ln_lt t
      have hl : ln t < 8 := by omega
      obtain ⟨m1, m2, m3, -⟩ := T.at_ (q := 588) hi.le h (by decide) (by rw [q6]; decide) (by decide)
      have h6 : W.ρ t i 106400 = W.ρ t (i - (589 - 588)) 106400 := T.still' (q := 588) hi.le h (by decide) (by rw [q6]; decide) (by decide) (t := .var 106400) (by decide)
      have h9 := ok t (i - (589 - 588)) m3 (hpi.mono (by omega)) m2 (by rw [← h6]; exact g4) hl
      rw [show i - (589 - 588) + 1 = i by omega, ← h6] at h9
      rw [e1, g3, share, ite_eq_left hl]
      exact count_low (W.sent_few hl _) h9
  by_cases h591 : q = 591
  · subst h591
    refine ⟨by simp, by simp, by simp, by simp, fun _ => ?_⟩
    rw [p5] at hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl
    · have K := ih.come (by rw [q7]; simp)
      have hx := T.passed1 (i := i) (p := 573) (q := 571) (r := 423) (u := 782) hi.le h (by decide) (by rw [q7]; decide) (by decide) test571.1 test571.2 (by decide)
      have hb := (took_br hi h test573.1 test573.2).1 (by rw [hq]; decide)
      have e1 := edge_far W hi h hq (edge_eq% 573 591) (v := 106912) (by find) (by decide)
      have e2 := edge_far W hi h hq (edge_eq% 573 591) (v := 106913) (by find) (by decide)
      simp only [Term.eval, op_gt, op_eq] at e1 e2 hx hb
      have hb := ite10 hb
      have hx := ite01 hx
      rw [now _ (by decide)] at e1 e2 hx
      rw [now _ (by decide), now 106400 (by decide)] at hb
      have H := (ih.done q7).resolve_right fun ⟨h3, _⟩ => by rw [h3] at hx; exact hx (by decide)
      have h48 := H.exp.lt
      have he : W.ρ t (i - (573 - headOf 573)) 105890 = W.ρ t (i - (573 - headOf 573)) 106400 := by
        rcases K.exp with ⟨h1, -⟩ | h1
        · rw [h1] at hb; omega
        · have := h1.lt; omega
      obtain ⟨h1, h2⟩ := K.held (by rw [he]; exact h48)
      have g1 := k2 (by decide) 106400 (by decide) (by decide)
      exact ⟨H.cong (k12 (by decide) (by decide)), by rw [e1, g1, h1, he], fun ok => by rw [e2, g1, h2 ok, he]⟩
    · obtain ⟨H, h1, h2⟩ := ih.read q8
      have e1 := edge_far W hi h hq (edge_eq% 590 591) (v := 106912) (by find) (by decide)
      have e2 := edge_far W hi h hq (edge_eq% 590 591) (v := 106913) (by find) (by decide)
      simp only [Term.eval] at e1 e2
      rw [now _ (by decide)] at e2
      have g1 := k2 (by decide) 106400 (by decide) (by decide)
      have g2 : W.ρ t i 4740 = W.ρ t (i - (590 - headOf 590)) 4740 := by rw [q8]; rfl
      exact ⟨H.cong (k12 (by decide) (by decide)), by rw [e1, g1, g2, h1], fun ok => by rw [e2, g1, h2 ok]⟩
  refine ⟨fun h => ?_, fun h => absurd h h548, fun h => absurd h h570, fun h => absurd h h590, fun hq' => (ih.seat (p6 q hq' h591 p hpr)).cong fun v hv => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with h1 | h1 | h1 | h1 | h1 | h1
    · exact k1 h544 v (by omega) (by omega)
    all_goals first | exact k2 h570 v (by omega) (by omega) | exact k3 h591 v (by simp; omega)
end World
end Lachesis.MegaMoeEightGpus
