import Kernels.MegaMoeEightGpus.Places2
import Kernels.MegaMoeEightGpus.ToldB

/-! # Which rank and which of its rows a warp's turn falls to

The lanes 0 to 7 of a warp have how many rows each rank sends to the expert (`CountsRead`). By sums over the warp they go through levels_hold of equal height (595–616, 6487–6491), just as `Arith.seek` does; where that ends, the lanes know rank and row, `Arith.seat`, and wait for its word in the rank's list (623). -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Arith

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

local notation "Nr" => rowsFor k C

/-! ## What the lanes' sums are -/

/-- What lane `l` has of the ranks' numbers `d`. -/
def lane8 (d : Fin 8 → Nat) (l : Nat) : Nat := if h : l < 8 then d ⟨l, h⟩ else 0
theorem few_fold : ∀ v : Fin 8 → Bool, ((List.finRange 32).map fun l : Fin 32 => if h : l.val < 8 then (if v ⟨l.val, h⟩ then 1 else 0) else 0).foldl (fun a y => AluOp.apply (.add 32) [a, y]) 0 = (Finset.univ.filter fun q => v q = true).card := by decide +kernel
theorem min_fold : ∀ (l : List Nat) (a : Nat), a < 2 ^ 32 → (∀ y ∈ l, y < 2 ^ 32) → ∀ z, z ≤ l.foldl (fun a y => AluOp.apply (.min 32 false) [a, y]) a ↔ z ≤ a ∧ ∀ y ∈ l, z ≤ y
  | [], a, _, _, z => by simp
  | y :: l, a, ha, hl, z => by
    have hy := hl y (by simp)
    rw [List.foldl_cons, op_min, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hy, min_fold l _ (by omega) (fun y hy => hl y (List.mem_cons_of_mem _ hy)), List.forall_mem_cons, Nat.le_min, and_assoc]
theorem low_fold {d : Fin 8 → Nat} (hd : ∀ q, d q < 2 ^ 32) : ((List.finRange 32).map fun l : Fin 32 => if lane8 d l.val = 0 then 4294967295 else lane8 d l.val).foldl (fun a y => AluOp.apply (.min 32 false) [a, y]) 4294967295 = Arith.low d := by
  have hs : ∀ y ∈ (List.finRange 32).map fun l : Fin 32 => if lane8 d l.val = 0 then 4294967295 else lane8 d l.val, y < 2 ^ 32 := fun y hy => by
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hy
    unfold lane8; split_ifs <;> first | decide | exact hd _
  have key : ∀ z, z ≤ ((List.finRange 32).map fun l : Fin 32 => if lane8 d l.val = 0 then 4294967295 else lane8 d l.val).foldl (fun a y => AluOp.apply (.min 32 false) [a, y]) 4294967295 ↔ z ≤ Arith.low d := fun z => by
    have hlow : z ≤ Arith.low d ↔ ∀ q, z ≤ if d q = 0 then 4294967295 else d q := ⟨fun h q => h.trans (Finset.inf'_le (fun q => if d q = 0 then 4294967295 else d q) (Finset.mem_univ q)), fun h => Finset.le_inf' _ _ fun q _ => h q⟩
    rw [min_fold _ _ (by decide) hs, hlow]
    constructor
    · rintro ⟨-, h⟩ q
      have := h _ (List.mem_map.2 ⟨⟨q.val, by omega⟩, List.mem_finRange _, rfl⟩)
      simpa [lane8] using this
    · intro h
      have h0 := h 0
      have hz : z ≤ 4294967295 := by have := hd 0; split_ifs at h0 <;> omega
      refine ⟨hz, fun y hy => ?_⟩
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hy
      by_cases hl : l.val < 8
      · have := h ⟨l.val, hl⟩; simpa [lane8, hl] using this
      · simpa [lane8, hl] using hz
  exact Nat.le_antisymm ((key _).1 le_rfl) ((key _).2 le_rfl)
/-- The bits of the ranks that have rows left. -/
def bitsOf (d : Fin 8 → Nat) : Nat := ∑ q, if d q ≠ 0 then 2 ^ q.val else 0

theorem redux_lanes {o : AluOp} {e : Nat} {ins : Offers} {g : Fin 32 → Nat} (h : ∀ q, (ins q).map (·.arg) = some (g q)) : reduxOf o e ins = ((List.finRange 32).map g).foldl (fun a y => o.apply [a, y]) e := by
  unfold reduxOf
  rw [show (fun k => (ins k).map (·.arg)) = some ∘ g from funext h, List.filterMap_eq_map]
/-- While the search is on, the fewest rows left are some rank's. -/
theorem level_low {c : Fin 8 → Nat} {p : Nat} (hc : ∀ q, c q ≤ 12288) (h : p < ∑ q, c q) (n : Nat) : ∃ r, (seek c p n).left r ≠ 0 ∧ Arith.low (seek c p n).left = (seek c p n).left r := by
  have A := seek_of c p n
  have h0 := A.less h
  obtain ⟨r, -, hr⟩ : ∃ r ∈ Finset.univ, (seek c p n).left r ≠ 0 := by by_contra h1; push Not at h1; rw [Finset.sum_eq_zero h1] at h0; omega
  exact low_is (fun q => by have := A.left q; have := hc q; omega) hr

/-! ## The lines -/

theorem line600a : line 600 = (none, .redux (.add 32) 0 449 (.reg 447) (.reg 448)) := by decide +kernel
theorem line600b : rd (bankAt 600) (.reg 447) = some (.ternary .selp (.lit 1) (.lit 0) (.binary (.setp .ne 32 false) (.var 107169) (.lit 0))) := by decide +kernel
theorem line601a : line 601 = (none, .redux (.min 32 false) 4294967295 450 (.reg 445) (.reg 448)) := by decide +kernel
theorem line601b : rd (bankAt 601) (.reg 445) = some (.ternary .selp (.lit 4294967295) (.var 107169) (.binary (.setp .eq 32 false) (.var 107169) (.lit 0))) := by decide +kernel
theorem line610a : line 610 = (none, .vote .ballot 458 (.reg 453) false (.reg 457)) := by decide +kernel
theorem line610b : rd (bankAt 610) (.reg 453) = some (.binary (.setp .ne 32 false) (.var 107169) (.lit 0)) := by decide +kernel
theorem level604 : line 604 = (some (452, true), .bra 6487) ∧ look (bankAt 604) 452 = some (.binary (.setp .ge 32 false) (.var 107170) (.binary (.mulLo 32) (.var 4908) (.var 4900))) := by decide +kernel
theorem line606a : line 606 = (none, .alu (.div 32 false) 454 [.reg 443, .reg 449]) := by decide +kernel
theorem line606b : rd (bankAt 606) (.reg 443) = some (.var 107170) ∧ rd (bankAt 606) (.reg 449) = some (.var 4900) := by decide +kernel
theorem line614a : line 614 = (none, .alu .fns 462 [.reg 458, .imm 0, .reg 461]) := by decide +kernel
def leftOverT : Term := .binary (.sub 32) (.var 107170) (.binary (.mulLo 32) (.var 4948) (.var 4900))
theorem line614b : rd (bankAt 614) (.reg 458) = some (.var 4980) ∧ rd (bankAt 614) (.reg 461) = some (.binary (.add 32) leftOverT (.lit 1)) := by decide +kernel
/-- The rank, and the word that a lane waits for. -/
def seatT : Term := .ternary .selp (.var 5012) (.lit 0) (.binary (.setp .lt 32 false) leftOverT (.unary (.popc 32) (.var 4980)))
def addrT : Term := .disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.ternary (.madLo 32) (.binary (.add 32) (.binary (.shl 32) (.var 106400) (.lit 3)) seatT) (.lit 17280) (.binary (.add 32) (.var 4948) (.var 107168))) (.lit 4))) (.lit 21140224)) 64 0
theorem wait623 : gtaps (line 623).2 = [(.disp 470 64 0, 4)] ∧ rd (bankAt 623) (.disp 470 64 0) = some addrT := by decide +kernel
theorem level_heads : predT 595 = [594, 6491] ∧ predT 6487 = [604] ∧ headOf 594 = 591 ∧ headOf 6491 = 6487 ∧ (∀ q ∈ List.range' 595 40, headOf q = 595) ∧ domOk 595 [(596, 778), (6487, 6492)] = true ∧ domOk 6487 [(6488, 6492)] = true ∧ (cutOf 595).isSome = true ∧ (cutOf 6487).isSome = true := by decide +kernel
theorem level_shared : (∀ v ∈ [105889, 106400, 106402, 107168], sharedVar v = true) ∧ ∀ q ∈ [600, 601, 610], (line q).2.mask.isSome = true := by decide +kernel
theorem level_fns {a b n : Nat} (hb : b < 9) (h : AluOp.gives .fns [a, 0, b] n = true) : n = AluOp.apply .fns [a, 0, b] := by
  have e1 : AluOp.fns.unspec [a, 0, b] = none := by
    unfold AluOp.unspec
    show (if 32 ≤ 0 % 2 ^ 32 then some fun _ => false else if b % 2 ^ 32 = 2 ^ 31 then some (decide <| · < 2 ^ 32) else none) = (none : Option (Nat → Bool))
    rw [ite_eq_right (by decide), ite_eq_right (by omega)]
  unfold AluOp.gives at h
  rw [e1] at h; exact beq_iff_eq.1 h

/-- The expert's rows, rank by rank, and the row of the turn. -/
def sentTo (k : Job) (C : Calls) (ρ : Valuation) (q : Fin 8) : Nat := C.sent k.j q k.r (ρ 106400)
/-- After `n` rounds of the search. -/
structure Lev (k : Job) (C : Calls) (l : Nat) (ρ : Valuation) (n : Nat) : Prop where
  past : ρ 107168 = (seek (sentTo k C ρ) (ρ 105889 - ρ 106402) n).past
  num : ρ 107170 = (seek (sentTo k C ρ) (ρ 105889 - ρ 106402) n).num
  left : ρ 107169 = lane8 (seek (sentTo k C ρ) (ρ 105889 - ρ 106402) n).left l

namespace World
theorem sent_all (W : World k C) (ρ : Valuation) (q : Fin 8) : sentTo k C ρ q ≤ 12288 := W.sent_few q.isLt _
theorem Lev.left_low (W : World k C) {ρ : Valuation} {n : Nat} (q : Fin 8) : (seek (sentTo k C ρ) (ρ 105889 - ρ 106402) n).left q ≤ 12288 := by
  have h1 := (seek_of (sentTo k C ρ) (ρ 105889 - ρ 106402) n).left q
  have := W.sent_all ρ q; omega
/-- The row is one of the expert's. -/
theorem level_row {ρ : Valuation} (H : Here k C ρ) : ρ 105889 - ρ 106402 < ∑ q, sentTo k C ρ q := by
  have h1 := cum_succ Nr (ρ 106400)
  have h2 : ∑ q, sentTo k C ρ q = Nr (ρ 106400) := rfl
  have := H.exp.en; have := H.exp.st; have := H.low; have := H.high; omega

/-- **What the warp's sums are**, from what its lanes have at the same meeting. -/
theorem level_sums (S : Sums W) {t : Thread k} {i p n : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) (h1 : 601 < p) (h2 : p < 635) (L : Lev k C (ln t) (W.ρ t i) n)
    (IH : ∀ (u : Thread k) (i' : Nat), (W.st u i').meets < (W.st t i).meets → i' < (W.runs u).length → W.Past u i' → W.pc u i' ∈ [600, 601, 610] → ∃ n', Lev k C (ln u) (W.ρ u i') n') :
    let x := seek (sentTo k C (W.ρ t i)) (W.ρ t i 105889 - W.ρ t i 106402) n
    W.ρ t i 4900 = Arith.few x.left ∧ W.ρ t i 4908 = Arith.low x.left ∧ (610 < p → W.ρ t i 4980 = bitsOf x.left) := by
  have T := W.way t
  intro x
  have hh : headOf p = 595 := level_heads.2.2.2.2.1 p (by rw [List.mem_range'_1]; omega)
  have hl : p < len := by unfold len; omega
  have hx := seek_of (sentTo k C (W.ρ t i)) (W.ρ t i 105889 - W.ρ t i 106402) n
  have low32 : ∀ q, x.left q < 2 ^ 32 := fun q => by have := Lev.left_low W (ρ := W.ρ t i) (n := n) q; show (seek _ _ n).left q < _; omega
  -- a lane's number at such a line, by the lane
  have mate : ∀ {q tm}, q ∈ [600, 601, 610] → q < p → ∀ {r m : Nat}, Says W t (i - (p - q)) r tm m → ∃ ρu : Valuation, m = tm.eval ρu ∧ ρu 107169 = lane8 x.left r := fun {q tm} hq hqp {r m} hsay => by
    have hq' : 595 ≤ q ∧ q < 624 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    have hmk := level_shared.2 q hq
    obtain ⟨m1, m2, m3, m4⟩ := T.at_ (q := q) hi.le hpc hl (hh.trans_le hq'.1) hqp
    have m2 : W.pc t (i - (p - q)) = q := m2
    obtain ⟨u, i', c1, c2, c3, c4, c5, c6, c7, c8⟩ := hsay
    have hmt := meets_next m3 (hp.mono (by omega)) (by rw [m2]; exact hmk)
    have hmo := T.mono T.code T.small (i := i - (p - q) + 1) (j := i) (by omega) hi.le
    obtain ⟨n', L'⟩ := IH u i' (by omega) c4 c5 (by rw [c7, m2]; exact hq)
    have same : ∀ v ∈ [105889, 106400, 106402, 107168], W.ρ u i' v = W.ρ t i v := fun v hv => by
      have d1 := same_at c1 c2 m3 c4 (hp.mono (by omega)) c5 c7 (by rw [m2]; exact hmk) c6 (level_shared.1 v hv)
      have d2 := (at_head W hi.le hpc hl hh (by omega)).2 v (.inl (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; omega))
      have d3 : W.ρ t (i - (p - q)) v = W.ρ t (i - (p - 595)) v := by
        rcases Nat.lt_or_eq_of_le hq'.1 with h | h
        · have := (at_head W m3.le m2 (by omega) (level_heads.2.2.2.2.1 q (by rw [List.mem_range'_1]; omega)) h).2 v (.inl (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; omega))
          rw [this, show i - (p - q) - (q - 595) = i - (p - 595) by omega]
        · rw [h]
      rw [← d1, d3, ← d2]
    refine ⟨W.ρ u i', c8, ?_⟩
    have hs : sentTo k C (W.ρ u i') = sentTo k C (W.ρ t i) := by unfold sentTo; rw [same 106400 (by simp)]
    have h1 := L'.past; have h2 := L'.left
    rw [hs, same 105889 (by simp), same 106402 (by simp)] at h1 h2
    rw [same 107168 (by simp), L.past] at h1
    have h3 : (seek (sentTo k C (W.ρ t i)) (W.ρ t i 105889 - W.ρ t i 106402) n').left = x.left := by
      funext q
      rw [(seek_of (sentTo k C (W.ρ t i)) (W.ρ t i 105889 - W.ρ t i 106402) n').left q, ← h1]; exact (hx.left q).symm
    rw [h2, h3, c3]
  have lowl : ∀ l, lane8 x.left l < 2 ^ 32 := fun l => by unfold lane8; split; exacts [low32 _, by decide]
  refine ⟨?_, ?_, fun h610 => ?_⟩
  · obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi hpc (q := 600) (by omega) (by omega)
    obtain ⟨ins, g1, g2⟩ := sum_all m1 (hp.mono m2.le) (hp _ m2) (by rw [m3]; exact line600a) (by rw [m3]; exact line600b)
    rw [show (4900 : Nat) = ans 600 0 from rfl, m4 0 (by decide), line600a]
    change ((W.st t (i - (p - 600) + 1)).regs 449).getD 0 = _
    rw [g1, Option.getD_some, redux_lanes (g := fun l : Fin 32 => if h : l.val < 8 then (if decide (x.left ⟨l.val, h⟩ ≠ 0) = true then 1 else 0) else 0) fun q => ?_]
    · refine (few_fold fun q => decide (x.left q ≠ 0)).trans ?_
      unfold Arith.few; simp only [decide_eq_true_eq]
    obtain ⟨m, hsay, g3⟩ := g2 q
    obtain ⟨ρu, e1, e2⟩ := mate (by simp) (by omega) hsay
    have h9 := lowl q.val
    rw [g3, e1]
    simp only [Term.eval, e2, op_ne, op_sel]
    unfold lane8 at h9 ⊢
    by_cases hq : q.val < 8
    · simp only [hq, dite_true] at h9 ⊢
      by_cases h0 : x.left ⟨q.val, hq⟩ = 0
      · simp [h0]
      · rw [ite_eq_left (show x.left ⟨q.val, hq⟩ % 2 ^ 32 ≠ 0 % 2 ^ 32 by omega)]; simp [h0]
    · simp [hq]
  · obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi hpc (q := 601) (by omega) (by omega)
    obtain ⟨ins, g1, g2⟩ := sum_all m1 (hp.mono m2.le) (hp _ m2) (by rw [m3]; exact line601a) (by rw [m3]; exact line601b)
    rw [show (4908 : Nat) = ans 601 0 from rfl, m4 0 (by decide), line601a]
    change ((W.st t (i - (p - 601) + 1)).regs 450).getD 0 = _
    rw [g1, Option.getD_some, redux_lanes (g := fun l : Fin 32 => if lane8 x.left l.val = 0 then 4294967295 else lane8 x.left l.val) fun q => ?_, low_fold low32]
    obtain ⟨m, hsay, g3⟩ := g2 q
    obtain ⟨ρu, e1, e2⟩ := mate (by simp) (by omega) hsay
    have h9 := lowl q.val
    rw [g3, e1]
    simp only [Term.eval, e2, op_eq, op_sel]
    generalize lane8 x.left q.val = z at h9 ⊢
    by_cases h0 : z = 0
    · simp [h0]
    · rw [ite_eq_right (show ¬z % 2 ^ 32 = 0 % 2 ^ 32 by omega), ite_eq_left rfl, ite_eq_right h0, Nat.mod_eq_of_lt h9]
  · obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi hpc (q := 610) (by omega) (by omega)
    obtain ⟨ins, g1, g2⟩ := vote_all m1 (hp.mono m2.le) (hp _ m2) (by rw [m3]; exact line610a) (by rw [m3]; exact line610b)
    rw [show (4980 : Nat) = ans 610 0 from rfl, m4 0 (by decide), line610a]
    change ((W.st t (i - (p - 610) + 1)).regs 458).getD 0 = _
    rw [g1, Option.getD_some]
    have h3 : (fun q : Fin 32 => (ins q).any (·.arg != 0)) = fun l : Fin 32 => if h : l.val < 8 then decide (x.left ⟨l.val, h⟩ ≠ 0) else false := by
      funext q
      obtain ⟨m, hsay, g3⟩ := g2 q
      obtain ⟨ρu, e1, e2⟩ := mate (by simp) (by omega) hsay
      have h9 := lowl q.val
      rw [g3, e1]
      simp only [Term.eval, e2, op_ne]
      unfold lane8 at h9 ⊢
      by_cases hq : q.val < 8
      · simp only [hq, dite_true] at h9 ⊢
        by_cases h0 : x.left ⟨q.val, hq⟩ = 0
        · simp [h0]
        · rw [ite_eq_left (show x.left ⟨q.val, hq⟩ % 2 ^ 32 ≠ 0 % 2 ^ 32 by omega)]; simp [h0]
      · simp [hq]
    unfold voteOf
    simp only [h3]
    rw [ballot_eight (fun q => decide (x.left q ≠ 0))]
    unfold bitsOf
    simp only [decide_eq_true_eq]

/-- **The search as the lanes make it.** -/
theorem levels_hold (S : Sums W) (T : CountsRead W) : ∀ (m : Nat) (t : Thread k) (i : Nat), (W.st t i).meets ≤ m → i < (W.runs t).length → W.Past t i → 595 ≤ W.pc t i ∧ W.pc t i < 635 ∨ 6487 ≤ W.pc t i ∧ W.pc t i < 6492 →
    ∃ n, Lev k C (ln t) (W.ρ t i) n ∧ (6487 ≤ W.pc t i → ¬(seek (sentTo k C (W.ρ t i)) (W.ρ t i 105889 - W.ρ t i 106402) n).Here) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro t i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hm hi hp hr
  have T' := W.way t
  have IH : ∀ {i0}, i0 ≤ i → ∀ (u : Thread k) (i' : Nat), (W.st u i').meets < (W.st t i0).meets → i' < (W.runs u).length → W.Past u i' → W.pc u i' ∈ [600, 601, 610] → ∃ n', Lev k C (ln u) (W.ρ u i') n' := fun {i0} h0 u i' h1 h2 h3 h4 => by
    have hmo := T'.mono T'.code T'.small (i := i0) (j := i) h0 hi.le
    obtain ⟨n', h, -⟩ := ihm _ (h1.trans_le (hmo.trans hm)) u i' le_rfl h2 h3 (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h4; omega)
    exact ⟨n', h⟩
  have same : ∀ {j j'}, j ≤ j' → j' ≤ i → (∀ q, j < q → q ≤ j' → W.pc t q ≠ 595 ∧ W.pc t q ≠ 544 ∧ W.pc t q ≠ 570) → ∀ v ∈ [105889, 106400, 106402, 107168, 107169, 107170], W.ρ t j' v = W.ρ t j v := fun {j j'} h1 h2 h3 v hv => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact T'.same (H := 544) rfl (by decide) h1 (by omega) fun q q1 q2 => (h3 q q1 q2).2.1
    · exact T'.same (H := 570) rfl (by decide) h1 (by omega) fun q q1 q2 => (h3 q q1 q2).2.2
    · exact T'.same (H := 570) rfl (by decide) h1 (by omega) fun q q1 q2 => (h3 q q1 q2).2.2
    all_goals exact T'.same (H := 595) rfl (by decide) h1 (by omega) fun q q1 q2 => (h3 q q1 q2).1
  have move : ∀ {ρ ρ' : Valuation} {n}, (∀ v ∈ [105889, 106400, 106402, 107168, 107169, 107170], ρ' v = ρ v) → Lev k C (ln t) ρ n → Lev k C (ln t) ρ' n ∧ (seek (sentTo k C ρ') (ρ' 105889 - ρ' 106402) n) = seek (sentTo k C ρ) (ρ 105889 - ρ 106402) n := fun {ρ ρ' n} hv L => by
    have hs : sentTo k C ρ' = sentTo k C ρ := by unfold sentTo; rw [hv 106400 (by simp)]
    have e : (seek (sentTo k C ρ') (ρ' 105889 - ρ' 106402) n) = seek (sentTo k C ρ) (ρ 105889 - ρ 106402) n := by rw [hs, hv 105889 (by simp), hv 106402 (by simp)]
    exact ⟨⟨by rw [e, hv 107168 (by simp)]; exact L.past, by rw [e, hv 107170 (by simp)]; exact L.num, by rw [e, hv 107169 (by simp)]; exact L.left⟩, e⟩
  -- out of line 604, one round on
  have at604 : ∀ {j}, j + 1 ≤ i → W.pc t j = 604 → W.pc t (j + 1) = 6487 → ∃ n, Lev k C (ln t) (W.ρ t j) n ∧ ¬(seek (sentTo k C (W.ρ t j)) (W.ρ t j 105889 - W.ρ t j 106402) n).Here ∧
      W.ρ t j 4900 = Arith.few (seek (sentTo k C (W.ρ t j)) (W.ρ t j 105889 - W.ρ t j 106402) n).left ∧ W.ρ t j 4908 = Arith.low (seek (sentTo k C (W.ρ t j)) (W.ρ t j 105889 - W.ρ t j 106402) n).left := fun {j} hj h1 h2 => by
    have hjl : j < (W.runs t).length := by omega
    have hmo := T'.mono T'.code T'.small (i := j) (j := i) (by omega) hi.le
    obtain ⟨n, L, -⟩ := ih j (by omega) (by omega) hjl (hp.mono (by omega)) (.inl (by omega))
    obtain ⟨s1, s2, -⟩ := level_sums S hjl (hp.mono (by omega)) h1 (by decide) (by decide) L (IH (by omega))
    refine ⟨n, L, fun hH => ?_, s1, s2⟩
    have hb := (took_br hjl h1 level604.1 level604.2).1 (by rw [h2]; decide)
    simp only [Term.eval, op_ge, op_mul] at hb
    have hb := ite10 hb
    have H := (seated S hjl.le (hp.mono (by omega)) (.inl (by omega))).toHere
    have hm := low_mul (c := sentTo k C (W.ρ t j)) (W.sent_all _) (level_row H) n
    rw [s1, s2, L.num] at hb
    unfold Seek.Here at hH
    omega
  -- at the head
  have head : ∀ j ≤ i, W.pc t j = 595 → ∃ n, Lev k C (ln t) (W.ρ t j) n := fun j hji hK => by
    obtain ⟨m', rfl⟩ := before_head hK (by decide)
    have hm' : m' < (W.runs t).length := by omega
    have hpr := came_from W hm' hK (by decide) (by decide) level_heads.2.2.2.2.2.2.2.1
    rw [level_heads.1] at hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with h | h
    · have K := seated S hm'.le (hp.mono (by omega)) (.inl (by omega))
      have kk := fun v hv => W.carried (v := v) hm' hK (p := 594) (fun q hq => by rw [show 594 - headOf 594 = 3 by rw [level_heads.2.2.1]] at hq; exact (T'.stretch hm'.le h (by decide)).2 q (by rw [level_heads.2.2.1]; omega)) hv
      have e1 : W.ρ t (m' + 1) 107168 = 0 := edge_far W hm' h hK (edge_eq% 594 595) (by find) (by decide)
      have e2 := edge_far W hm' h hK (edge_eq% 594 595) (v := 107169) (by find) (by decide)
      have e3 := edge_far W hm' h hK (edge_eq% 594 595) (v := 107170) (by find) (by decide)
      simp only [Term.eval, op_mov] at e2 e3
      have same1 : ∀ v ∈ [105889, 106400, 106402], W.ρ t (m' + 1) v = W.ρ t m' v := fun v hv => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact T'.same (H := 544) rfl (by decide) (Nat.le_succ _) (by omega) fun q q1 q2 q3 => by obtain rfl : q = m' + 1 := by omega
                                                                                                   rw [show (W.st t (m' + 1)).pc = 595 from hK] at q3; cases q3
        · exact T'.same (H := 570) rfl (by decide) (Nat.le_succ _) (by omega) fun q q1 q2 q3 => by obtain rfl : q = m' + 1 := by omega
                                                                                                   rw [show (W.st t (m' + 1)).pc = 595 from hK] at q3; cases q3
        · exact T'.same (H := 570) rfl (by decide) (Nat.le_succ _) (by omega) fun q q1 q2 q3 => by obtain rfl : q = m' + 1 := by omega
                                                                                                   rw [show (W.st t (m' + 1)).pc = 595 from hK] at q3; cases q3
      refine ⟨0, e1, ?_, ?_⟩
      · rw [e3, op_sub _ _ _ K.low, same1 105889 (by simp), same1 106402 (by simp)]
        exact Nat.mod_eq_of_lt (by have := K.high; have := K.exp.en; have := W.cum_le (show _ + 1 ≤ 48 from K.exp.lt); omega)
      · rw [e2, K.count T]
        show share k C (ln t) _ = lane8 (sentTo k C (W.ρ t (m' + 1))) (ln t)
        unfold share lane8 sentTo; rw [same1 106400 (by simp)]
        by_cases h8 : ln t < 8 <;> simp [h8]
    · obtain ⟨g1, g2⟩ := at_head W hm'.le h (by decide) level_heads.2.2.2.1 (by decide)
      rw [show m' - (6491 - 6487) = m' - 4 by omega] at g1 g2
      obtain ⟨j, hj⟩ := before_head g1 (by decide)
      rw [hj] at g1 g2
      have h604 := came_from W (by omega) g1 (by decide) (by decide) level_heads.2.2.2.2.2.2.2.2
      rw [level_heads.2.1, List.mem_singleton] at h604
      obtain ⟨n, L, hn, s1, s2⟩ := at604 (by omega) h604 g1
      have pcs : ∀ q, j < q → q ≤ m' → 6487 ≤ W.pc t q := fun q q1 q2 => by
        have := (T'.stretch hm'.le h (by decide)).2 (m' - q) (by rw [level_heads.2.2.2.1]; omega)
        rw [show m' - (m' - q) = q by omega] at this
        change W.pc t q = _ at this; omega
      have same2 := same (j := j) (j' := m') (by omega) (by omega) fun q q1 q2 => by have := pcs q q1 q2; omega
      have a1 : W.ρ t m' 4900 = W.ρ t j 4900 := T'.hold_ans (K := 600) (k := 0) (by decide) (by decide) (by omega) hm'.le fun q q1 q2 q3 => by
        rcases Nat.lt_or_eq_of_le q1 with q1 | rfl
        · have := pcs q q1 q2.le; change W.pc t q = 600 at q3; omega
        · rw [show (W.st t j).pc = 604 from h604] at q3; cases q3
      have a2 : W.ρ t m' 4908 = W.ρ t j 4908 := T'.hold_ans (K := 601) (k := 0) (by decide) (by decide) (by omega) hm'.le fun q q1 q2 q3 => by
        rcases Nat.lt_or_eq_of_le q1 with q1 | rfl
        · have := pcs q q1 q2.le; change W.pc t q = 601 at q3; omega
        · rw [show (W.st t j).pc = 604 from h604] at q3; cases q3
      have e1 := edge_far W hm' h hK (edge_eq% 6491 595) (v := 107168) (by find) (by decide)
      have e2 := edge_far W hm' h hK (edge_eq% 6491 595) (v := 107169) (by find) (by decide)
      have e3 := edge_far W hm' h hK (edge_eq% 6491 595) (v := 107170) (by find) (by decide)
      simp only [Term.eval, op_add, op_mul, op_max, a1, a2, same2 107168 (by simp), same2 107169 (by simp), same2 107170 (by simp)] at e1 e2 e3
      have same3 : ∀ v ∈ [105889, 106400, 106402], W.ρ t (m' + 1) v = W.ρ t j v := fun v hv => by
        rw [← same2 v (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv ⊢; omega)]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact T'.same (H := 544) rfl (by decide) (Nat.le_succ _) (by omega) fun q q1 q2 q3 => by obtain rfl : q = m' + 1 := by omega
                                                                                                   rw [show (W.st t (m' + 1)).pc = 595 from hK] at q3; cases q3
        · exact T'.same (H := 570) rfl (by decide) (Nat.le_succ _) (by omega) fun q q1 q2 q3 => by obtain rfl : q = m' + 1 := by omega
                                                                                                   rw [show (W.st t (m' + 1)).pc = 595 from hK] at q3; cases q3
        · exact T'.same (H := 570) rfl (by decide) (Nat.le_succ _) (by omega) fun q q1 q2 q3 => by obtain rfl : q = m' + 1 := by omega
                                                                                                   rw [show (W.st t (m' + 1)).pc = 595 from hK] at q3; cases q3
      have hs : sentTo k C (W.ρ t (m' + 1)) = sentTo k C (W.ρ t j) := by unfold sentTo; rw [same3 106400 (by simp)]
      have H := (seated S (t := t) (i := j) (by omega) (hp.mono (by omega)) (.inl (by omega))).toHere
      have hrow := level_row H
      have hmul := low_mul (c := sentTo k C (W.ρ t j)) (W.sent_all _) hrow n
      have hO := seek_of (sentTo k C (W.ρ t j)) (W.ρ t j 105889 - W.ρ t j 106402) n
      have hleft := Lev.left_low W (ρ := W.ρ t j) (n := n)
      have hnx : seek (sentTo k C (W.ρ t (m' + 1))) (W.ρ t (m' + 1) 105889 - W.ρ t (m' + 1) 106402) (n + 1) = ⟨fun q => (seek (sentTo k C (W.ρ t j)) (W.ρ t j 105889 - W.ρ t j 106402) n).left q - Arith.low (seek (sentTo k C (W.ρ t j)) (W.ρ t j 105889 - W.ρ t j 106402) n).left,
          (seek (sentTo k C (W.ρ t j)) (W.ρ t j 105889 - W.ρ t j 106402) n).past + Arith.low (seek (sentTo k C (W.ρ t j)) (W.ρ t j 105889 - W.ρ t j 106402) n).left, (seek (sentTo k C (W.ρ t j)) (W.ρ t j 105889 - W.ρ t j 106402) n).num - Arith.low (seek (sentTo k C (W.ρ t j)) (W.ρ t j 105889 - W.ρ t j 106402) n).left * Arith.few (seek (sentTo k C (W.ρ t j)) (W.ρ t j 105889 - W.ρ t j 106402) n).left⟩ := by
        rw [hs, same3 105889 (by simp), same3 106402 (by simp), seek_succ, Seek.next, ite_eq_right hn]
      obtain ⟨r, hr0, hrl⟩ := level_low (c := sentTo k C (W.ρ t j)) (W.sent_all _) hrow n
      have hlr := hO.left r
      have hcr := W.sent_all (W.ρ t j) r
      unfold Seek.Here at hn
      have L1 := L.past; have L2 := L.num; have L3 := L.left
      rw [s1] at e3; rw [s2] at e1 e2 e3
      rw [L1] at e1; rw [L3] at e2; rw [L2] at e3
      have hnum := hO.less hrow
      have hle : ∑ q, (seek (sentTo k C (W.ρ t j)) (W.ρ t j 105889 - W.ρ t j 106402) n).left q ≤ 8 * 12288 := by
        simpa using Finset.sum_le_card_nsmul Finset.univ _ 12288 fun q _ => hleft q
      generalize seek (sentTo k C (W.ρ t j)) (W.ρ t j 105889 - W.ρ t j 106402) n = y at *
      refine ⟨n + 1, ?_, ?_, ?_⟩ <;> rw [hnx]
      · show _ = y.past + Arith.low y.left; rw [e1]; omega
      · show _ = y.num - Arith.low y.left * Arith.few y.left
        rw [e3, Nat.mod_eq_of_lt (show Arith.low y.left * Arith.few y.left < 2 ^ 32 by omega), op_sub _ _ _ (not_lt.1 hn)]; exact Nat.mod_eq_of_lt (by omega)
      · show _ = lane8 (fun q => y.left q - Arith.low y.left) (ln t)
        have h9 : lane8 y.left (ln t) ≤ 12288 := by unfold lane8; split; exacts [hleft _, Nat.zero_le _]
        have h10 : lane8 (fun q => y.left q - Arith.low y.left) (ln t) = lane8 y.left (ln t) - Arith.low y.left := by unfold lane8; split; exacts [rfl, (Nat.zero_sub _).symm]
        have h11 := hleft r
        rw [h10, e2, op_sub _ _ _ (by omega)]; omega
  rcases Nat.lt_or_ge (W.pc t i) 6487 with hlt | hge
  · rcases Nat.lt_or_ge 595 (W.pc t i) with h1 | h1
    swap
    · obtain ⟨n, L⟩ := head i le_rfl (by omega)
      exact ⟨n, L, fun h => absurd h (by omega)⟩
    obtain ⟨j, g1, g2, g3⟩ := T'.since_dom level_heads.2.2.2.2.2.1 hi.le (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact .inl ⟨h1, by change W.pc t i < _; omega⟩) (by change W.pc t i < 6503; omega)
    obtain ⟨n, L⟩ := head j g1.le g2
    have hs := same g1.le le_rfl fun q q1 q2 => by
      have := g3 q q1 q2
      simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at this
      change 596 ≤ W.pc t q ∧ _ ∨ 6487 ≤ W.pc t q ∧ _ at this; omega
    exact ⟨n, (move hs L).1, fun h => absurd h (by omega)⟩
  · obtain ⟨j, g1, g2, g3⟩ : ∃ j ≤ i, W.pc t j = 6487 ∧ ∀ q, j < q → q ≤ i → 6487 ≤ W.pc t q := by
      rcases Nat.lt_or_eq_of_le hge with h | h
      · obtain ⟨j0, g1, g2, g3⟩ := T'.since_dom level_heads.2.2.2.2.2.2.1 hi.le (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact ⟨h, by change W.pc t i < _; omega⟩) (by change W.pc t i < 6503; omega)
        refine ⟨j0, g1.le, g2, fun q q1 q2 => ?_⟩
        have := g3 q q1 q2
        simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at this
        exact (Nat.le_succ _).trans this.1
      · exact ⟨i, le_rfl, h.symm, fun q q1 q2 => by omega⟩
    obtain ⟨j, rfl⟩ := before_head g2 (by decide)
    have h604 := came_from W (by omega) g2 (by decide) (by decide) level_heads.2.2.2.2.2.2.2.2
    rw [level_heads.2.1, List.mem_singleton] at h604
    obtain ⟨n, L, hn, -, -⟩ := at604 g1 h604 g2
    have hs := same (j := j) (by omega) le_rfl fun q q1 q2 => by
      have : 6487 ≤ W.pc t q := by
        rcases Nat.lt_or_eq_of_le (show j + 1 ≤ q from q1) with h | rfl
        · exact g3 q h q2
        · omega
      omega
    obtain ⟨a1, a2⟩ := move hs L
    exact ⟨n, a1, fun _ => by rw [a2]; exact hn⟩

/-- **At 6491 the height just passed is not nothing.** -/
theorem level_up (S : Sums W) (T : CountsRead W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 6491) : 0 < W.ρ t i (ans 601 0) ∧ W.ρ t i 107168 + W.ρ t i (ans 601 0) ≤ 17280 := by
  have T' := W.way t
  obtain ⟨g1, -⟩ := at_head W hi.le hpc (by decide) level_heads.2.2.2.1 (by decide)
  rw [show i - (6491 - 6487) = i - 4 by omega] at g1
  obtain ⟨j, hj⟩ := before_head g1 (by decide)
  rw [hj] at g1
  have h604 := came_from W (by omega) g1 (by decide) (by decide) level_heads.2.2.2.2.2.2.2.2
  rw [level_heads.2.1, List.mem_singleton] at h604
  have pcs : ∀ q, j < q → q ≤ i → 6487 ≤ W.pc t q := fun q q1 q2 => by
    have := (T'.stretch hi.le hpc (by decide)).2 (i - q) (by rw [level_heads.2.2.2.1]; omega)
    rw [show i - (i - q) = q by omega] at this
    change W.pc t q = _ at this; omega
  have a2 : W.ρ t i 4908 = W.ρ t j 4908 := T'.hold_ans (K := 601) (k := 0) (by decide) (by decide) (by omega) hi.le fun q q1 q2 q3 => by
    rcases Nat.lt_or_eq_of_le q1 with q1 | rfl
    · have := pcs q q1 q2.le; change W.pc t q = 601 at q3; omega
    · rw [show (W.st t j).pc = 604 from h604] at q3; cases q3
  have a3 : W.ρ t i 107168 = W.ρ t j 107168 := T'.same (H := 595) rfl (by decide) (by omega) hi.le fun q q1 q2 q3 => by have := pcs q q1 q2; change W.pc t q = 595 at q3; omega
  have hjl : j < (W.runs t).length := by omega
  have hpj := hp.mono (show j ≤ i by omega)
  obtain ⟨n, L, -⟩ := levels_hold S T _ t j le_rfl hjl hpj (.inl (by omega))
  obtain ⟨-, s2, -⟩ := level_sums S hjl hpj h604 (by decide) (by decide) L fun u i' h1 h2 h3 h4 => by
    obtain ⟨n', h, -⟩ := levels_hold S T _ u i' le_rfl h2 h3 (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h4; omega)
    exact ⟨n', h⟩
  have hrow := level_row (seated S hjl.le hpj (.inl (by omega))).toHere
  obtain ⟨r, hr0, hrl⟩ := level_low (c := sentTo k C (W.ρ t j)) (W.sent_all _) hrow n
  have hlr := (seek_of (sentTo k C (W.ρ t j)) (W.ρ t j 105889 - W.ρ t j 106402) n).left r
  have hcr := W.sent_all (W.ρ t j) r
  rw [show ans 601 0 = 4908 from rfl, a2, a3, s2, L.past, hrl]
  omega

/-- **What a lane has where it waits for the row's word**: the turn's rank `q` and row `s` of that rank's, by `Arith.seat`. -/
theorem seat623 (S : Sums W) (T : CountsRead W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 623) :
    seatT.eval (W.ρ t i) = (Arith.seat (sentTo k C (W.ρ t i)) (W.ρ t i 105889 - W.ρ t i 106402)).1.val ∧ AluOp.apply (.add 32) [W.ρ t i 4948, W.ρ t i 107168] = (Arith.seat (sentTo k C (W.ρ t i)) (W.ρ t i 105889 - W.ρ t i 106402)).2 := by
  have T' := W.way t
  obtain ⟨n, L, -⟩ := levels_hold S T _ t i le_rfl hi hp (.inl (by omega))
  obtain ⟨s1, s2, s3⟩ := level_sums S hi hp hpc (by decide) (by decide) L fun u i' h1 h2 h3 h4 => by
    obtain ⟨n', h, -⟩ := levels_hold S T _ u i' le_rfl h2 h3 (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h4; omega)
    exact ⟨n', h⟩
  have s3 := s3 (by decide)
  have H := (seated S hi.le hp (.inl (by omega))).toHere
  have hrow := level_row H
  have h32 : ∀ q, sentTo k C (W.ρ t i) q < 2 ^ 32 := fun q => by have := W.sent_all (W.ρ t i) q; omega
  have hmul := low_mul (c := sentTo k C (W.ρ t i)) (W.sent_all _) hrow n
  have hh : ∀ q, 595 ≤ q → headOf 623 ≤ q := fun q h => by rw [level_heads.2.2.2.2.1 623 (by decide)]; exact h
  have hHere : (seek (sentTo k C (W.ρ t i)) (W.ρ t i 105889 - W.ρ t i 106402) n).Here := by
    have hx := T'.passed1 (i := i) (p := 623) (q := 604) (r := 452) (u := 6487) hi.le hpc (by decide) (hh _ (by decide)) (by decide) level604.1 level604.2 (by decide)
    simp only [Term.eval, op_ge, op_mul] at hx
    have hx := ite01 hx
    have hO := seek_of (sentTo k C (W.ρ t i)) (W.ρ t i 105889 - W.ρ t i 106402) n
    have hnum := hO.less hrow
    have hle : ∑ q, (seek (sentTo k C (W.ρ t i)) (W.ρ t i 105889 - W.ρ t i 106402) n).left q ≤ 8 * 12288 := by
      simpa using Finset.sum_le_card_nsmul Finset.univ _ 12288 fun q _ => Lev.left_low W (ρ := W.ρ t i) (n := n) q
    rw [s1, s2, L.num] at hx
    unfold Seek.Here; omega
  rw [← seat_at h32 hrow hHere]
  have hpast : (seek (sentTo k C (W.ρ t i)) (W.ρ t i 105889 - W.ρ t i 106402) n).past ≤ 12288 := by
    obtain ⟨r, hr0, -⟩ := level_low (c := sentTo k C (W.ρ t i)) (W.sent_all _) hrow n
    have := (seek_of (sentTo k C (W.ρ t i)) (W.ρ t i 105889 - W.ρ t i 106402) n).left r
    have := W.sent_all (W.ρ t i) r; omega
  have L1 := L.past; have L2 := L.num
  generalize seek (sentTo k C (W.ρ t i)) (W.ρ t i 105889 - W.ρ t i 106402) n = y at *
  unfold Seek.Here at hHere
  have hf : 0 < Arith.few y.left := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hHere; omega
  have hf8 := few_le y.left
  -- the quotient
  have q606 : W.ρ t i 4948 = y.num / Arith.few y.left := by
    obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi hpc (q := 606) (hh _ (by decide)) (by decide)
    obtain ⟨n', vs, g1, g2, g3⟩ := alu_gives m1 (hp.mono m2.le) (by rw [m3]; exact line606a)
    have Nx := W.nx (List.getElem?_eq_getElem m1)
    have v1 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg 443) (by rw [show (W.st t _).pc = 606 from m3]; exact line606b.1)
    have v2 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg 449) (by rw [show (W.st t _).pc = 606 from m3]; exact line606b.2)
    simp only [List.mapM_cons, List.mapM_nil, v1, v2, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at g2
    have k1 : W.ρ t i 107170 = W.ρ t (i - (623 - 606)) 107170 := T'.still' (q := 606) hi.le hpc (by decide) (hh _ (by decide)) (by decide) (t := .var 107170) (by decide)
    have k2 : W.ρ t i 4900 = W.ρ t (i - (623 - 606)) 4900 := T'.still' (q := 606) hi.le hpc (by decide) (hh _ (by decide)) (by decide) (t := .var 4900) (by decide)
    rw [← g2] at g3
    simp only [Term.eval, ← k1, ← k2, s1, L2] at g3
    have g4 := div_is g3 (by omega)
    rw [show (4948 : Nat) = ans 606 0 from rfl, m4 0 (by decide), line606a]
    change ((W.st t (i - (623 - 606) + 1)).regs 454).getD 0 = _
    rw [g1, Option.getD_some, g4, Nat.mod_eq_of_lt (show y.num < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show Arith.few y.left < 2 ^ 32 by omega)]
  have over : leftOverT.eval (W.ρ t i) = y.num % Arith.few y.left := by
    simp only [leftOverT, Term.eval, q606, s1, L2, op_mul]
    have := Nat.div_add_mod' y.num (Arith.few y.left)
    rw [Nat.mod_eq_of_lt (show y.num / Arith.few y.left * Arith.few y.left < 2 ^ 32 by omega), op_sub _ _ _ (by omega)]
    omega
  have hmod := Nat.mod_lt y.num hf
  obtain ⟨-, -, hfns⟩ := nth_is (d := y.left) hmod
  have q614 : W.ρ t i 5012 = (nth y.left (y.num % Arith.few y.left)).val := by
    obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi hpc (q := 614) (hh _ (by decide)) (by decide)
    obtain ⟨n', vs, g1, g2, g3⟩ := alu_gives m1 (hp.mono m2.le) (by rw [m3]; exact line614a)
    have Nx := W.nx (List.getElem?_eq_getElem m1)
    have v1 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg 458) (by rw [show (W.st t _).pc = 614 from m3]; exact line614b.1)
    have v2 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg 461) (by rw [show (W.st t _).pc = 614 from m3]; exact line614b.2)
    have v0 : (W.st t (i - (623 - 614))).val (env k t) (.imm 0) = some 0 := rfl
    simp only [List.mapM_cons, List.mapM_nil, v0, v1, v2, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at g2
    have k1 : leftOverT.eval (W.ρ t i) = leftOverT.eval (W.ρ t (i - (623 - 614))) := T'.still' (q := 614) hi.le hpc (by decide) (hh _ (by decide)) (by decide) (t := leftOverT) (by decide)
    have k2 : W.ρ t i 4980 = W.ρ t (i - (623 - 614)) 4980 := T'.still' (q := 614) hi.le hpc (by decide) (hh _ (by decide)) (by decide) (t := .var 4980) (by decide)
    rw [← g2] at g3
    rw [show ∀ ρ x y, Term.eval ρ (.binary (.add 32) x y) = AluOp.apply (.add 32) [x.eval ρ, y.eval ρ] from fun _ _ _ => rfl, ← k1, over, op_add] at g3
    simp only [Term.eval, ← k2, s3] at g3
    rw [Nat.mod_eq_of_lt (show y.num % Arith.few y.left + 1 < 2 ^ 32 by omega)] at g3
    have g4 := level_fns (by omega) g3
    rw [show (5012 : Nat) = ans 614 0 from rfl, m4 0 (by decide), line614a]
    change ((W.st t (i - (623 - 614) + 1)).regs 462).getD 0 = _
    rw [g1, Option.getD_some, g4]; exact hfns
  have hpop : AluOp.apply (.popc 32) [bitsOf y.left] = Arith.few y.left := by
    have := popc_ballot (fun q => decide (y.left q ≠ 0))
    simp only [decide_eq_true_eq] at this
    exact this
  refine ⟨?_, ?_⟩
  · rw [seatT, show ∀ ρ a x y, Term.eval ρ (.ternary .selp a (.lit 0) (.binary (.setp .lt 32 false) x y)) = AluOp.apply .selp [a.eval ρ, 0, AluOp.apply (.setp .lt 32 false) [x.eval ρ, y.eval ρ]] from fun _ _ _ _ => rfl, over]
    simp only [Term.eval, s3, hpop, q614, op_lt, op_sel]
    rw [ite_eq_left (show y.num % Arith.few y.left % 2 ^ 32 < Arith.few y.left % 2 ^ 32 by omega), ite_eq_right (by decide)]
    rfl
  · rw [q606, L1, op_add]
    exact Nat.mod_eq_of_lt (by have := Nat.div_le_self y.num (Arith.few y.left); omega)
theorem word_adr {B e q s : Nat} (hB : B + At.size ≤ 2 ^ 64) (he : e < 48) (hq : q < 8) (hs : s < 17280) :
    (((B + ((e * 2 ^ 3 % 2 ^ 32 + q) % 2 ^ 32 * 17280 + s) % 2 ^ 32 % 2 ^ 32 * (4 % 2 ^ 32)) % 2 ^ 64 + 21140224) % 2 ^ 64 + 0) % 2 ^ 64 = B + At.slot e q s := by
  have h1 : B + 47682304 < 2 ^ 64 := lt_of_lt_of_le (Nat.add_lt_add_left (by unfold At.size; decide) B) hB
  have h2 : ((e * 2 ^ 3 % 2 ^ 32 + q) % 2 ^ 32 * 17280 + s) % 2 ^ 32 = (8 * e + q) * 17280 + s := by omega
  rw [h2]; unfold At.slot; omega
/-- **The word that a lane waits for at 623 is its turn's in the rank's list**: that of its row's rank and number, by `Arith.seat`. -/
theorem poll_seat (S : Sums W) (T : CountsRead W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 623) {x : Fin 8 × Nat} (hx : Arith.seat (sentTo k C (W.ρ t i)) (W.ρ t i 105889 - W.ρ t i 106402) = x) :
    W.ρ t i 106400 < 48 ∧ x.2 < C.sent k.j x.1 k.r (W.ρ t i 106400) ∧ addrT.eval (W.ρ t i) = C.buffer k.r k.r + At.slot (W.ρ t i 106400) x.1 x.2 := by
  have H := (seated S hi.le hp (.inl (by omega))).toHere
  obtain ⟨h1, h2⟩ := seat623 S T hi hp hpc
  have h3 := Arith.seat_is (c := sentTo k C (W.ρ t i)) (fun q => by have := W.sent_all (W.ρ t i) q; omega) (level_row H)
  rw [hx] at h1 h2 h3
  refine ⟨H.exp.lt, h3.1, ?_⟩
  have hs : x.2 < 17280 := by have := W.sent_all (W.ρ t i) x.1; have := h3.1; omega
  have hb := buf_at hi.le hp (by omega) (by rw [hpc]; decide)
  rw [addrT, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
  simp only [Term.eval] at h1 ⊢
  rw [h1, h2, hb]
  simp only [op_add, op_wide32, op_mad, op_shl _ _ _ (show 3 ≤ 32 by decide) (show 3 < 2 ^ 32 by decide)]
  exact word_adr (W.set.buf_low W.set.gpu).1 H.exp.lt x.1.isLt hs
theorem poll623 (S : Sums W) (T : CountsRead W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 623) :
    ∃ e < 48, ∃ q < 8, ∃ s < C.sent k.j q k.r e, addrT.eval (W.ρ t i) = C.buffer k.r k.r + At.slot e q s :=
  let ⟨h1, h2, h3⟩ := poll_seat S T hi hp hpc rfl
  ⟨_, h1, _, Fin.isLt _, _, h2, h3⟩
end World
end Lachesis.MegaMoeEightGpus
