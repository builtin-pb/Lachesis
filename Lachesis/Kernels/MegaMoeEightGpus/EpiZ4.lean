import Kernels.MegaMoeEightGpus.EpiZ2
import Kernels.MegaMoeEightGpus.EpiZ3
import Kernels.MegaMoeEightGpus.EpiQ

/-! # Which row a lane has at each store of results

At a store's head the lane comes from the three loads of the row's origin, or, for the shared expert, with the rank's own row; a lane that comes there without a row does not come to the store. -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World Num

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t : Thread k}

/-- What a load has given stands in its answer. -/
theorem load_gave {m d w : Nat} {sm : Strength Rd} {sp : Win} {a : Src Nat} (hm : m < (W.runs t).length) (hl : line (W.pc t m) = (none, .ld sm sp w [d] a)) : W.ρ t (m + 1) (ans (W.pc t m) 0) = ((W.st t (m + 1)).regs d).getD 0 :=
  (W.way t).gave hm (k := 0) (r := d) (by rw [show line (W.st t m).pc = _ from hl]; rfl) (by decide)

/-- The rank's own number, as line 5207 loads it. -/
theorem own_rank {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 5208 ≤ W.pc t i ∧ W.pc t i < 5763) : W.ρ t i (ans 5207 0) = k.r := by
  obtain ⟨l1, l2, l3⟩ := line5207
  obtain ⟨j, h1, h2, h3⟩ := W.given_at l3 ⟨by decide, by decide⟩ hi.le (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega) (by unfold tlen; omega) (n := 0) (x := 4620) (by rw [l1]; rfl) (by decide)
  have hj : j < (W.runs t).length := by omega
  have N := W.nx (List.getElem?_eq_getElem hj)
  have hv := rd_ok N.win N.lt32 N.on.2 (a := .disp 4 64 584) (by rw [show (W.st t j).pc = 5207 from h2]; exact l2)
  have h4 := param_at (v := ⟨parName 3, .param, 2 ^ 18 * 4, 592, 8, []⟩) (j := 3) (o := 584) hj (hp _ h1) h2 l1 hv (by decide) (by decide) (by rfl) (by decide) (by rfl)
  rw [h3, h4, Option.getD_some]; exact W.set.host.peers.2.2

/-- What a number of a head is, by the way that a thread has come. -/
theorem edge_has {m p q v : Nat} {T : Flow.Term} (hm : m < (W.runs t).length) (h1 : W.pc t m = p) (h2 : W.pc t (m + 1) = q) (h : has2 (edge p q) v T = true) : W.ρ t (m + 1) v = T.eval (bump p (W.st t (m + 1)) (W.ρ t m)) := by
  obtain ⟨⟨u, o⟩, h3, h4⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h4
  obtain ⟨rfl, h4⟩ := h4
  cases o with
  | none => cases h4
  | some x =>
    have h4 : sameT T (strip x) = true := h4
    rw [(W.way t).enters' hm h1 h2 rfl h3, sameT_eq h4, strip_eval]
/-- What a term means at a line, written out. -/
theorem full_eval {m p : Nat} (hm : m < (W.runs t).length) (h1 : W.pc t m = p) (tm : Flow.Term) : (fullT p tm).eval (W.ρ t m) = tm.eval (W.ρ t m) := by
  unfold fullT
  rw [strip_eval]
  exact expand_same (fun v u hv => (W.way t).meant_ok (ks := []) (p := p) (W.set.hmap t) hm.le h1 (h1 ▸ (W.way t).pc_lt hm) (by simp [asked]) hv) 40 tm

/-- **What a lane knows at a store of results** of the row it stores for: it has one, `y` of its tile; in an expert's task the row's origin, in the shared expert's the rank's own row at that place. -/
theorem row_known (S : Sums W) (TN : ToldAll W) (O : Opened W) (L : W.X.Lone) (Tc : CountsRead W) (V' : W.X.Posted (Run.slots C)) {p b l H v c : Nat} (hx : (p, b, l, H, v, c) ∈ outG) {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) :
    owRow (wp t) (ln t) c < W.ρ t i 27820 ∧ (W.ρ t i 27604 = 2 ∧ Stood W (192 * W.ρ t i 27612 + owRow (wp t) (ln t) c) (W.ρ t i (v + 2)) (W.ρ t i v) (W.ρ t i (v + 1)) ∨
      3 ≤ W.ρ t i 27604 ∧ W.ρ t i (v + 2) = k.r ∧ W.ρ t i v = 192 * W.ρ t i 27612 + owRow (wp t) (ln t) c ∧ W.ρ t i (v + 1) = 6) := by
  have T := W.way t
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, -⟩ := outs_plain _ hx
  simp only at g1 g2 g3 g4 g5 g6 g7 g8
  obtain ⟨n1, n2, n3⟩ := outs_preds _ hx
  have n3 : headOf (H - 1) ≤ H - 3 := n3
  have h2 := List.all_eq_true.1 outs_ok2 _ hx
  simp only [outOk2, Bool.and_eq_true, decide_eq_true_eq] at h2
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, q7⟩, q8⟩ := h2
  have hw : 8 ≤ wp t ∧ wp t < 16 := ⟨epi_warp hi hp (.inl (by change 3257 ≤ W.pc t i ∧ W.pc t i < 5777; omega)), W.wp_lt t⟩
  have hln := ln_lt t
  -- the lane's row, anywhere in the text's part
  have row : ∀ {j}, j < (W.runs t).length → W.Past t j → 24 ≤ W.pc t j ∧ W.pc t j < 6503 → (owRowT c).eval (W.ρ t j) = owRow (wp t) (ln t) c := fun h1 h2 h3 => owRowT_eval (who_num h1.le h2 h3).2 hw (ln_num h1.le) hln g7
  have hlow : owRow (wp t) (ln t) c < 2 ^ 32 := by unfold owRow; omega
  -- the head, and the way since
  have hin : within [(H + 1, p + 1)] (W.pc t i) = true := by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega
  obtain ⟨j, j1, j2, j3⟩ := T.since_dom q3 hi.le hin (show W.pc t i < tlen by unfold tlen; omega)
  have j2 : W.pc t j = H := j2
  have hj3 : ∀ m, j < m → m ≤ i → H + 1 ≤ W.pc t m ∧ W.pc t m < p + 1 := fun m a b => by
    have := j3 m a b
    simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at this; exact this
  have once : ∀ d < 3, W.ρ t i (v + d) = W.ρ t j (v + d) := fun d hd => by
    have hv : 100000 ≤ v + d := by
      have := (by decide : ∀ x ∈ outG, 100000 ≤ x.2.2.2.2.1) _ hx
      simp only at this; omega
    refine T.hold (H := H) (fun q hq ho => ?_) hv j1.le hi.le fun m a b h => by have := hj3 m a b; change W.pc t m = H at h; omega
    have h := List.all_eq_true.1 (List.all_eq_true.1 outs_once _ hx) q (List.mem_range.2 hq)
    rw [Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h with h | h
    · rw [List.any_eq_false] at h
      exact absurd ho (by simpa using h d (List.mem_range.2 hd))
    · exact Nat.eq_of_beq_eq_true h
  -- the record before the head
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := by
    cases j with
    | zero => rcases T.code.cases with ⟨-, h0⟩ | ⟨-, h0⟩ <;> (have h1' := T.pc0; rw [h0] at h1'; rw [show (W.st t 0).pc = H from j2] at h1'; omega)
    | succ m => exact ⟨m, rfl⟩
  have hm : m < (W.runs t).length := by omega
  have hpm : W.Past t m := hp.mono (by omega)
  have hpr := came_from W hm j2 (by unfold tlen; omega) (by omega) q2
  rw [q1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  -- the task's words stay
  have stay : ∀ m', m' ≤ i → (∀ q, m' ≤ q → q ≤ i → 5211 ≤ W.pc t q ∧ W.pc t q < 5763) → ∀ v ∈ [27604, 27612, 27668, 27676, 27820], W.ρ t i v = W.ρ t m' v := fun m' a b v hv =>
    hold_far (W := W) (t := t) (by decide) a hi.le b (.var v) (List.all_eq_true.1 outs_words v hv)
  have hr1 : ∀ q, m ≤ q → q ≤ i → 5211 ≤ W.pc t q ∧ W.pc t q < 5763 := fun q a b => by
    rcases (by omega : q = m ∨ q = m + 1 ∨ m + 1 < q) with rfl | rfl | h
    · rcases hpr with h | h | h <;> omega
    · omega
    · have := hj3 q h b; omega
  obtain ⟨n0, r1, r2, r3, r4, -⟩ := load_rows S hw.1 hi hp (.inl (by omega))
  have atq : ∀ m', m' ≤ i → (∀ q, m' ≤ q → q ≤ i → 5211 ≤ W.pc t q ∧ W.pc t q < 5763) → (owRowT c).eval (W.ρ t m') = owRow (wp t) (ln t) c ∧ W.ρ t m' 27820 = W.ρ t i 27820 := fun m' a b => by
    have := b m' le_rfl a
    exact ⟨row (by omega) (hp.mono a) (by omega), (stay m' a b _ (by decide)).symm⟩
  -- the branch past the store
  have hrow : owRow (wp t) (ln t) c < W.ρ t i 27820 := by
    obtain ⟨a1, a2, a3, -⟩ := T.at_ (q := b + 1) hi.le hpc (by unfold len; omega) (by omega) (by omega)
    obtain ⟨m1, hm1⟩ : ∃ m1, i - (p - (b + 1)) = m1 + 1 := by
      cases h : i - (p - (b + 1)) with
      | zero => rw [h] at a2; rcases T.code.cases with ⟨-, h0⟩ | ⟨-, h0⟩ <;> (have h1' := T.pc0; rw [h0] at h1'; rw [a2] at h1'; omega)
      | succ m1 => exact ⟨m1, rfl⟩
    rw [hm1] at a2 a3
    have h5 := came_from W (show m1 < _ by omega) a2 (by unfold tlen; omega) (by omega) n2
    rw [n1, List.mem_singleton] at h5
    have ht := List.all_eq_true.1 outs_target _ hx
    have h1 := List.all_eq_true.1 outs_ok1 _ hx
    simp only [outOk1, Bool.and_eq_true] at h1 ht
    obtain ⟨-, h1⟩ := h1
    split at h1
    swap
    · cases h1
    rename_i g q hl
    rw [hl] at ht
    simp only [blt_dec, decide_eq_true_eq] at ht
    obtain ⟨tm, f3, f4⟩ := (Option.any_eq_true _ _).1 h1
    have h3 := (took_br (show m1 < _ by omega) h5 hl f3).2 (by change (W.st t (m1 + 1)).pc ≠ q; rw [a2]; omega)
    rw [← full_eval (by omega) h5 tm, sameT_eq f4, strip_eval] at h3
    obtain ⟨b1, b2⟩ := atq m1 (by omega) fun q a c' => hr1 q (by
      by_contra hlt
      have := hj3 m1
      have j2' : W.pc t (m + 1) = H := j2
      rcases Nat.lt_or_ge m1 (m + 1) with h | h
      · -- the head lies between
        have h7 := T.stretch hi.le hpc (by unfold len; omega)
        have h8 := h7.2 (i - (m + 1)) (by omega)
        rw [show i - (i - (m + 1)) = m + 1 by omega] at h8
        change W.pc t (m + 1) = _ at h8; omega
      · omega) c'
    simp only [noRowT, Term.eval] at h3
    rw [b1, op_ge] at h3
    have h3 := ite01 h3
    simp only [Term.eval, b2] at h3; omega
  refine ⟨hrow, ?_⟩
  rcases hpr with h | h | h
  · -- a lane without a row
    exfalso
    rw [Bool.or_eq_true] at q7
    rcases q7 with q7 | q7
    · split at q7
      swap
      · cases q7
      rename_i g q hl
      simp only [Bool.and_eq_true, Nat.beq_eq] at q7
      obtain ⟨rfl, q7⟩ := q7
      obtain ⟨tm, f1, f2⟩ := (Option.any_eq_true _ _).1 q7
      have h3 := (took_br hm h hl f1).1 (by omega)
      rw [← full_eval hm h tm, sameT_eq f2, strip_eval] at h3
      obtain ⟨b1, b2⟩ := atq m (by omega) hr1
      simp only [noRowT, Term.eval] at h3
      rw [b1, op_ge] at h3
      have h3 := ite10 h3
      simp only [Term.eval, b2] at h3; omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at q7
      obtain ⟨⟨f1, f2⟩, q7⟩ := q7
      split at q7
      swap
      · cases q7
      rename_i g q hl
      simp only [Bool.and_eq_true, Nat.beq_eq] at q7
      obtain ⟨rfl, q7⟩ := q7
      obtain ⟨tm, f3, f4⟩ := (Option.any_eq_true _ _).1 q7
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := by
        cases m with
        | zero => rcases T.code.cases with ⟨-, h0⟩ | ⟨-, h0⟩ <;> (have h1' := T.pc0; rw [h0] at h1'; rw [show (W.st t 0).pc = H - 13 from h] at h1'; omega)
        | succ m' => exact ⟨m', rfl⟩
      have hm' : m' < (W.runs t).length := by omega
      have h5 := came_from W hm' h (by unfold tlen; omega) (by omega) f2
      rw [f1, List.mem_singleton] at h5
      have h3 := (took_br hm' h5 hl f3).2 (by omega)
      rw [← full_eval hm' h5 tm, sameT_eq f4, strip_eval] at h3
      obtain ⟨b1, b2⟩ := atq m' (by omega) fun q a b => by
        rcases Nat.eq_or_lt_of_le a with rfl | a
        · omega
        · exact hr1 q a b
      simp only [Term.eval] at h3
      rw [b1, op_lt] at h3
      have h3 := ite01 h3
      simp only [Term.eval, b2] at h3; omega
  · -- the shared expert's
    right
    have F := (fit hm.le hpm (by omega)).1
    have K := known (T := []) hm hpm (by omega) (fun _ _ => rfl) F.small (by simp)
    obtain ⟨tm, f1, f2⟩ := List.any_eq_true.1 q8
    have h3 := K.past tm (by rw [h]; exact f1)
    rw [sameT_eq f2] at h3
    simp only [Term.eval] at h3
    rw [op_lt] at h3
    have h3 := ite01 h3
    obtain ⟨n, a1, a2, a3, -, a4⟩ := epi_task hi hp (.inl (by omega))
    obtain ⟨u, iu, a5⟩ := id a2
    have a6 := (told_low a5).1 rfl
    have s1 := stay m (by omega) hr1 27604 (by decide)
    have s2 := stay m (by omega) hr1 27612 (by decide)
    rw [← s1] at h3
    have hk : 3 ≤ W.ρ t i 27604 := by omega
    have hb := tile_low S ⟨a2, a3, a4⟩ (by omega)
    have far : ∀ x, x < ans (H - 7) 0 → bump (H - 7) (W.st t (m + 1)) (W.ρ t m) x = W.ρ t m x := fun x hx => bump_far (.inl hx)
    refine ⟨hk, ?_, ?_, ?_⟩
    · rw [once 2 (by decide), edge_has hm h j2 e3]
      change bump _ _ _ (ans 5207 0) = _
      rw [far _ (by unfold ans; omega)]; exact own_rank hm hpm (by omega)
    · have := edge_has hm h j2 e1
      rw [show W.ρ t i v = W.ρ t (m + 1) v from once 0 (by decide), this, strip_eval, s2]
      exact owT_eval (by rw [far _ (by unfold ans; omega)]; exact (who_num hm.le hpm (by omega)).2) hw (by rw [far _ (by unfold ans; omega)]; exact ln_num hm.le) hln (by rw [far _ (by unfold ans; omega)]) (by omega) g7
    · rw [once 1 (by decide), edge_has hm h j2 e2]; rfl
  · -- an expert's
    left
    have o1 : (H - 3, c, 0) ∈ owLd := List.contains_iff_mem.1 q4
    have o2 : (H - 2, c, 1) ∈ owLd := List.contains_iff_mem.1 q5
    have o3 : (H - 1, c, 2) ∈ owLd := List.contains_iff_mem.1 q6
    have hl1 : H - 1 < len := by unfold len; omega
    obtain ⟨a1, a2, a3, -⟩ := T.at_ (q := H - 3) hm.le h hl1 n3 (by omega)
    obtain ⟨b1, b2, b3, -⟩ := T.at_ (q := H - 2) hm.le h hl1 (by omega) (by omega)
    rw [show m - (H - 1 - (H - 3)) = m - 2 by omega] at a2 a3
    rw [show m - (H - 1 - (H - 2)) = m - 1 by omega] at b2 b3
    have a2 : W.pc t (m - 2) = H - 3 := a2
    have b2 : W.pc t (m - 1) = H - 2 := b2
    have rng : ∀ m', m - 2 ≤ m' → m' ≤ m → 5211 ≤ W.pc t m' ∧ W.pc t m' < 5763 := fun q a c' => by
      rcases (by omega : q = m - 2 ∨ q = m - 1 ∨ q = m) with rfl | rfl | rfl <;> omega
    have st' : ∀ m', m - 2 ≤ m' → m' ≤ m → ∀ v ∈ [27604, 27612, 27668, 27676, 27820], W.ρ t i v = W.ρ t m' v := fun m' a c' => stay m' (by omega) fun q x y => by
      rcases Nat.lt_or_ge q m with hq | hq
      · exact rng q (by omega) hq.le
      · exact hr1 q hq y
    -- a load's word, at the head
    have word : ∀ m', m - 2 ≤ m' → m' ≤ m → ∀ w, (W.pc t m', c, w) ∈ owLd → W.At (192 * W.ρ t i 27612 + owRow (wp t) (ln t) c) w (W.ρ t (m' + 1) (ans (W.pc t m') 0)) ∧ W.ρ t i 27604 = 2 ∧ ∃ d a, line (W.pc t m') = (none, .ld .weak (.sp .global) 4 [d] a) := fun m' x y w hw' => by
      have hm' : m' < (W.runs t).length := by omega
      have := (origin_read S TN O hm' (hp.mono (by omega)) hw').2
      obtain ⟨-, -, n, s, c1, c2, -, d, a, c3, -⟩ := origin_at TN hm' (hp.mono (by omega)) hw'
      obtain ⟨n', c4, c5, -⟩ := epi_task hm' (hp.mono (by omega)) (.inl (by have := rng m' x y; omega))
      obtain rfl : n = n' := by omega
      rw [st' m' x y 27612 (by decide), st' m' x y 27604 (by decide)]
      exact ⟨this, posted_one c5 c2.1, d, a, c3⟩
    obtain ⟨w0, hk, d0, a0, l0⟩ := word (m - 2) le_rfl (by omega) 0 (by rw [a2]; exact o1)
    obtain ⟨w1, -, d1, a1', l1⟩ := word (m - 1) (by omega) (by omega) 1 (by rw [b2]; exact o2)
    obtain ⟨w2, -, d2, a2', l2⟩ := word m (by omega) le_rfl 2 (by rw [h]; exact o3)
    have seen := fun q hq hq' => (ans_seen W (q := q) hm h hq hq').2.2.2 0 (by decide)
    have v2 : W.ρ t i (v + 2) = W.ρ t (m - 2 + 1) (ans (W.pc t (m - 2)) 0) := by
      rw [once 2 (by decide), edge_has hm h j2 e6]
      change bump _ _ _ (ans (H - 3) 0) = _
      rw [bump_far (.inl (by unfold ans; omega)), seen (H - 3) n3 (by omega), load_gave a3 l0, show m - (H - 1 - (H - 3)) = m - 2 by omega]
      rw [a2] at l0; rw [l0]; rfl
    have v0 : W.ρ t i v = W.ρ t (m - 1 + 1) (ans (W.pc t (m - 1)) 0) := by
      have := edge_has hm h j2 e4
      rw [show W.ρ t i v = W.ρ t (m + 1) v from once 0 (by decide), this]
      change bump _ _ _ (ans (H - 2) 0) = _
      rw [bump_far (.inl (by unfold ans; omega)), seen (H - 2) (by omega) (by omega), load_gave b3 l1, show m - (H - 1 - (H - 2)) = m - 1 by omega]
      rw [b2] at l1; rw [l1]; rfl
    have v1 : W.ρ t i (v + 1) = W.ρ t (m + 1) (ans (W.pc t m) 0) := by
      rw [once 1 (by decide), edge_has hm h j2 e5, load_gave hm l2]
      change bump _ _ _ (ans (H - 1) 0) = _
      rw [h] at l2
      simp only [bump]
      rw [ite_eq_left (by unfold ans; omega), Nat.sub_self, l2]; rfl
    refine ⟨hk, ?_⟩
    rw [v2, v0, v1]
    exact stood S Tc L V' w0 w1 w2
end Lachesis.MegaMoeEightGpus.Epi
