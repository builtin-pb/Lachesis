import Kernels.MegaMoeEightGpus.DataCopy
import Kernels.MegaMoeEightGpus.DataMap
import Kernels.MegaMoeEightGpus.DataLoadT
import Kernels.MegaMoeEightGpus.Stage
import Kernels.MegaMoeEightGpus.TaskLow

/-! # The matrices' tiles: which bytes of its task's matrix the weights' loader brings to a stage -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem put5 : ∀ x ∈ putCp, x.2 = 5 → ∃ y ∈ wL, y.1 = x.1 := by decide
theorem put6 : ∀ x ∈ putCp, x.2 = 6 → ∃ y ∈ wscL, y.1 = x.1 := by decide
theorem fills_at : ∀ x ∈ wL ++ wscL, (∃ y ∈ inL, y.1 ≤ x.1 ∧ x.1 < y.2.1 ∧ y.2.2.1 = 125088 ∧ y.2.2.2 = x.2.1 + 1) ∧ x.2.1 < 4 ∧ (1712 ≤ x.1 ∧ x.1 < 1952) ∧ sortAt lbS.T x.1 = some (if x.2.2 then [1, 2] else [3, 4]) := by decide +kernel
/-- The registers that hold the maps. -/
theorem src_maps : (wL.all fun x => match line x.1 with | (_, .cpBulk _ _ _ src ..) => ((rd (bankAt x.1) src).bind mapT == some 124064) | _ => false) = true ∧ (wscL.all fun x => match line x.1 with | (_, .cpBulk _ _ _ src ..) => ((rd (bankAt x.1) src).bind mapT == some 124832) | _ => false) = true := by decide +kernel
theorem lb_infos : (1638, 0, 4, 123296) ∈ infos ∧ (1639, 6, 2, 123296) ∈ infos ∧ domOk 1639 [(1640, 1952)] = true := by decide +kernel

namespace World
/-- A task told has all its eight words. -/
theorem word_each {c n x y : Nat} (h : W.Posted c n x y) {x' : Nat} (hx : x' < 8) : ∃ z, W.Posted c n x' z := by
  obtain ⟨u, iu, a1, a2, a3, a4, a5, a6, T, tm, a7, a8, a9⟩ := id h
  have := List.getElem?_eq_getElem (l := T) (i := x') (by rw [row_len a7]; exact hx)
  exact ⟨_, u, iu, a1, a2, a3, a4, a5, a6, T, _, a7, this, rfl⟩
/-- **What the weights' loader holds of its task at its copies**: the kind and all that the tiles are named by. -/
theorem lb_holds (S : Sums W) {t : Thread k} {i n : Nat} (hw : wp t = 5) (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 1712 ≤ W.pc t i ∧ W.pc t i < 1952) (hn : rnd W t i = n + 1) {c' b s e : Nat} (hc : ld c' = ld t.1) {own second : Bool} (T : W.Tasked c' n (kindOf own second) b s) (he : W.Posted c' n 1 e) :
    W.ρ t i (ans 1638 0) = kindOf own second ∧ W.ρ t i (ans 1638 1) = e ∧ W.ρ t i (ans 1638 3) = s ∧ W.ρ t i (ans 1639 0) = highOf second ∧ W.ρ t i (ans 1639 1) = wideOf second ∧ s < highOf second / 256 ∧ e < manyOf own ∧
      W.ρ t i 124064 = 2 ^ 18 * (mapNo own second + 2) ∧ W.ρ t i 124832 = 2 ^ 18 * (mapNo own second + 3) ∧ lenAt W t.1 n = wideOf second / 128 ∧ ∃ l, sortAt lbS.T (W.pc t i) = some l ∧ kindOf own second ∈ l := by
  have hl : (lp t).K = 1636 := by unfold lp lpOf; rw [hw]; rfl
  have hk0 : kindOf own second ≠ 0 := by unfold kindOf; cases own <;> cases second <;> decide
  obtain ⟨n0, a1, a2, -, ⟨l4, a4, a4'⟩, a5, a6⟩ := lb_task hw hi.le hp (by omega)
  obtain rfl : n0 = n := by omega
  have win : ∀ {a b q : Nat}, within [(a, b)] q = true ↔ a ≤ q ∧ q < b := fun {a b q} => by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]
  have w0 : ∀ j < 4, W.Posted t.1 n0 (0 + j) (W.ρ t i (ans 1638 j)) := fun j hj => by
    obtain ⟨n1, b1, b2⟩ := word_seen (W := W) lb_infos.1 la_doms'.2.1 (fun q h => by rw [win] at h; unfold tlen; omega) hj (by omega) (by omega) (by interval_cases j <;> decide +kernel) (by rw [hl]; decide) hi.le hp (win.2 (by omega)) (by decide)
    obtain rfl : n1 = n0 := by omega
    exact b2
  have w6 : ∀ j < 2, W.Posted t.1 n0 (6 + j) (W.ρ t i (ans 1639 j)) := fun j hj => by
    obtain ⟨n1, b1, b2⟩ := word_seen (W := W) lb_infos.2.1 lb_infos.2.2 (fun q h => by rw [win] at h; unfold tlen; omega) hj (by omega) (by omega) (by interval_cases j <;> decide +kernel) (by rw [hl]; decide) hi.le hp (win.2 (by omega)) (by decide)
    obtain rfl : n1 = n0 := by omega
    exact b2
  have e0 := post_pair S T.1 (w0 0 (by decide)) hc
  have e1 := post_pair S he (w0 1 (by decide)) hc
  have e3 := post_pair S T.2.2 (w0 3 (by decide)) hc
  have p0 : W.Posted t.1 n0 0 (kindOf own second) := e0 ▸ w0 0 (by decide)
  have e6 : W.ρ t i (ans 1639 0) = highOf second ∧ W.ρ t i (ans 1639 1) = wideOf second := by
    obtain ⟨g1, g2⟩ := post_sizes S p0 (w6 0 (by decide)) (w6 1 (by decide))
    cases own <;> cases second <;> first | exact g1 (by decide) | exact g2 (by decide)
  have e7 := len_is (w6 1 (by decide)) (by rw [e6.2]; cases second <;> decide)
  have hs := tasked_low T
  have hex : e < manyOf own := by
    obtain ⟨q, p2⟩ := word_each T.1 (x' := 2) (by decide)
    obtain ⟨r, p5⟩ := word_each T.1 (x' := 5) (by decide)
    cases own
    · exact (post_words S T.1 (by cases second <;> simp [kindOf]) he p2 T.2.1 p5).1
    · obtain ⟨rfl, -⟩ := post_shared S T.1 (by cases second <;> simp [kindOf]) he p2 T.2.1 p5
      decide
  have a5 := a5 (by omega)
  have a6 := a6 (by omega)
  rw [← e0] at a5 a6
  have hs : s < highOf second / 256 := by
    unfold Kinds at hs
    cases own <;> cases second <;> simp only [kindOf, highOf, Bool.false_eq_true, ite_true, ite_false] at hs ⊢ <;> omega
  refine ⟨e0.symm, e1.symm, e3.symm, e6.1, e6.2, hs, hex, a5.trans ?_, a6.trans ?_, by rw [e6.2] at e7; omega, l4, a4, e0 ▸ a4'⟩ <;> cases own <;> cases second <;> rfl

/-- An operand of rank, slice and rows; of the step; of kind, expert, columns and step. -/
theorem rowOp_val {p : Nat} {c : Src Nat} {f : Nat → Nat → Nat → Nat} (ok : rowOp p c f = true) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) (h24 : 24 ≤ p ∧ p < 6503) {s : Nat} {second : Bool} (h2 : W.ρ t i (ans 1638 3) = s) (h3 : W.ρ t i (ans 1639 0) = highOf second) (hs : s < highOf second / 256) :
    (W.st t i).val (env k t) c = some (f (rk t) s (highOf second)) := by
  unfold rowOp at ok
  obtain ⟨tm, h6, h7⟩ := (Option.any_eq_true _ _).1 ok
  rw [Bool.and_eq_true] at h7
  have N0 := W.nx (List.getElem?_eq_getElem hi)
  rw [rd_ok N0.win N0.lt32 N0.on.2 (show rd (bankAt (W.st t i).pc) c = some tm by rw [show (W.st t i).pc = p from hpc]; exact h6)]
  have h8 : tm.eval (W.ρ t i) = tm.eval (lbσ (rk t) 0 0 s (highOf second) 0 0) := uses_eval (fun u hu => by
    have h0 : W.ρ t i 0 = rk t := (fit hi.le hp (by rw [hpc]; exact h24)).1.base 0 rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · rw [h0]; rfl
    · rw [h2]; rfl
    · rw [h3]; rfl) h7.1
  rw [h8]
  have h9 := List.all_eq_true.1 h7.2 (rk t) (List.mem_range.2 (rk_lt t))
  cases second
  · exact congrArg some (Nat.beq_eq.mp (List.all_eq_true.1 (List.all_eq_true.1 h9 (6144, 24) (.head _)) s (List.mem_range.2 hs)))
  · exact congrArg some (Nat.beq_eq.mp (List.all_eq_true.1 (List.all_eq_true.1 h9 (7168, 28) (.tail _ (.head _))) s (List.mem_range.2 hs)))
theorem stepOp_val {p : Nat} {c : Src Nat} {f : Nat → Nat} (ok : stepOp p c f = true) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hpc : W.pc t i = p) {q : Nat} (h : W.ρ t i 125089 = 4 * q) (hq : q < 14) : (W.st t i).val (env k t) c = some (f (4 * q)) := by
  unfold stepOp at ok
  obtain ⟨tm, h6, h7⟩ := (Option.any_eq_true _ _).1 ok
  rw [Bool.and_eq_true] at h7
  have N0 := W.nx (List.getElem?_eq_getElem hi)
  rw [rd_ok N0.win N0.lt32 N0.on.2 (show rd (bankAt (W.st t i).pc) c = some tm by rw [show (W.st t i).pc = p from hpc]; exact h6)]
  have h8 : tm.eval (W.ρ t i) = tm.eval (lbσ 0 0 0 0 0 0 (4 * q)) := uses_eval (fun u hu => by
    rw [List.mem_singleton.1 hu, h]; rfl) h7.1
  rw [h8, Nat.beq_eq.mp (List.all_eq_true.1 h7.2 q (List.mem_range.2 hq))]
theorem expertOp_val {p : Nat} {c : Src Nat} {own : Bool} (ok : expertOp p c own = true) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hpc : W.pc t i = p) {e : Nat} (h : W.ρ t i (ans 1638 1) = e) : (W.st t i).val (env k t) c = some (if own then 0 else e) := by
  unfold expertOp at ok
  obtain ⟨tm, h6, h7⟩ := (Option.any_eq_true _ _).1 ok
  have N0 := W.nx (List.getElem?_eq_getElem hi)
  rw [rd_ok N0.win N0.lt32 N0.on.2 (show rd (bankAt (W.st t i).pc) c = some tm by rw [show (W.st t i).pc = p from hpc]; exact h6), ← strip_eval]
  cases own
  · rw [sameT_eq h7]; simp only [Term.eval, h]; rfl
  · rw [sameT_eq h7]; rfl
theorem colOp_val {p : Nat} {c : Src Nat} {f : Nat → Nat → Nat → Nat → Nat} (ok : colOp p c f = true) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hpc : W.pc t i = p) {e q : Nat} {own second : Bool} (h0 : W.ρ t i (ans 1638 0) = kindOf own second) (h1 : W.ρ t i (ans 1638 1) = e) (h4 : W.ρ t i (ans 1639 1) = wideOf second)
    (h5 : W.ρ t i 125089 = 4 * q) (he : e < 48) (hq : q < wideOf second / 512) : (W.st t i).val (env k t) c = some (f (kindOf own second) e (wideOf second) (4 * q)) := by
  unfold colOp at ok
  obtain ⟨tm, h6, h7⟩ := (Option.any_eq_true _ _).1 ok
  rw [Bool.and_eq_true] at h7
  have N0 := W.nx (List.getElem?_eq_getElem hi)
  rw [rd_ok N0.win N0.lt32 N0.on.2 (show rd (bankAt (W.st t i).pc) c = some tm by rw [show (W.st t i).pc = p from hpc]; exact h6)]
  have h8 : tm.eval (W.ρ t i) = tm.eval (lbσ 0 (kindOf own second) e 0 0 (wideOf second) (4 * q)) := uses_eval (fun u hu => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · rw [h0]; rfl
    · rw [h1]; rfl
    · rw [h4]; rfl
    · rw [h5]; rfl) h7.1
  have hm : (kindOf own second, wideOf second) ∈ [(1, 7168), (2, 3072), (3, 7168), (4, 3072)] := by cases own <;> cases second <;> decide
  rw [h8, Nat.beq_eq.mp (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h7.2 _ hm) q (List.mem_range.2 hq)) e (List.mem_range.2 he))]

/-- Coordinates, one by one. -/
theorem coords {e : Env Nat Loc} {s : State} {c : Src Nat} {cs : List (Src Nat)} {x : Nat} {zs : List Int} (h : (c :: cs).mapM (fun a => (s.val e a).map (toInt 32)) = some zs) (hc : s.val e c = some x) (hx : x < 2 ^ 31) : ∃ zs', zs = (x : Int) :: zs' ∧ cs.mapM (fun a => (s.val e a).map (toInt 32)) = some zs' := by
  rw [List.mapM_cons, hc] at h
  obtain ⟨y, h1, h⟩ := bind_iff.1 h
  obtain ⟨ys, h2, h⟩ := bind_iff.1 h
  cases h
  simp only [Option.map_some, Option.some.injEq] at h1
  exact ⟨ys, by rw [← h1]; unfold toInt; rw [Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)], h2⟩
/-- The number that names a copy's map. -/
theorem src_val {t : Thread k} {i v x vs : Nat} {src : Src Nat} (hi : i < (W.runs t).length) (hm : (rd (bankAt (W.pc t i)) src).bind mapT = some v) (hv : W.ρ t i v = x) (hx : x < 2 ^ 24) (hs : (W.st t i).val (env k t) src = some vs) : vs = 2 ^ 42 + x := by
  obtain ⟨tm, h1, h2⟩ := Option.bind_eq_some_iff.1 hm
  have N0 := W.nx (List.getElem?_eq_getElem hi)
  rw [rd_ok N0.win N0.lt32 N0.on.2 h1] at hs
  rw [← Option.some.inj hs, (mapT_ok h2 _).2 (by rw [hv]; exact hx), hv]

/-- **The step of a copy of the weights' loader**, by its round and its place in it. -/
theorem fill_turn {c j g n q δ : Nat} {four : Bool} {w i0 : W.E} {t : Thread k} {i : Nat} {b : Access Loc W.E .unit} (F : Fills W c j g w t i i0 b) (hx : (W.pc t i, δ, four) ∈ wL ++ wscL) (hg : g = begins W c n + q) (hq : q < lenAt W c n) :
    ∃ q', q = 4 * q' + δ ∧ δ < 4 ∧ W.ρ t i 125089 = 4 * q' ∧ rnd W t i = n + 1 ∧ wp t = 5 ∧ 1712 ≤ W.pc t i ∧ W.pc t i < 1952 := by
  have hi := ev_lt F.issue
  have hp := past_of F.issue
  obtain ⟨⟨⟨a, b', v, x⟩, h2, h3, h4, h5, h6⟩, hδ, hl, hs⟩ := fills_at _ hx
  simp only at h3 h4 h5 h6 hδ hl hs
  subst h5 h6
  obtain ⟨n1, m1, m2, m3, m4, -⟩ := step_in hi hp h2 h3 h4
  obtain ⟨⟨q', hq'⟩, m5⟩ := m4 rfl
  have hst := F.step
  have hc := F.cta
  rw [hc] at m2 m3
  have hn : n1 = n := by
    have up : ∀ m, begins W c (m + 1) = begins W c m + lenAt W c m := fun _ => rfl
    have e1 : turnOf W c g = n := round_is (len_pos W c) (show begins W c n ≤ g by omega) (show g < begins W c (n + 1) by rw [up]; omega)
    have e2 : turnOf W c g = n1 := round_is (len_pos W c) (show begins W c n1 ≤ g by omega) (show g < begins W c (n1 + 1) by rw [up]; omega)
    exact e2.symm.trans e1
  subst hn
  refine ⟨q', by omega, hδ, by omega, m1, ?_, hl⟩
  have hf := (put_place F.line hi hp F.step).1
  have hj : j = 5 ∨ j = 6 := (by decide : ∀ x ∈ wL ++ wscL, ∀ y ∈ putCp, y.1 = x.1 → y.2 = 5 ∨ y.2 = 6) _ hx _ F.line rfl
  rw [ite_eq_right (by omega)] at hf; exact hf
end World
end Lachesis.MegaMoeEightGpus
