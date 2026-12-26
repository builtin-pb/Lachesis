import Kernels.FA4Causal.Assemble
import Kernels.FA4Causal.CastFlow

/-! # A row of the output: the words of its lanes make up a reckoning -/

namespace Lachesis.FA4Causal
open Front Flow Exec V

variable {k : KLaunch} {d : KDecoded} {q : Call} {runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

section
variable {c w l : Nat} {W : World}
theorem soft_there {t0 j : Nat} (hw : w < 8) (ht : t0 < W.T) (hj : j < W.n k q c t0) : (∀ i < 4, ∃ p, (⟨t0 + 1, j, 3 + i, .tcld p (128 * (w / 4) + 32 * i) 32⟩ : Entry) ∈ prog k q c W w l) ∧ ∀ i < 4, ∃ p, (⟨t0 + 1, j, if i < 3 then 9 + i else 15, .tcst p (128 * (w / 4) + 64 + 16 * i) 16⟩ : Entry) ∈ prog k q c W w l := by
  have key {g v : Nat} {p : Nat → Nat} (h : ∀ x ∈ soft W w l t0 j g v p, x ∈ prog k q c W w l) : (∀ i < 4, ∃ p, (⟨t0 + 1, j, 3 + i, .tcld p (128 * (w / 4) + 32 * i) 32⟩ : Entry) ∈ prog k q c W w l) ∧ ∀ i < 4, ∃ p, (⟨t0 + 1, j, if i < 3 then 9 + i else 15, .tcst p (128 * (w / 4) + 64 + 16 * i) 16⟩ : Entry) ∈ prog k q c W w l := by
    constructor <;> intro i hi
    · refine ⟨p i, h _ ?_⟩; unfold soft; interval_cases i <;> mm
    · refine ⟨p (if i < 3 then 5 + i else 9), h _ ?_⟩; unfold soft; interval_cases i <;> mm
  have hin := fun (x : Entry) (h : x ∈ part0 k q c W w l t0 j) => in0 (l := l) hw ht (x := x) (.inl ⟨j, hj, h⟩)
  unfold part0 at hin; dsimp only at hin
  by_cases h0 : j = 0
  · subst h0; rw [ite_eq_left rfl] at hin; exact key fun x hx => hin x (.tail _ hx)
  · rw [ite_eq_right h0] at hin; exact key hin
theorem out_there {t0 us : Nat} (hw : 8 ≤ w ∧ w < 12) (ht : t0 < W.T) (hu : us < 2) : ∀ i < 8, ∃ p, (⟨t0 + 1, W.n k q c t0, 50 * us + 7 + 3 * i, .tcld p (256 + 128 * us + 16 * i) 16⟩ : Entry) ∈ prog k q c W w l := by
  intro i hi
  interval_cases us
  · refine ⟨([5048, 5084, 5133, 5169, 5218, 5254, 5303, 5339] : List Nat).getD i 0, in8 hw ht (.inr (.inl ?_))⟩
    unfold layOut; simp only [List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]; interval_cases i <;> mm
  · refine ⟨([5404, 5440, 5489, 5525, 5574, 5610, 5659, 5695] : List Nat).getD i 0, in8 hw ht (.inr (.inr (.inl ?_)))⟩
    unfold layOut; simp only [List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]; interval_cases i <;> mm
end

/-- The words of a load of cells, and of a store. -/
theorem Fits.load {c w l m site a n e : Nat} {r : Rec} {ws : List Nat} (h : Fits k q c w l m (.tcld site a n) r ws) (he : e < n) : ∃ fp v u, (r.unit[0]?).bind (·[e]?) = some ⟨fp, .read .weak (.feed .tmem) v⟩ ∧ ws[e]? = some u ∧ Gave v u := by
  cases h with
  | @tcld _ _ _ told vs ws hv hn h =>
  have h1 : vs[e]? = some vs[e] := List.getElem?_eq_getElem (by omega)
  obtain ⟨u, hu, hg⟩ := h e _ h1
  have h2 : (rowCells c w l a n)[e]? = some (.cell c (32 * (w % 4) + l) (a + e)) := by unfold rowCells; rw [List.getElem?_map, List.getElem?_range he]; rfl
  refine ⟨[.cell c (32 * (w % 4) + l) (a + e)], vs[e], u, ?_, hu, hg⟩
  simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map]
  rw [(List.getElem?_zip_eq_some (z := (_, vs[e]))).2 ⟨h2, h1⟩]; rfl
theorem Fits.store {c w l m site a n e : Nat} {r : Rec} {ws : List Nat} (h : Fits k q c w l m (.tcst site a n) r ws) (he : e < n) : ∃ fp u, (r.unit[0]?).bind (·[e]?) = some ⟨fp, .write .weak (u % 2 ^ 32)⟩ ∧ ws[e]? = some u := by
  cases h with
  | @tcst _ _ _ told ws hn =>
  have h1 : ws[e]? = some ws[e] := List.getElem?_eq_getElem (by omega)
  have h2 : (rowCells c w l a n)[e]? = some (.cell c (32 * (w % 4) + l) (a + e)) := by unfold rowCells; rw [List.getElem?_map, List.getElem?_range he]; rfl
  refine ⟨[.cell c (32 * (w % 4) + l) (a + e)], ws[e], ?_, h1⟩
  simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map]
  rw [(List.getElem?_zip_eq_some (z := (_, ws[e] % 2 ^ 32))).2 ⟨h2, by rw [List.getElem?_map, h1]; rfl⟩]; rfl

theorem G_of_mod {o : Lachesis.Float.Arith} {xs : List Nat} {w : Nat} (h : G o (xs.map (· % 2 ^ 32)) w) : G o xs w := by
  have e : (AluOp.flt o Lachesis.Float.f32 1 .rn false false).lanes (xs.map (· % 2 ^ 32)) = (AluOp.flt o Lachesis.Float.f32 1 .rn false false).lanes xs := by
    simp only [AluOp.lanes, List.range_one, List.map_cons, List.map_nil, List.map_map]
    rw [show ((fun x => Lachesis.Float.f32.ex false (x / 2 ^ (0 * Lachesis.Float.f32.bits))) ∘ fun x => x % 2 ^ 32) = fun x => Lachesis.Float.f32.ex false (x / 2 ^ (0 * Lachesis.Float.f32.bits)) from funext fun x => ?_]
    simp only [Function.comp, Nat.zero_mul, pow_zero, Nat.div_one]; exact Lachesis.Float.f32_ex_mod ..
  unfold G at h ⊢
  simpa only [AluOp.gives, AluOp.unspec, AluOp.apply, e] using h
theorem holds_of_mod {o : Lachesis.Float.Fn} {b : Bool} {x r : Nat} (h : Lachesis.Float.Holds o b [x % 2 ^ 32] r) : Lachesis.Float.Holds o b [x] r := by
  unfold Lachesis.Float.Holds at h ⊢; simpa only [List.map_cons, List.map_nil, ex_mod] using h

/-! What the tables name, entry by entry. -/
section
variable {n j : Nat} {w : Table0} {w8 : Table8} {us : Nat}
theorem at_scale (hj : j ≠ n) : words0 n w j 7 = [w.scale j] := by unfold words0; rw [ite_eq_right hj]; rfl
theorem at_sum : words0 n w n 0 = [w.sum (n - 1)] := by unfold words0; simp
theorem at_top : words0 n w n 1 = [w.top (n - 1)] := by unfold words0; simp
theorem at_cell (hj : j ≠ n) {i : Nat} (hi : i < 4) : words0 n w j (if i < 3 then 9 + i else 15) = (List.range 16).map fun e => w.cell j (16 * i + e) := by
  unfold words0; rw [ite_eq_right hj]; interval_cases i <;> rfl
theorem at8_scale (hj : j ≠ n) (hu : us < 2) : words8 n w8 j (50 * us + 1) = [w8.scale us j] := by
  unfold words8; dsimp only; rw [ite_eq_right hj, show (50 * us + 1) / 50 = us by omega, show (50 * us + 1) % 50 = 1 by omega]; rfl
theorem at8_vote (hj : j ≠ n) (hu : us < 2) : words8 n w8 j (50 * us + 3) = [if below1 (w8.scale us j) then 1 else 0] := by
  unfold words8; dsimp only; rw [ite_eq_right hj, show (50 * us + 3) / 50 = us by omega, show (50 * us + 3) % 50 = 3 by omega]; rfl
theorem at8_old (hj : j ≠ n) (hu : us < 2) {i : Nat} (hi : i < 8) : words8 n w8 j (50 * us + 5 + 2 * i) = (List.range 16).map fun e => w8.old us j (16 * i + e) := by
  unfold words8; dsimp only
  rw [ite_eq_right hj, show (50 * us + 5 + 2 * i) / 50 = us by omega, show (50 * us + 5 + 2 * i) % 50 = 5 + 2 * i by omega, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show (5 + 2 * i - 5) / 2 = i by omega]
theorem at8_new (hj : j ≠ n) (hu : us < 2) {i : Nat} (hi : i < 8) : words8 n w8 j (50 * us + 6 + 2 * i) = (List.range 16).map fun e => w8.new us j (16 * i + e) := by
  unfold words8; dsimp only
  rw [ite_eq_right hj, show (50 * us + 6 + 2 * i) / 50 = us by omega, show (50 * us + 6 + 2 * i) % 50 = 6 + 2 * i by omega, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), show (6 + 2 * i - 5) / 2 = i by omega]
theorem at8_sum (hu : us < 2) : words8 n w8 n (50 * us + 1) = [w8.sum us] := by
  unfold words8; dsimp only; rw [ite_eq_left rfl, ite_eq_right (by omega), show (50 * us + 1) / 50 = us by omega, show (50 * us + 1) % 50 = 1 by omega]; rfl
theorem at8_top (hu : us < 2) : words8 n w8 n (50 * us + 2) = [w8.top us] := by
  unfold words8; dsimp only; rw [ite_eq_left rfl, ite_eq_right (by omega), show (50 * us + 2) / 50 = us by omega, show (50 * us + 2) % 50 = 2 by omega]; rfl
theorem at8_out (hu : us < 2) {i : Nat} (hi : i < 8) : words8 n w8 n (50 * us + 7 + 3 * i) = (List.range 16).map fun e => w8.out us (16 * i + e) := by
  unfold words8; dsimp only
  rw [ite_eq_left rfl, ite_eq_right (by omega), show (50 * us + 7 + 3 * i) / 50 = us by omega, show (50 * us + 7 + 3 * i) % 50 = 7 + 3 * i by omega, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show (7 + 3 * i - 7) / 3 = i by omega]
end

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q runs runs H P Q ts F' z) {t s g : Thread k}
include W

/-- The softmax scale is one word. -/
theorem sc_arg : V.sc k = k.arg 9 := by
  have h9 : (pars[9]?).map (·.size) = some 4 := by decide
  obtain ⟨v, hv, hv4⟩ := Option.map_eq_some_iff.1 h9
  have h1 : (v, k.arg 9) ∈ d.params.zip k.args := by
    have hl : 9 < k.args.length := by
      rw [W.set.admits.args, W.set.params]; decide
    refine List.mem_of_getElem? (i := 9) (List.getElem?_zip_eq_some.2 ⟨by rw [W.set.params]; exact hv, ?_⟩)
    rw [List.getElem?_eq_getElem hl]; simp [KLaunch.arg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
  have h2 : k.arg 9 < 256 ^ v.size := W.set.admits.sizes _ _ h1
  rw [hv4] at h2
  unfold V.sc Nat.field; rw [pow_zero, Nat.div_one]; exact Nat.mod_eq_of_lt (by simpa using h2)

/-- **A row of the output comes about as `Reckons` says.** -/
theorem row_reckoned (hX : (k.prog d).Executes runs H) (hP : ∀ t, P t = runs t) (hD : Done k d runs F' z) {t0 us r e1 L : Nat} (ht0 : t0 < (wld runs t).T) (hne : runs t ≠ []) (hL : L = (wld runs t).block k t.1 t0) (hu : us < 2) (hr : r < 128) (he : e1 < q.dimV) (hq : q.row0 L + 128 * us + r < q.queries)
    (hs : s.1 = t.1) (hsw : wp s = 4 * us + r / 32) (hsl : ln s = r % 32) (hg : g.1 = t.1) (hgw : wp g = 8 + r / 32) (hgl : ln g = r % 32)
    {Z0 : Nat → Table0} (hZ0 : Words0 k q runs P ts s Z0) {Z8 : Nat → Table8} (hZ8 : Words8 k q runs P ts g Z8) {X O : Nat → Nat → Nat} (C : Cells_ k d q runs P ts F' s g L ((wld runs t).n k q t.1 t0) t0 us r X O) :
    Reckons k d q (q.row0 L + 128 * us + r) e1 (q.tileH L) (q.tileB L) (halfOf ((Z8 t0).word us) e1) ((Z8 t0).lse us) := by
  have hdim : e1 < 128 := by have := W.set.host.sizes; omega
  have hbL : L < q.nblocks := by
    obtain ⟨r, hr⟩ : ∃ r, (runs t)[0]? = some r := by cases h : runs t with | nil => exact (hne h).elim | cons r rs => exact ⟨r, rfl⟩
    exact hL ▸ W.blk hr ht0
  have e1s : wld runs s = wld runs t := wd_c (congrArg Fin.val hs)
  have e1g : wld runs g = wld runs t := wd_c (congrArg Fin.val hg)
  have hFs := (hD.over s (hD.all t s hs.symm hne)).1
  have hFg := (hD.over g (hD.all t g hg.symm hne)).1
  obtain ⟨hH, hN⟩ := hZ0
  obtain ⟨hH8, hN8⟩ := hZ8
  have h0 := hH t0 (by rw [e1s]; exact ht0)
  have h8 := hH8 t0 (by rw [e1g]; exact ht0)
  have hn1 : 1 ≤ (wld runs t).n k q t.1 t0 := n_pos t0
  have hrw : rw_ (wp s) (ln s) = 128 * us + r := by unfold rw_ rowOf; omega
  rw [e1s, hs, hrw, ← hL] at h0
  have hn : visits q (q.row0 L + 128 * us + r) = (wld runs t).n k q t.1 t0 := by rw [Nat.add_assoc, visits_eq W.set hbL (by omega), hL]; rfl
  generalize hnn : (wld runs t).n k q t.1 t0 = n at *
  -- the scores that the lane loaded
  have hx : ∀ j < n, ∀ m < 128, (Z0 t0).x j m = X j m := fun j hj m hm => by
    obtain ⟨p, hen⟩ := (soft_there (k := k) (q := q) (c := s.1) (w := wp s) (l := ln s) (W := wld runs s) (t0 := t0) (j := j) (by omega) (by rw [e1s]; exact ht0) (by rw [e1s, hs, hnn]; exact hj)).1 (m / 32) (by omega)
    obtain ⟨i1, m1, r1, s1, f1⟩ := W.fits hN hFs hen rfl
    simp only [Nat.add_sub_cancel, e1s, hs, hnn] at f1
    obtain ⟨fp, v, u, h1, h2, h3⟩ := Fits.load f1 (e := m % 32) (by omega)
    have hv := C.seen j hj (m / 32) (by omega) (m % 32) (by omega) v ⟨_, _, _, _, _, _, _, s1, rfl, rfl, h1⟩
    have := h3 _ hv
    unfold words0 at h2
    rw [ite_eq_right (by omega), ite_eq_left (by omega), List.getElem?_map, List.getElem?_range (by omega)] at h2
    simp only [Option.map_some, Option.some.injEq] at h2
    rw [show 32 * (3 + m / 32 - 3) + m % 32 = m by omega] at h2
    rw [h2, this, show 32 * (m / 32) + m % 32 = m by omega, Nat.mod_eq_of_lt (C.small j m).1]
  -- the words that were handed on
  have hsc : ∀ j, 1 ≤ j → j < n → (Z8 t0).scale us j = (Z0 t0).scale j % 2 ^ 32 := fun j h1 hj => by
    obtain ⟨v, a1, a2⟩ := W.word_on hX hD ht0 hne hu hr hs hsw hsl hg hgw hgl hN hN8 (top := false) h1 (by rw [hnn]; omega) (by simp)
    simp only [Bool.false_eq_true, ↓reduceIte, hnn, e1s, e1g, hs, hg, hj] at a1 a2
    rw [at_scale (by omega)] at a1; rw [at8_scale (by omega) hu] at a2
    simp only [List.cons.injEq, and_true] at a1 a2; rw [a2, a1]
  have hsum : (Z8 t0).sum us = (Z0 t0).sum (n - 1) % 2 ^ 32 := by
    obtain ⟨v, a1, a2⟩ := W.word_on hX hD ht0 hne hu hr hs hsw hsl hg hgw hgl hN hN8 (top := false) hn1 (by rw [hnn]) (by simp)
    simp only [Bool.false_eq_true, ↓reduceIte, hnn, e1s, e1g, hs, hg, Nat.lt_irrefl] at a1 a2
    rw [at_sum] at a1; rw [at8_sum hu] at a2
    simp only [List.cons.injEq, and_true] at a1 a2; rw [a2, a1]
  have htop : (Z8 t0).top us = (Z0 t0).top (n - 1) % 2 ^ 32 := by
    obtain ⟨v, a1, a2⟩ := W.word_on hX hD ht0 hne hu hr hs hsw hsl hg hgw hgl hN hN8 (top := true) hn1 (by rw [hnn]) (fun _ => hnn.symm)
    simp only [↓reduceIte, hnn, e1s, e1g, hs, hg] at a1 a2
    rw [at_top] at a1; rw [at8_top hu] at a2
    simp only [List.cons.injEq, and_true] at a1 a2; rw [a2, a1]
  -- the sums, scaled or left
  have hV : ∀ j, 1 ≤ j → j < n → ∃ Vj : Nat → Nat, ((∀ i < 8, ∀ e < 16, Stored k q runs P ts F' g (t0 + 1, j, 50 * us + 6 + 2 * i) e (Vj (16 * i + e))) ∨ (∃ p, (⟨t0 + 1, j, 50 * us + 3, .vote p false⟩ : Entry) ∈ prog k q g.1 (wld runs g) (wp g) (ln g)) ∧ ∀ c < 128, Vj c = O (j - 1) c) ∧
      ∀ c < 128, Rescaled ((Z0 t0).scale j) (O (j - 1) c) (Vj c) := fun j h1 hj => by
    obtain ⟨hot, p, hvo, hsc'⟩ := scale_there (k := k) (q := q) (c := g.1) (w := wp g) (l := ln g) (W := wld runs g) (t0 := t0) (j := j) (us := us) (by omega) (by rw [e1g]; exact ht0) h1 (by rw [e1g, hg, hnn]; exact hj) hu
    cases hot with
    | false =>
      refine ⟨O (j - 1), .inr ⟨⟨p, hvo⟩, fun _ _ => rfl⟩, fun c hc => .inr ⟨rfl, ?_⟩⟩
      have hc0 := W.cold hN8 hFg hvo
      simp only [e1g, hg, hnn] at hc0
      rw [at8_vote (by omega) hu, hsc j h1 hj, below1_mod] at hc0
      cases hb : below1 ((Z0 t0).scale j)
      · rfl
      · rw [hb] at hc0; simp at hc0
    | true =>
      have hnew : ∀ c < 128, G .mul [O (j - 1) c, (Z0 t0).scale j] ((Z8 t0).new us j c) := fun c hc => by
        obtain ⟨p0, p1, hld, -⟩ := hsc' rfl (c / 16) (by omega)
        obtain ⟨i1, m1, r1, s1, f1⟩ := W.fits hN8 hFg hld rfl
        simp only [Nat.add_sub_cancel, e1g, hg, hnn] at f1
        rw [at8_old (by omega) hu (by omega)] at f1
        obtain ⟨fp, v, u, a1, a2, a3⟩ := Fits.load f1 (e := c % 16) (by omega)
        have hv := a3 _ (C.taken j h1 hj (c / 16) (by omega) (c % 16) (by omega) v ⟨_, _, _, _, _, _, _, s1, rfl, rfl, a1⟩)
        rw [List.getElem?_map, List.getElem?_range (by omega)] at a2
        simp only [Option.map_some, Option.some.injEq] at a2
        rw [show 16 * (c / 16) + c % 16 = c by omega] at a2 hv
        have := h8.times us j c hc
        rw [a2, hv, hsc j h1 hj] at this
        exact G_of_mod (xs := [O (j - 1) c, (Z0 t0).scale j]) this
      refine ⟨fun c => (Z8 t0).new us j c % 2 ^ 32, .inl fun i hi e he => ?_, fun c hc => .inl ?_⟩
      · obtain ⟨p0, p1, -, hst⟩ := hsc' rfl i hi
        obtain ⟨i1, m1, r1, s1, f1⟩ := W.fits hN8 hFg hst rfl
        simp only [Nat.add_sub_cancel, e1g, hg, hnn] at f1
        rw [at8_new (by omega) hu hi] at f1
        obtain ⟨fp, u, a1, a2⟩ := Fits.store f1 (e := e) he
        rw [List.getElem?_map, List.getElem?_range he] at a2
        simp only [Option.map_some, Option.some.injEq] at a2
        exact ⟨_, _, _, _, _, _, _, _, s1, rfl, rfl, a1, by dsimp only; rw [a2, Nat.mod_mod]⟩
      · have := hnew c hc
        dsimp only; rw [Nat.mod_eq_of_lt (G_lt this)]; exact this
  choose! V hV1 hV2 using hV
  have hO := C.sums (fun j c => (Z0 t0).cell j c % 2 ^ 32) V (fun j hj i hi e he => by
    obtain ⟨p, hen⟩ := (soft_there (k := k) (q := q) (c := s.1) (w := wp s) (l := ln s) (W := wld runs s) (t0 := t0) (j := j) (by omega) (by rw [e1s]; exact ht0) (by rw [e1s, hs, hnn]; exact hj)).2 i hi
    obtain ⟨i1, m1, r1, s1, f1⟩ := W.fits hN hFs hen rfl
    simp only [Nat.add_sub_cancel, e1s, hs, hnn] at f1
    rw [at_cell (by omega) hi] at f1
    obtain ⟨fp, u, a1, a2⟩ := Fits.store f1 (e := e) he
    rw [List.getElem?_map, List.getElem?_range he] at a2
    simp only [Option.map_some, Option.some.injEq] at a2
    exact ⟨_, _, _, _, _, _, _, _, s1, rfl, rfl, a1, by rw [a2, Nat.mod_mod]⟩) fun j h1 hj => hV1 j h1 hj
  -- the sums that are laid out
  have hlast : ∀ c < 128, (Z8 t0).out us c = O (n - 1) c := fun c hc => by
    obtain ⟨p, hen⟩ := out_there (k := k) (q := q) (c := g.1) (w := wp g) (l := ln g) (W := wld runs g) (t0 := t0) (us := us) (by omega) (by rw [e1g]; exact ht0) hu (c / 16) (by omega)
    obtain ⟨i1, m1, r1, s1, f1⟩ := W.fits hN8 hFg hen rfl
    simp only [Nat.add_sub_cancel, e1g, hg, hnn] at f1
    rw [at8_out hu (by omega)] at f1
    obtain ⟨fp, v, u, a1, a2, a3⟩ := Fits.load f1 (e := c % 16) (by omega)
    have hv := a3 _ (C.last (c / 16) (by omega) (c % 16) (by omega) v ⟨_, _, _, _, _, _, _, s1, by simp only [Entry.place, e1g, hg, hnn], rfl, a1⟩)
    rw [List.getElem?_map, List.getElem?_range (by omega)] at a2
    simp only [Option.map_some, Option.some.injEq] at a2
    rw [show 16 * (c / 16) + c % 16 = c by omega] at a2 hv
    rw [a2, hv, Nat.mod_eq_of_lt (C.small _ _).2]
  have hkey : ∀ j m, keyOf q (q.row0 L + 128 * us + r) j m = q.key0 L j + (m : Int) := fun j m => by
    unfold keyOf Call.key0; rw [Nat.add_assoc, reachOf_eq W.set hbL (by omega)]
  have hmask : maskOf q L (128 * us + r) = masked q (q.row0 L + 128 * us + r) := by funext j m x; unfold maskOf; rw [Nat.add_assoc]
  have hhalf : ∀ j m, bits ((Z0 t0).cell j (m / 2) % 2 ^ 32) (16 * (m % 2)) 16 = halfOf ((Z0 t0).cell j) m := fun j m => by rw [bits_mod (Nat.mod_lt _ (by decide))]; rfl
  rw [hmask] at h0
  unfold Reckons
  rw [hn, ← W.sc_arg]
  refine ⟨(Z0 t0).x, ⟨(Z0 t0).top, (Z0 t0).shift, (Z0 t0).scale, (Z0 t0).sum, fun j => O j e1, (Z0 t0).prob, fun j => halfOf ((Z0 t0).cell j)⟩, fun j hj m hm => ?_, ?_, ?_⟩
  · rw [hx j hj m hm, hkey]; exact C.scores j hj m hm
  · refine ⟨h0.first, fun j hj => ?_, fun j hj m hm => ?_, h0.sum0, fun j hj => ?_, ?_, fun j hj => ?_⟩
    · have := (h0.next (j + 1) (by omega) hj).1
      rwa [Nat.add_sub_cancel] at this
    · rcases Nat.eq_zero_or_pos j with rfl | h1
      · exact h0.weigh m hm
      · exact (h0.next j h1 hj).2.1 m hm
    · have := (h0.next (j + 1) (by omega) hj).2.2
      rwa [Nat.add_sub_cancel] at this
    · have := hO 0 (by omega) e1 hdim
      rw [ite_eq_left rfl] at this
      simp only [hhalf, hkey] at this ⊢; exact this
    · refine ⟨V (j + 1) e1, ?_, ?_⟩
      · have := hV2 (j + 1) (by omega) hj e1 hdim
        rwa [Nat.add_sub_cancel] at this
      · have := hO (j + 1) hj e1 hdim
        rw [ite_eq_right (by omega)] at this
        simp only [hhalf, hkey] at this ⊢; exact this
  · obtain ⟨r0, b1, b2⟩ := h8.quot us hu
    obtain ⟨v, b3, b4⟩ := b2 e1 hdim
    rw [hlast e1 hdim] at b3
    obtain ⟨y, g0, a, h, c1, c2, c3, c4, c5⟩ := h8.log us hu
    rw [hsum, nonzero_mod] at b1 c5; rw [hsum] at c2
    rw [htop] at c1
    refine ⟨⟨r0, v, ?_, b3, b4⟩, y, g0, a, h, ?_, holds_of_mod c2, c3, c4, c5⟩
    · dsimp only; split at b1
      · rw [ite_eq_left ‹_›]; exact holds_of_mod b1
      · rw [ite_eq_right ‹_›]; exact b1
    · have := G_mod c1
      simp only [List.map_cons, List.map_nil, Nat.mod_mod] at this
      exact G_of_mod (o := .mul) (xs := [FA4Causal.V.sc k, (Z0 t0).top (n - 1)]) this
end Play
end Lachesis.FA4Causal
