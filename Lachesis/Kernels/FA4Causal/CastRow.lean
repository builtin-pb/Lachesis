import Kernels.FA4Causal.CastLast
import Kernels.FA4Causal.Feed

/-! # The scores and the sums, block by block -/

namespace Lachesis.FA4Causal
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

/-- Unit read number `e` of the load of Tensor Memory at place `pl` returned `v`. -/
def Loaded (k : KLaunch) (q : Call) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Item)) (F' : Thread k → List Item) (t : Thread k) (pl : Place) (e : Nat) (v : Val) : Prop :=
  ∃ x i rc fp s a n, Seen k q runs P ts F' t i x rc ∧ x.place = pl ∧ x.act = .tcld s a n ∧ (rc.unit[0]?).bind (·[e]?) = some ⟨fp, .read .weak (.feed .tmem) v⟩
/-- Unit write number `e` of the store to Tensor Memory at place `pl` stores `v`, the low 32 bits of a register. -/
def Stored (k : KLaunch) (q : Call) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Item)) (F' : Thread k → List Item) (t : Thread k) (pl : Place) (e v : Nat) : Prop :=
  ∃ x i rc fp s a n w, Seen k q runs P ts F' t i x rc ∧ x.place = pl ∧ x.act = .tcst s a n ∧ (rc.unit[0]?).bind (·[e]?) = some ⟨fp, .write .weak w⟩ ∧ v = w % 2 ^ 32

theorem chain {α : Type} {n : Nat} {R : Nat → α → α → Prop} {S : Nat → α → Prop} (a0 : α) (h : ∀ i < n, ∀ a, (if i = 0 then a = a0 else S (i - 1) a) → ∃ b, S i b ∧ R i a b) : ∃ f : Nat → α, ∀ i < n, S i (f i) ∧ R i (if i = 0 then a0 else f (i - 1)) (f i) := by
  classical
  induction n with
  | zero => exact ⟨fun _ => a0, fun _ h => by omega⟩
  | succ n ih =>
    obtain ⟨f, hf⟩ := ih fun i hi => h i (by omega)
    obtain ⟨b, h1, h2⟩ := h n (by omega) (if n = 0 then a0 else f (n - 1)) (by
      split
      · rfl
      · exact (hf (n - 1) (by omega)).1)
    refine ⟨fun i => if i = n then b else f i, fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h3 | rfl
    · dsimp only
      rw [ite_eq_right (show ¬i = n by omega), ite_eq_right (show ¬i - 1 = n by omega)]
      exact hf i h3
    · dsimp only
      rw [ite_eq_left rfl]
      refine ⟨h1, ?_⟩
      by_cases h0 : i = 0
      · rw [ite_eq_left h0] at h2 ⊢; exact h2
      · rw [ite_eq_right h0] at h2 ⊢; rw [ite_eq_right (show ¬i - 1 = i by omega)]; exact h2

theorem plate_at {c a r p i : Nat} (h : (plate c a)[i]? = some (.cell c r p)) : r < 128 ∧ a ≤ p ∧ p < a + 128 ∧ i = 128 * r + (p - a) := by
  have hl : (plate c a).length = 16384 := by unfold plate; simp [List.length_flatMap]
  have h1 : i < 16384 := hl ▸ (List.getElem?_eq_some_iff.1 h).1
  have h2 := plate_get (c := c) (a := a) (r := i / 128) (m := i % 128) (by omega) (Nat.mod_lt _ (by decide))
  rw [Nat.div_add_mod, h] at h2
  simp only [Option.some.injEq, Loc.cell.injEq, true_and] at h2
  omega

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q pre runs H P Q ts F' z) {t u v : Thread k} {i i' j j' m n p c g h r s t1 : Nat} {x x' xa : Item} {rc : Rec} {e e' i0 i1 a b f w : E} {y y' : Ev Loc} {en en' : Entry} {op op' : AsyncOp} {b1 b2 : Access Loc E .unit} {A B B' N : Nat} {fp : Fp}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k q runs P ts F' H
set_option quotPrecheck false in
local notation "Celt" => Cel k q runs P ts F' H
set_option quotPrecheck false in
local notation "Tim" => Tim_ k q runs P ts F' H c
set_option quotPrecheck false in
local notation "Hold" => CellHolds k q runs P ts F' H c
set_option quotPrecheck false in
local notation "G_" j => 1000 * ((world runs c).K k q c t1 + t1 + j + 10)

variable (hP : ∀ t, P t = runs t) (hX : (k.prog d).Executes runs H)
include hP

/-- A cell holds one value. -/
theorem holds_one {v v' : Nat} (h : Hold r p B v) (h' : Hold r p B v') : v = v' := by
  obtain ⟨a, A, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  obtain ⟨b, A', g1, g2, g3, g4, g5, g6, g7, g8⟩ := h'
  have e1 := h8 b A' g1 g2 g3 g5
  have e2 := g8 a A h1 h2 h3 h5
  have hs : H.SameUnit a b := by
    by_contra hs
    rcases W.time_order hP h1 g1 h2 g2 h3 hs h5 g5 with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  obtain rfl := W.one_write h1 h4 g4 h3 g3 hs
  obtain ⟨N, i, e3, e4, rfl⟩ := h7
  obtain ⟨N', i', e5, e6, rfl⟩ := g7
  rw [e3] at e5; cases e5
  have wr {i0 : E} {b1 : Access Loc E .unit} (he : H.ev a = .unit i0 b1) : b1.op.writes = true := by simpa [Exec.Writes, acc?, he] using h3
  have pl {i0 : E} {b1 : Access Loc E .unit} {a0 : Nat} (he : H.ev a = .unit i0 b1) (hf : b1.fp = plate c a0) : i = i' := by
    simp only [Exec.fp, he, hf] at e4 e6
    have := plate_at e4; have := plate_at e6; omega
  have sg {i0 : E} {b1 : Access Loc E .unit} (he : H.ev a = .unit i0 b1) (hf : b1.fp = [.cell c r p]) : i = i' := by
    simp only [Exec.fp, he, hf] at e4 e6
    rcases i with _ | i <;> rcases i' with _ | i' <;> simp at e4 e6; rfl
  have : i = i' := by
    obtain ⟨i9, b9, h9⟩ := h2
    cases h1 with
    | grant D => rw [D.ev] at h9; cases h9
    | free D => rw [D.ev] at h9; cases h9
    | score D he _ _ _ _ _ _ _ _ hf => exact pl he hf
    | prob D he _ _ _ _ _ _ _ _ hb => have := wr he; rw [hb] at this; cases this
    | sum D he _ _ _ _ _ _ _ _ _ hf => exact pl he hf
    | ld D he => exact sg he rfl
    | st D he => exact sg he rfl
    | again D he _ _ _ _ _ _ _ _ _ _ hf => exact sg he hf
    | out D he => exact sg he rfl
  rw [this]

include hX
variable (hl : Lead runs t) (hc : t.1.val = c) (hF : F' t = []) (ht : t1 < (world runs c).T) (hh : h < 2)
include hl hc hF ht hh

/-- **One product of a block's scores.** -/
theorem score_prod (hj : j < (world runs c).n k q c t1) (hi : i < 8) (C : Nat → Nat → Nat) (hC : i ≠ 0 → ∀ r < 128, ∀ m < 128, Hold r (128 * h + m) ((G_ j) + (100 + (sAt j h + i))) (C r m)) :
    ∃ C' : Nat → Nat → Nat, (∀ r < 128, ∀ m < 128, Hold r (128 * h + m) ((G_ j) + (100 + (sAt j h + i)) + 1) (C' r m)) ∧ ∀ r < 128, ∀ m < 128, let L := (world runs c).block k c t1
      Dots (fun f => cell k d q .q ((q.row0 L + 128 * h + r : Nat) : Int) (16 * i + f) (q.tileH L) (q.tileB L)) (fun f => cell k d q .k (q.key0 L j + ((m : Nat) : Int)) (16 * i + f) (q.tileH L) (q.tileB L)) (if i = 0 then 0 else C r m) (C' r m) := by
  subst hc
  obtain ⟨i', mm, rc, hs⟩ := W.seen_all hF (all_score (k := k) (q := q) (c := t.1) (Wo := wld runs t) hl.1 hl.2 ht hj hh hi)
  obtain ⟨U, h0, hu, hU⟩ : ∃ U, rc.own[0]? = some [.issue (.mma (128 * h) (128, 128))] ∧ rc.unit[0]? = some U ∧ Product t.1 (128 * h) (rowsOf t.1 (qAt h) i) (rowsOf t.1 (kAt (2 * ((wld runs t).K k q t.1 t1 + j) % 3)) i) false (decide (i ≠ 0)) U := by
    have hd := hs.is; unfold Is at hd; cases hd with | scores hU => exact ⟨_, rfl, rfl, hU⟩
  obtain ⟨i0, eA, eB, w, jA, jB, vA, vB, N, D, KA, KB, hw, vC, hvC, hdots⟩ := W.prod_ev hX hs h0 hu hU
  have hT {e : E} {b1 : Access Loc E .unit} (he : H.ev e = .unit i0 b1) : Tim_ k q runs P ts F' H t.1 e (1000 * ((world runs t.1).K k q t.1 t1 + t1 + j + 10) + (100 + (sAt j h + i))) :=
    ⟨t, _, _, _, _, _, D, he, rfl, (tau_12 hl.1 ht).symm⟩
  obtain ⟨NA, hA1, hA2⟩ := W.fed_q rfl rfl KA
  obtain ⟨NB, hB1, hB2⟩ := W.fed_k rfl rfl KB
  have rv {e : E} {fp : Fp} {o : Use .unit} {v : Val} (he : H.ev e = .unit i0 ⟨fp, .read .weak o v⟩) : H.rv e = v := by simp [Exec.rv, acc?, he, Op.rv?]
  rw [rv KA.ev] at hA1; rw [rv KB.ev] at hB1
  obtain ⟨NC, hNC, hNC'⟩ : ∃ NC, (decide (i ≠ 0) = true → vC = .num NC) ∧ (i ≠ 0 → ∀ r < 128, ∀ m < 128, cut 32 NC (128 * r + m) = C r m) := by
    by_cases h9 : i = 0
    · exact ⟨0, fun h => by simp [h9] at h, fun h => (h h9).elim⟩
    obtain ⟨eC, hC'⟩ := hvC (by simpa using h9)
    have hfp : H.fp eC = plate t.1 (128 * h) := by simp only [Exec.fp, hC']
    have hr : H.Reads eC := by simp [Exec.Reads, acc?, hC', Op.reads]
    obtain ⟨M, h1, -, h2⟩ := W.got hr fun l hl => by
      rw [hfp] at hl
      obtain ⟨r, hr', m, hm, rfl⟩ := in_plate.1 hl
      exact ⟨_, _, _, _, rfl, fun w hrf => W.reads_ hP ⟨_, _, hC'⟩ hr (hT hC') rfl (hC h9 r hr' m hm) hrf⟩
    refine ⟨M, fun _ => (rv hC').symm.trans h1, fun _ r hr' m hm => h2 _ _ _ _ _ (by rw [hfp]; exact plate_get hr' hm) fun w hrf => W.reads_ hP ⟨_, _, hC'⟩ hr (hT hC') rfl (hC h9 r hr' m hm) hrf⟩
  refine ⟨fun r m => cut 32 N (128 * r + m), fun r hr m hm => ?_, fun r hr m hm => ?_⟩
  · refine W.holds_of hP ⟨_, _, hw⟩ (by simp [Exec.Writes, acc?, hw, Op.writes]) (hT hw) ⟨N, 128 * r + m, by simp [Exec.wv, acc?, hw], by simp only [Exec.fp, hw]; exact plate_get hr hm, rfl⟩
  · have h1 := hdots NA NB NC hA1 hB1 hNC r hr m hm
    intro L v hv
    refine h1 v ?_
    rw [← hv]
    congr 1
    · exact Subtype.ext (List.map_congr_left fun f hf => hA2 r hr f (List.mem_range.1 hf))
    · exact Subtype.ext (List.map_congr_left fun f hf => hB2 m hm f (List.mem_range.1 hf))
    · by_cases h9 : i = 0
      · simp [h9]
      · rw [ite_eq_left (by simpa using h9), ite_eq_right h9]; exact hNC' h9 r hr m hm

/-- **A block's scores.** -/
theorem score_all (hj : j < (world runs c).n k q c t1) : ∃ X : Nat → Nat → Nat, (∀ r < 128, ∀ m < 128, Hold r (128 * h + m) ((G_ j) + (100 + (sAt j h + 7)) + 1) (X r m)) ∧ ∀ r < 128, ∀ m < 128, let L := (world runs c).block k c t1
      Eight (fun f => cell k d q .q ((q.row0 L + 128 * h + r : Nat) : Int) f (q.tileH L) (q.tileB L)) (fun f => cell k d q .k (q.key0 L j + ((m : Nat) : Int)) f (q.tileH L) (q.tileB L)) 0 (X r m) := by
  obtain ⟨f, hf⟩ := chain (n := 8) (fun _ _ => 0) (fun i hi C hC => W.score_prod hP hX hl hc hF ht hh hj hi C fun h0 r hr m hm => by
    rw [ite_eq_right h0] at hC
    have := hC r hr m hm
    rwa [show (100 + (sAt j h + (i - 1)) : Nat) = 99 + (sAt j h + i) by omega, show ∀ a b : Nat, a + (99 + b) + 1 = a + (100 + b) from fun a b => by omega] at this)
  refine ⟨f 7, (hf 7 (by decide)).1, fun r hr m hm => ⟨fun i => if i = 0 then 0 else f (i - 1) r m, rfl, rfl, fun i hi => ?_⟩⟩
  have := (hf i hi).2 r hr m hm
  by_cases h0 : i = 0
  · subst h0; exact this
  · rw [ite_eq_right h0] at this
    dsimp only at this ⊢; rw [ite_eq_right h0] at this ⊢; exact this
end Play
end Lachesis.FA4Causal
