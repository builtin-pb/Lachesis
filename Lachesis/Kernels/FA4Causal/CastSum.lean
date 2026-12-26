import Kernels.FA4Causal.CastRow
import Kernels.FA4Causal.HangWait

/-! # The sums, block by block, and what the lanes store -/

namespace Lachesis.FA4Causal
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

section
variable {c : Nat} {Wo : World} {w l t j u i : Nat}
/-- The softmax lanes' stores are there. -/
theorem all_store (hw : w < 8) (ht : t < Wo.T) (hj : j < Wo.n k q c t) (hi : i < 4) : ∃ p, (⟨t + 1, j, if i < 3 then 9 + i else 15, .tcst p (128 * (w / 4) + 64 + 16 * i) 16⟩ : Entry) ∈ prog k q c Wo w l := by
  have key : ∀ v p, (∀ x ∈ soft Wo w l t j (Wo.K k q c t + j) v p, x ∈ prog k q c Wo w l) → ∃ p, (⟨t + 1, j, if i < 3 then 9 + i else 15, .tcst p (128 * (w / 4) + 64 + 16 * i) 16⟩ : Entry) ∈ prog k q c Wo w l := by
    intro v p h
    interval_cases i
    · exact ⟨p 5, h _ (by unfold soft; dsimp only; mm)⟩
    · exact ⟨p 6, h _ (by unfold soft; dsimp only; mm)⟩
    · exact ⟨p 7, h _ (by unfold soft; dsimp only; mm)⟩
    · exact ⟨p 9, h _ (by unfold soft; dsimp only; mm)⟩
  have hin := fun (x : Entry) (h : x ∈ part0 k q c Wo w l t j) => in0 (l := l) hw ht (x := x) (.inl ⟨j, hj, h⟩)
  unfold part0 at hin; dsimp only at hin
  by_cases h0 : j = 0
  · subst h0
    simp only [↓reduceIte] at hin
    exact key _ _ fun x hx => hin x (.tail _ hx)
  · rw [ite_eq_right h0] at hin
    exact key _ _ hin
end

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q pre runs H P Q ts F' z) {t u v s g : Thread k} {i i' j j' m n p c h r t1 : Nat} {x x' xa : Item} {rc : Rec} {e e' i0 i1 a b f w : E} {y y' : Ev Loc} {en en' : Entry} {op op' : AsyncOp} {b1 b2 : Access Loc E .unit} {A B B' N : Nat} {fp : Fp}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k q runs P ts F' H
set_option quotPrecheck false in
local notation "Tim" => Tim_ k q runs P ts F' H c
set_option quotPrecheck false in
local notation "Hold" => CellHolds k q runs P ts F' H c
set_option quotPrecheck false in
local notation "G_" j => 1000 * ((world runs c).K k q c t1 + t1 + j + 10)

variable (hP : ∀ t, P t = runs t) (hX : (k.prog d).Executes runs H)
include hP hX

/-- **One product of a block's sums.** -/
theorem sum_prod (hl : Lead runs t) (hc : t.1.val = c) (hF : F' t = []) (ht : t1 < (world runs c).T) (hh : h < 2) (h1 : 1 ≤ j) (hj : j ≤ (world runs c).n k q c t1) (hi : i < 8) (Pr C : Nat → Nat → Nat)
    (hPr : ∀ r < 128, ∀ e < 64, Hold r (128 * h + 64 + e) ((G_ j) + (100 + (mAt k q c (world runs c) t1 j h + if i < 6 then 6 + i else 8 + i))) (Pr r e))
    (hC : i ≠ 0 ∨ j ≠ 1 → ∀ r < 128, ∀ m < 128, Hold r (256 + 128 * h + m) ((G_ j) + (100 + (mAt k q c (world runs c) t1 j h + if i < 6 then 6 + i else 8 + i))) (C r m)) :
    ∃ C' : Nat → Nat → Nat, (∀ r < 128, ∀ m < 128, Hold r (256 + 128 * h + m) ((G_ j) + (100 + (mAt k q c (world runs c) t1 j h + if i < 6 then 6 + i else 8 + i)) + 1) (C' r m)) ∧ ∀ r < 128, ∀ m < 128, let L := (world runs c).block k c t1
      Dots (fun f => bits (Pr r ((16 * i + f) / 2)) (16 * ((16 * i + f) % 2)) 16) (fun f => cell k d q .v (q.key0 L (j - 1) + ((16 * i + f : Nat) : Int)) m (q.tileH L) (q.tileB L)) (if i = 0 ∧ j = 1 then 0 else C r m) (C' r m) := by
  subst hc
  obtain ⟨st, hmem⟩ := all_sum (k := k) (q := q) (c := t.1) (Wo := wld runs t) hl.1 hl.2 ht h1 hj hh hi
  obtain ⟨i', mm, rc, hs⟩ := W.seen_all hF hmem
  obtain ⟨U, h0, hu, hU⟩ : ∃ U, rc.own[0]? = some [.issue (.mma (256 + 128 * h) (128, 128))] ∧ rc.unit[0]? = some U ∧ Product t.1 (256 + 128 * h) (probOf t.1 h i) (colsOf t.1 (kAt st) i) true (decide (i ≠ 0) || decide (j ≠ 1)) U := by
    have hd := hs.is; unfold Is at hd; cases hd with | sums hU => exact ⟨_, rfl, rfl, hU⟩
  obtain ⟨i0, eA, eB, w, jA, jB, vA, vB, N, D, KA, KB, hw, vC, hvC, hdots⟩ := W.prod_ev hX hs h0 hu hU
  generalize hmO : (if i < 6 then 6 + i else 8 + i) = mO at *
  have hT {e : E} {b1 : Access Loc E .unit} (he : H.ev e = .unit i0 b1) : Tim_ k q runs P ts F' H t.1 e (1000 * ((world runs t.1).K k q t.1 t1 + t1 + j + 10) + (100 + (mAt k q t.1 (world runs t.1) t1 j h + mO))) :=
    ⟨t, _, _, _, _, _, D, he, rfl, (tau_12 hl.1 ht).symm⟩
  obtain ⟨NB, hB1, hB2⟩ := W.fed_v rfl rfl KB
  have rv {e : E} {fp : Fp} {o : Use .unit} {v : Val} (he : H.ev e = .unit i0 ⟨fp, .read .weak o v⟩) : H.rv e = v := by simp [Exec.rv, acc?, he, Op.rv?]
  rw [rv KB.ev] at hB1
  -- the probabilities
  obtain ⟨NA, hA1, hA2⟩ : ∃ NA, vA = .num NA ∧ ∀ r < 128, ∀ e < 8, cut 32 NA (8 * r + e) = Pr r (8 * i + e) := by
    have hfp : H.fp eA = probOf t.1 h i := by simp only [Exec.fp, KA.ev]
    have hr : H.Reads eA := by simp [Exec.Reads, acc?, KA.ev, Op.reads]
    have ec (e : Nat) : 128 * h + 64 + (8 * i + e) = 64 + 128 * h + 8 * i + e := by omega
    have hold (r : Nat) (hr : r < 128) (e : Nat) (he : e < 8) := hPr r hr (8 * i + e) (by omega)
    simp only [ec] at hold
    obtain ⟨M, h1, -, h2⟩ := W.got hr fun l hl => by
      rw [hfp] at hl
      obtain ⟨r, hr', e, he, rfl⟩ := mem_prob.1 hl
      exact ⟨_, _, _, _, rfl, fun w hrf => W.reads_ hP ⟨_, _, KA.ev⟩ hr (hT KA.ev) rfl (hold r hr' e he) hrf⟩
    refine ⟨M, (rv KA.ev).symm.trans h1, fun r hr' e he => h2 _ _ _ _ _ (by rw [hfp]; exact prob_get hr' he) fun w hrf => ?_⟩
    exact W.reads_ hP ⟨_, _, KA.ev⟩ hr (hT KA.ev) rfl (hold r hr' e he) hrf
  obtain ⟨NC, hNC, hNC'⟩ : ∃ NC, ((decide (i ≠ 0) || decide (j ≠ 1)) = true → vC = .num NC) ∧ (i ≠ 0 ∨ j ≠ 1 → ∀ r < 128, ∀ m < 128, cut 32 NC (128 * r + m) = C r m) := by
    by_cases h9 : i ≠ 0 ∨ j ≠ 1
    swap
    · exact ⟨0, fun h => (h9 (by simpa using h)).elim, fun h => (h9 h).elim⟩
    obtain ⟨eC, hC'⟩ := hvC (by simpa using h9)
    have hfp : H.fp eC = plate t.1 (256 + 128 * h) := by simp only [Exec.fp, hC']
    have hr : H.Reads eC := by simp [Exec.Reads, acc?, hC', Op.reads]
    obtain ⟨M, h1, -, h2⟩ := W.got hr fun l hl => by
      rw [hfp] at hl
      obtain ⟨r, hr', m, hm, rfl⟩ := in_plate.1 hl
      exact ⟨_, _, _, _, rfl, fun w hrf => W.reads_ hP ⟨_, _, hC'⟩ hr (hT hC') rfl (hC h9 r hr' m hm) hrf⟩
    refine ⟨M, fun _ => (rv hC').symm.trans h1, fun _ r hr' m hm => h2 _ _ _ _ _ (by rw [hfp]; exact plate_get hr' hm) fun w hrf => W.reads_ hP ⟨_, _, hC'⟩ hr (hT hC') rfl (hC h9 r hr' m hm) hrf⟩
  refine ⟨fun r m => cut 32 N (128 * r + m), fun r hr m hm => ?_, fun r hr m hm => ?_⟩
  · refine W.holds_of hP ⟨_, _, hw⟩ (by simp [Exec.Writes, acc?, hw, Op.writes]) (hT hw) ⟨N, 128 * r + m, by simp [Exec.wv, acc?, hw], by simp only [Exec.fp, hw]; exact plate_get hr hm, rfl⟩
  · have h3 := hdots NA NB NC hA1 hB1 hNC r hr m hm
    intro L v hv
    refine h3 v ?_
    rw [← hv]
    congr 1
    · refine Subtype.ext ?_
      change List.map _ _ = List.map _ _
      refine List.map_congr_left fun f hf => ?_
      have hf := List.mem_range.1 hf
      rw [show 16 * r + f = 2 * (8 * r + f / 2) + f % 2 by omega, cut_cut _ _ _ (Nat.mod_lt _ (by decide)), hA2 r hr _ (by omega), show 8 * i + f / 2 = (16 * i + f) / 2 by omega, show f % 2 = (16 * i + f) % 2 by omega]
    · exact Subtype.ext (List.map_congr_left fun f hf => hB2 m hm f (List.mem_range.1 hf))
    · by_cases h9 : i ≠ 0 ∨ j ≠ 1
      · rw [ite_eq_left (by simpa using h9), ite_eq_right (by omega)]; exact hNC' h9 r hr m hm
      · rw [ite_eq_right (by simpa using h9), ite_eq_left (by omega)]

/-- **A block's sums.** -/
theorem sum_all (hl : Lead runs t) (hc : t.1.val = c) (hF : F' t = []) (ht : t1 < (world runs c).T) (hh : h < 2) (hj : j < (world runs c).n k q c t1) (Pr C : Nat → Nat → Nat)
    (hPr : ∀ r < 128, ∀ e < 64, Hold r (128 * h + 64 + e) ((G_ j) + (500 + if e / 16 < 3 then 9 + e / 16 else 15) + 1) (Pr r e))
    (hC : j ≠ 0 → ∀ r < 128, ∀ m < 128, Hold r (256 + 128 * h + m) ((G_ (j + 1)) + (100 + (mAt k q c (world runs c) t1 (j + 1) h + 6))) (C r m)) :
    ∃ O : Nat → Nat → Nat, (∀ r < 128, ∀ m < 128, Hold r (256 + 128 * h + m) ((G_ (j + 1)) + (100 + (mAt k q c (world runs c) t1 (j + 1) h + 15)) + 1) (O r m)) ∧ ∀ r < 128, ∀ m < 128, let L := (world runs c).block k c t1
      Eight (fun f => bits (Pr r (f / 2)) (16 * (f % 2)) 16) (fun f => cell k d q .v (q.key0 L j + ((f : Nat) : Int)) m (q.tileH L) (q.tileB L)) (if j = 0 then 0 else C r m) (O r m) := by
  obtain ⟨f, hf⟩ := chain (n := 8) C (fun i hi C' hC' => W.sum_prod hP hX hl hc hF ht hh (Nat.le_add_left 1 j) hj hi Pr C'
    (fun r hr e he => W.still_prob hP ht hh hj (n := e / 16) (by omega) (by omega) hi (hPr r hr e he)) fun h0 r hr m hm => by
      by_cases h9 : i = 0
      · subst h9
        rw [ite_eq_left rfl] at hC'
        subst hC'
        exact hC (by omega) r hr m hm
      · rw [ite_eq_right h9] at hC'
        obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        exact W.still_sum hP ht hh (Nat.le_add_left 1 j) hj (by omega) hi (hC' r hr m hm))
  refine ⟨f 7, (hf 7 (by decide)).1, fun r hr m hm => ⟨fun i => if i = 0 then (if j = 0 then 0 else C r m) else f (i - 1) r m, rfl, rfl, fun i hi => ?_⟩⟩
  have := (hf i hi).2 r hr m hm
  by_cases h0 : i = 0
  · subst h0
    simpa using this
  · dsimp only at this ⊢
    rw [ite_eq_right h0] at this ⊢
    rw [ite_eq_right (show ¬(i = 0 ∧ j + 1 = 1) by omega)] at this
    exact this
end Play
end Lachesis.FA4Causal
