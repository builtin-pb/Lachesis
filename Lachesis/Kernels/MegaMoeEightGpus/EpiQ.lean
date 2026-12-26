import Kernels.MegaMoeEightGpus.EpiM
import Kernels.MegaMoeEightGpus.EpiN
import Kernels.MegaMoeEightGpus.EpiD
import Kernels.MegaMoeEightGpus.EpiO4
import Kernels.MegaMoeEightGpus.Jobs

/-! # Each byte between the products is written once

A write's byte says its task's kind, tile and slice, the block's rank, and the row: so the task, which is told to one pair in one turn; the half warpgroup, the round, and so the line; and the lane, for a store the row's, for a copy the one that its warp elects. -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- What a write there says of its thread, record and task: `cp` for a copy's, else a store's of scales. -/
structure MidPut (W : World k C) (e : W.E) (o : Nat) (t : Thread k) (i n kd b s y : Nat) (cp : Bool) : Prop where
  lt : i < (W.runs t).length
  past : W.Past t i
  warp : 8 ≤ wp t ∧ wp t < 16
  turn : W.rnd t i = n + 1
  task : W.Tasked t.1 n kd b s
  kind : kd = 1 ∨ kd = 3 ∧ b < 11
  slice : s < 24
  tile : b < 640
  row : 96 * ((wp t - 8) / 4) + firstRow (W.pc t i) ≤ y ∧ y < 96 * ((wp t - 8) / 4) + firstRow (W.pc t i) + 32
  copy : cp = true → W.pc t i ∈ rowCp ∧ (∃ z < 64, o = midB kd b s (rk t) y z) ∧ ∃ (i0 : W.E) (x : Access Loc W.E .unit) (c : AsyncOp) (q : W.E), W.H.ev e = .unit i0 x ∧ W.H.ev i0 = .own t (t, i) 0 (.issue c) ∧ x.op = .copy q
  store : cp = false → (∃ u, (W.pc t i, u) ∈ midL) ∧ y = 96 * ((wp t - 8) / 4) + firstRow (W.pc t i) + ln t ∧ (∃ z < 2, o = scaB kd b s (rk t) y z) ∧ ∃ j a, Lands W e k.r o t i j a

theorem mid_put (TN : ToldAll W) {e : W.E} {o : Nat} (h : MidUse W e o) (hw : W.H.Writes e) : ∃ t i n kd b s y cp, MidPut W e o t i n kd b s y cp := by
  have hr0 : ∀ p, firstRow p = 0 ∨ firstRow p = 32 ∨ firstRow p = 64 := fun p => by unfold firstRow; cases Nat.ble p 4055 <;> cases Nat.ble p 4601 <;> simp
  cases h with
  | scale t i j u a L hx =>
    have hpc : ∀ x ∈ midL, 3478 ≤ x.1 ∧ x.1 < 5156 ∧ within path1 x.1 = true := by decide
    obtain ⟨p1, p2, p3⟩ := hpc _ hx
    have hwp : 8 ≤ wp t ∧ wp t < 16 := ⟨epi_warp L.lt L.past (.inl ⟨by change 3257 ≤ _; dsimp only at p1; omega, by dsimp only at p2; omega⟩), W.wp_lt t⟩
    obtain ⟨n, h1, h2, h3, h4, h5⟩ := first_task TN L.lt L.past hwp p3
    obtain ⟨z, hz, ho⟩ := sca_place TN L hx
    have := ln_lt t
    exact ⟨t, i, n, _, _, _, 96 * ((wp t - 8) / 4) + firstRow (W.pc t i) + ln t, false, L.lt, L.past, hwp, h1, h2, h3, h4, h5, ⟨by omega, by omega⟩, fun h => (by cases h), fun _ => ⟨⟨u, hx⟩, rfl, ⟨z, hz, ho⟩, j, a, L⟩⟩
  | copy t i i0 b c q L hm ev ev0 shape =>
    have hpc : ∀ p ∈ rowCp, 3478 ≤ p ∧ p < 5156 ∧ within path1 p = true := by decide
    obtain ⟨p1, p2, p3⟩ := hpc _ hm
    have hwp : 8 ≤ wp t ∧ wp t < 16 := ⟨epi_warp L.lt L.past (.inl ⟨by omega, by omega⟩), W.wp_lt t⟩
    obtain ⟨n, h1, h2, h3, h4, h5⟩ := first_task TN L.lt L.past hwp p3
    obtain ⟨y, z, y1, y2, hz, ho⟩ := cp_place TN L hw hm
    exact ⟨t, i, n, _, _, _, y, true, L.lt, L.past, hwp, h1, h2, h3, h4, h5, ⟨y1, y2⟩, fun _ => ⟨hm, ⟨z, hz, ho⟩, i0, b, c, q, ev, ev0, shape⟩, fun h => by cases h⟩
  | take t i i0 b c lt hp hpc ev ev0 shape =>
    obtain ⟨v, h⟩ := shape
    exfalso
    obtain ⟨f, op⟩ := b
    simp only at h; subst h
    simp [Exec.Writes, Exec.acc?, ev, Op.writes] at hw

/-! ## The byte says all -/

theorem midB_1 (b s r y z : Nat) : midB 1 b s r y z = 1493244672 + 3072 * (192 * b + y) + (64 * (2 * s + r) + z) := rfl
theorem midB_3 (b s r y z : Nat) : midB 3 b s r y z = 325393152 + 3072 * (192 * b + y) + (64 * (2 * s + r) + z) := rfl
theorem scaB_1 (b s r y z : Nat) : scaB 1 b s r y z = 1870732032 + 4 * (983040 * s + 256 * b + scr y) + 2 * r + z := rfl
theorem scaB_3 (b s r y z : Nat) : scaB 3 b s r y z = 378477312 + 4 * (138240 * s + 256 * b + scr y) + 2 * r + z := rfl
theorem num_mid {A b s r y z b' s' r' y' z' : Nat} (hr : r < 2) (hr' : r' < 2) (hs : s < 24) (hs' : s' < 24) (hy : y < 192) (hy' : y' < 192) (hz : z < 64) (hz' : z' < 64) (h : A + 3072 * (192 * b + y) + (64 * (2 * s + r) + z) = A + 3072 * (192 * b' + y') + (64 * (2 * s' + r') + z')) : b = b' ∧ s = s' ∧ r = r' ∧ y = y' := by
  have h1 : 192 * b + y = 192 * b' + y' := by omega
  have h2 : 2 * s + r = 2 * s' + r' := by omega
  omega
theorem num_sca {A X X' r z r' z' : Nat} (hr : r < 2) (hr' : r' < 2) (hz : z < 2) (hz' : z' < 2) (h : A + 4 * X + 2 * r + z = A + 4 * X' + 2 * r' + z') : X = X' ∧ r = r' := by omega
theorem num_word {G b s c b' s' c' : Nat} (hG : G = 983040 ∨ G = 138240 ∧ b < 11 ∧ b' < 11) (hb : b < 640) (hb' : b' < 640) (hc : c < 256) (hc' : c' < 256) (h : G * s + 256 * b + c = G * s' + 256 * b' + c') : b = b' ∧ s = s' ∧ c = c' := by
  rcases hG with rfl | ⟨rfl, h1, h2⟩ <;> omega
/-- Where the bytes of a kind lie. -/
theorem mid_span {kd b s r y : Nat} (hk : kd = 1 ∨ kd = 3 ∧ b < 11) (hb : b < 640) (hs : s < 24) (hr : r < 2) (hy : y < 192) :
    (∀ {z}, z < 64 → (if kd = 1 then 1493244672 else 325393152) ≤ midB kd b s r y z ∧ midB kd b s r y z < if kd = 1 then 1870732032 else 378477312) ∧
    ∀ {z}, z < 2 → (if kd = 1 then 1870732032 else 378477312) ≤ scaB kd b s r y z ∧ scaB kd b s r y z < if kd = 1 then 1965103872 else 391748352 := by
  have h1 := scr_lt hy
  rcases hk with rfl | ⟨rfl, hk⟩
  · simp only [midB_1, scaB_1, ite_true]
    exact ⟨fun hz => by omega, fun hz => by omega⟩
  · simp only [midB_3, scaB_3, show ¬(3 = 1) by decide, ite_false]
    exact ⟨fun hz => by omega, fun hz => by omega⟩
theorem mid_inj {kd b s r y z kd' b' s' r' y' z' : Nat} (hk : kd = 1 ∨ kd = 3 ∧ b < 11) (hk' : kd' = 1 ∨ kd' = 3 ∧ b' < 11) (hb : b < 640) (hb' : b' < 640) (hs : s < 24) (hs' : s' < 24) (hr : r < 2) (hr' : r' < 2) (hy : y < 192) (hy' : y' < 192) :
    (z < 64 → z' < 64 → midB kd b s r y z = midB kd' b' s' r' y' z' → kd = kd' ∧ b = b' ∧ s = s' ∧ r = r' ∧ y = y') ∧
    (z < 2 → z' < 2 → scaB kd b s r y z = scaB kd' b' s' r' y' z' → kd = kd' ∧ b = b' ∧ s = s' ∧ r = r' ∧ y = y') ∧ (z < 64 → z' < 2 → midB kd b s r y z ≠ scaB kd' b' s' r' y' z') := by
  obtain ⟨a1, a2⟩ := mid_span hk hb hs hr hy
  obtain ⟨b1, b2⟩ := mid_span hk' hb' hs' hr' hy'
  refine ⟨fun h4 h5 h => ?_, fun h4 h5 h => ?_, fun h4 h5 h => ?_⟩
  · have c1 := a1 h4
    have c2 := b1 h5
    rcases hk with rfl | ⟨rfl, hk⟩ <;> rcases hk' with rfl | ⟨rfl, hk'⟩
    · exact ⟨rfl, num_mid (A := 1493244672) hr hr' hs hs' hy hy' h4 h5 h⟩
    · exfalso; rw [h] at c1; simp only [ite_true, show ¬(3 = 1) by decide, ite_false] at c1 c2; omega
    · exfalso; rw [h] at c1; simp only [ite_true, show ¬(3 = 1) by decide, ite_false] at c1 c2; omega
    · exact ⟨rfl, num_mid (A := 325393152) hr hr' hs hs' hy hy' h4 h5 h⟩
  · have c1 := a2 h4
    have c2 := b2 h5
    rcases hk with rfl | ⟨rfl, hk⟩ <;> rcases hk' with rfl | ⟨rfl, hk'⟩
    · obtain ⟨d1, d2⟩ := num_sca (A := 1870732032) hr hr' h4 h5 h
      obtain ⟨d3, d4, d5⟩ := num_word (.inl rfl) hb hb' (scr_lt hy) (scr_lt hy') d1
      exact ⟨rfl, d3, d4, d2, scr_inj hy hy' d5⟩
    · exfalso; rw [h] at c1; simp only [ite_true, show ¬(3 = 1) by decide, ite_false] at c1 c2; omega
    · exfalso; rw [h] at c1; simp only [ite_true, show ¬(3 = 1) by decide, ite_false] at c1 c2; omega
    · obtain ⟨d1, d2⟩ := num_sca (A := 378477312) hr hr' h4 h5 h
      obtain ⟨d3, d4, d5⟩ := num_word (.inr ⟨rfl, hk, hk'⟩) hb hb' (scr_lt hy) (scr_lt hy') d1
      exact ⟨rfl, d3, d4, d2, scr_inj hy hy' d5⟩
  · have c1 := a1 h4
    have c2 := b2 h5
    rw [h] at c1
    rcases hk with rfl | ⟨rfl, hk⟩ <;> rcases hk' with rfl | ⟨rfl, hk'⟩ <;> simp only [ite_true, show ¬(3 = 1) by decide, ite_false] at c1 c2 <;> omega

/-- Which warp comes to the lines, and which lane to a copy. -/
theorem mid_roles : (rowCp.all fun p => (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || Nat.beq (w % 4) 0) = true ∧ ((midL.map (·.1)).all fun p => (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || Nat.beq (w % 4) 1) = true := by decide +kernel
theorem copy_elects : ∀ p ∈ rowCp, ∃ K, soleOk K p = true := by
  intro p hp
  simp only [rowCp, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  exacts [⟨4035, by decide +kernel⟩, ⟨4594, by decide +kernel⟩, ⟨5146, by decide +kernel⟩]
theorem rows_apart : (∀ p ∈ rowCp, ∀ p' ∈ rowCp, firstRow p = firstRow p' → p = p') ∧ (∀ p ∈ midL.map (·.1), ∀ p' ∈ midL.map (·.1), firstRow p = firstRow p' → p = p') ∧
    ∀ p ∈ rowCp ++ midL.map (·.1), (firstRow p = 0 ∨ firstRow p = 32 ∨ firstRow p = 64) ∧ (24 ≤ p ∧ p < 6503) ∧ (tab segT p).isSome = true ∧ within tailL p = false ∧ 3437 ≤ p ∧ p < 5161 := by decide

/-- Two threads at one line of the epilogue in one turn have as many tasks behind them. -/
theorem turn_tk {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hw : 8 ≤ wp t) (h : 3437 ≤ W.pc t i ∧ W.pc t i < 5161 ∨ 5189 ≤ W.pc t i ∧ W.pc t i < 5766) : W.rnd t i = tk W t i + 1 := by
  have h1 := task_no (W := W) hi h
  unfold World.rnd; rw [epi_lp hw]; exact h1

/-- **Two writes of one byte are of one record.** -/
theorem MidPut.one (U : W.X.Each Uses) (S : Sums W) (O : Opened W) {e e' : W.E} {o : Nat} {t t' : Thread k} {i i' n n' kd kd' b b' s s' y y' : Nat} {cp cp' : Bool} (h : MidPut W e o t i n kd b s y cp) (h' : MidPut W e' o t' i' n' kd' b' s' y' cp') : t = t' ∧ i = i' ∧ cp = cp' := by
  obtain ⟨r1, r2, r3⟩ := rows_apart
  have line : ∀ {e : W.E} {t : Thread k} {i n kd b s y : Nat} {cp : Bool}, MidPut W e o t i n kd b s y cp → W.pc t i ∈ rowCp ++ midL.map (·.1) := fun {e t i n kd b s y cp} h => by
    cases cp with
    | true => exact List.mem_append_left _ (h.copy rfl).1
    | false => obtain ⟨⟨u, hu⟩, -⟩ := h.store rfl; exact List.mem_append_right _ (List.mem_map.2 ⟨_, hu, rfl⟩)
  obtain ⟨f1, f2, f3, f4, f5⟩ := r3 _ (line h)
  obtain ⟨g1, g2, g3, g4, g5⟩ := r3 _ (line h')
  have hy := h.row
  have hy' := h'.row
  have hw := h.warp
  have hw' := h'.warp
  have hrk := rk_lt t
  have hrk' := rk_lt t'
  have ky : y < 192 := by omega
  have ky' : y' < 192 := by omega
  -- the byte's numbers
  have key : cp = cp' ∧ kd = kd' ∧ b = b' ∧ s = s' ∧ rk t = rk t' ∧ y = y' := by
    have inj := fun {z z'} => mid_inj (z := z) (z' := z') h.kind h'.kind h.tile h'.tile h.slice h'.slice hrk hrk' ky ky'
    have inj' := fun {z z'} => mid_inj (z := z) (z' := z') h'.kind h.kind h'.tile h.tile h'.slice h.slice hrk' hrk ky' ky
    cases cp <;> cases cp'
    · obtain ⟨-, -, ⟨z, z1, z2⟩, -⟩ := h.store rfl
      obtain ⟨-, -, ⟨z', z1', z2'⟩, -⟩ := h'.store rfl
      exact ⟨rfl, inj.2.1 z1 z1' (z2.symm.trans z2')⟩
    · obtain ⟨-, -, ⟨z, z1, z2⟩, -⟩ := h.store rfl
      obtain ⟨-, ⟨z', z1', z2'⟩, -⟩ := h'.copy rfl
      exact absurd (z2'.symm.trans z2) (inj'.2.2 z1' z1)
    · obtain ⟨-, ⟨z, z1, z2⟩, -⟩ := h.copy rfl
      obtain ⟨-, -, ⟨z', z1', z2'⟩, -⟩ := h'.store rfl
      exact absurd (z2.symm.trans z2') (inj.2.2 z1 z1')
    · obtain ⟨-, ⟨z, z1, z2⟩, -⟩ := h.copy rfl
      obtain ⟨-, ⟨z', z1', z2'⟩, -⟩ := h'.copy rfl
      exact ⟨rfl, inj.1 z1 z1' (z2.symm.trans z2')⟩
  obtain ⟨rfl, rfl, rfl, rfl, hr, rfl⟩ := key
  obtain ⟨hc, rfl⟩ := job_once U S O h.task h'.task (by rcases h.kind with h | ⟨h, -⟩ <;> omega)
  have hc : t.1 = t'.1 := Fin.ext (by unfold ld at hc; change t.1.val % 2 = t'.1.val % 2 at hr; omega)
  have hhalf : (wp t - 8) / 4 = (wp t' - 8) / 4 ∧ firstRow (W.pc t i) = firstRow (W.pc t' i') := by omega
  have hrl := role h.lt h.past f2
  have hrl' := role h'.lt h'.past g2
  have hpt : W.pc t i = W.pc t' i' ∧ t = t' := by
    cases cp with
    | true =>
      have p1 := (h.copy rfl).1
      have p2 := (h'.copy rfl).1
      have w1 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 mid_roles.1 _ p1) (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 hrk)
      have w2 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 mid_roles.1 _ p2) (wp t') (List.mem_range.2 (W.wp_lt t'))) (rk t') (List.mem_range.2 hrk')
      rw [hrl, Bool.not_true, Bool.false_or, Nat.beq_eq] at w1
      rw [hrl', Bool.not_true, Bool.false_or, Nat.beq_eq] at w2
      have hpc := r1 _ p1 _ p2 hhalf.2
      obtain ⟨K, hK⟩ := copy_elects _ p1
      exact ⟨hpc, soles ⟨hc, by omega⟩ h.lt h'.lt rfl hpc.symm (W.clean h.past) (W.clean h'.past) hK hK⟩
    | false =>
      obtain ⟨⟨u, p1⟩, l1, -⟩ := h.store rfl
      obtain ⟨⟨u', p2⟩, l2, -⟩ := h'.store rfl
      have p1 : W.pc t i ∈ midL.map (·.1) := List.mem_map.2 ⟨_, p1, rfl⟩
      have p2 : W.pc t' i' ∈ midL.map (·.1) := List.mem_map.2 ⟨_, p2, rfl⟩
      have w1 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 mid_roles.2 _ p1) (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 hrk)
      have w2 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 mid_roles.2 _ p2) (wp t') (List.mem_range.2 (W.wp_lt t'))) (rk t') (List.mem_range.2 hrk')
      rw [hrl, Bool.not_true, Bool.false_or, Nat.beq_eq] at w1
      rw [hrl', Bool.not_true, Bool.false_or, Nat.beq_eq] at w2
      exact ⟨r2 _ p1 _ p2 hhalf.2, thr_ext (congrArg Fin.val hc) (by omega) (by omega)⟩
  obtain ⟨hpc, rfl⟩ := hpt
  refine ⟨rfl, ?_, rfl⟩
  have k1 := turn_tk h.lt.le hw.1 (.inl f5)
  have k2 := turn_tk h'.lt.le hw'.1 (.inl g5)
  rw [h.turn] at k1; rw [h'.turn] at k2
  exact once h.lt h'.lt rfl hpc.symm f3 f4 (by change tk W t i = tk W t i'; omega)
end Lachesis.MegaMoeEightGpus.Epi
