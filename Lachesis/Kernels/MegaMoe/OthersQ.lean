import Kernels.MegaMoe.OthersP
import Kernels.MegaMoe.Farewell
import Kernels.MegaMoe.OthersS
import Kernels.MegaMoe.OthersZ

/-! # Nobody halts at the farewell, if nobody halts at a task -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u v : Thread k} {i j K n : Nat} {a : Access Loc Empty .thread} {rc : Rec} {N : Nat → Nat}

/-- How often each warp of barrier 9 has come to it, by line: warps 4, 5, 6, 7 and 8 to 15. -/
def n4 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (240, 248, 0), (1170, 1174, 0), (1367, 1555, 0), (5873, 5923, 0)]
def n5 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (240, 248, 0), (1170, 1176, 0), (1177, 1184, 0), (1555, 1920, 0)]
def n6 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (240, 248, 0), (1170, 1172, 0), (1184, 1186, 0), (1921, 2347, 0), (2348, 2580, 0)]
def n7 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (240, 248, 0), (1170, 1172, 0), (1184, 1188, 0), (1189, 1367, 0), (2580, 2730, 0)]
def n8 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (240, 245, 0), (246, 248, 0), (1170, 1172, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 5404, 0)]
theorem nines : tabX 768 [] n4 (bw 9) = true ∧ tabX 3072 [] n5 (bw 9) = true ∧ tabX 12288 [] n6 (bw 9) = true ∧ tabX 49152 [] n7 (bw 9) = true ∧ tabX 4294901760 [] n8 (bw 9) = true := by decide +kernel
theorem togQ : (∀ p ∈ [577, 1919, 2346, 2729, 5399, 5403, 5406, 5419, 5430, 5922], together p = true ∧ (line p).2.mask.isSome) ∧ together 575 = true ∧ 575 ∉ standLs := by decide +kernel

namespace World
theorem lapX {b : Nat} {l : List (Nat × Nat × Int)} {m x : Nat} {X : List (Nat × Nat)} (h : tabX m X l (bw b) = true) (hb : (barLs b).Nodup) (hm : m.testBit (2 * wp t + rk t) = true) (hX : W.Shuns t X) (hi : i < (W.runs t).length) (hp : W.Past t i) (ha : tab l (W.pc t i) = some (x : Int)) : cntL (barLs b) (W.st t) i = x := by
  have h1 := potX_at (tabX_all h) hm hX hi.le hp ((W.way t).pc_lt hi) ha
  have h2 := lap_weigh hb (st := W.st t) i
  have : (cntL (barLs b) (W.st t) i : Int) = x := h2.trans h1
  omega

open Classical in
/-- **Nobody halts at the polls of a meeting of all blocks**, if each block has added to its word. -/
theorem no_meeting {o p : Nat} (hg : (o, p) ∈ gates) (S : W.Stopped) (H : ∀ c : Nat, c < 148 → ∃ a ∈ W.adds o, W.H.ctaOf a = c) (hpc : W.pc t i = p + 3 ∨ W.pc t i = p + 5) : ¬W.Rests t i := by
  rintro ⟨j, a, h, hat⟩
  obtain ⟨g1, g2, g3⟩ := gate_room hg W
  have hva : (W.st t i).val (env k d t) (.disp (gateR o).2.1 64 0) = some (bufA k + o) := gate_addr hg h.lt h.past (by rcases hpc with h | h <;> rw [h] <;> simp)
  obtain ⟨-, l3, l5, -⟩ := gate_lines _ hg
  obtain ⟨hlen, hall⟩ := gl_at W (v := bufA k + o) (w := 4) (by omega) (by omega)
  obtain ⟨l0, hl0, -⟩ := hall 0 (by decide)
  have hl0 := List.mem_of_getElem? hl0
  have adds_ : ∀ {x}, x ∈ W.adds o → W.H.Writes x ∧ ¬W.H.IsInit x ∧ W.H.fp x = gl k (bufA k + o) 4 := fun {x} hx => by
    obtain ⟨_, _, _, h1, -⟩ := (gate_adds hg).1 hx
    exact ⟨by simp [Exec.Writes, Exec.acc?, h1, Op.writes, Op.mapR], not_init_own h1, by simp only [Exec.fp, h1, Ev.fp]⟩
  -- the last write of each byte is an atom's, and that is behind all others
  obtain ⟨a0, ha0, -⟩ := H 0 (by decide)
  have lasts : ∀ {w l}, l ∈ gl k (bufA k + o) 4 → W.LastW w l → w ∈ W.adds o ∧ ∀ x ∈ W.adds o, x ≠ w → W.H.co x w := fun {w l} hl hw => by
    obtain ⟨b1, b2, b3⟩ := adds_ ha0
    have hi := not_init_last hw b1 (by unfold Exec.In; rwa [b3]) b2
    refine ⟨(gate_adds hg).2 (gate_writer hg hl hw.2.1 hw.1 hi), fun x hx hne => ?_⟩
    obtain ⟨c1, c2, c3⟩ := adds_ hx
    have hxl : W.H.In x l := by unfold Exec.In; rwa [c3]
    exact (W.ha.wf.co_total x w c1 hw.1 ⟨l, hxl, hw.2.1⟩ hne).resolve_right (hw.2.2 x c1 hxl)
  obtain ⟨w, hw⟩ := S.last_ l0
  obtain ⟨hwA, hwt⟩ := lasts hl0 hw
  have hinj : ∀ a ∈ W.adds o, ∀ b ∈ W.adds o, W.H.ctaOf a = W.H.ctaOf b → a = b := fun a ha b hb => adds_one hg ha hb
  have hsub : ∀ {A : Finset W.E}, A ⊆ W.adds o → (∑ e ∈ A, inc (W.H.ctaOf e) < 2 ^ 31 ∨ ∑ e ∈ A, inc (W.H.ctaOf e) = 2 ^ 31 ∧ ∀ c < 148, ∃ a ∈ A, W.H.ctaOf a = c) := fun {A} hA =>
    inc_sum (fun a ha b hb => hinj a (hA ha) b (hA hb)) fun a ha => adds_cta hg (hA ha)
  have hins : insert w ((W.adds o).filter (W.H.co · w)) = W.adds o := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_filter]
    refine ⟨fun h => h.elim (fun h => h ▸ hwA) (·.1), fun hx => ?_⟩
    by_cases hne : x = w
    · exact .inl hne
    · exact .inr ⟨hx, hwt x hx hne⟩
  obtain ⟨-, n, hn, hn'⟩ := gate_holds hg hwA
  rw [hins] at hn'
  have hsum : ∑ e ∈ W.adds o, inc (W.H.ctaOf e) = 2 ^ 31 := by
    have hall : ∑ c ∈ Finset.range 148, inc c = 2 ^ 31 := by decide +kernel
    have himg : (W.adds o).image W.H.ctaOf = Finset.range 148 := by
      ext c
      simp only [Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨x, h1, h2⟩ => h2 ▸ adds_cta hg h1, fun hc => H c hc⟩
    rw [← hall, ← himg, Finset.sum_image fun a ha b hb => hinj a ha b hb]
  rw [hsum] at hn'
  -- what the thread's own atom found
  obtain ⟨i0, m, b, -, -, hb, hb3, hb5⟩ := gate_found hg h.lt h.past hpc
  have hbA : b ∈ W.adds o := (gate_adds hg).2 (gate_writer hg hl0 (by simp only [Exec.In, Exec.fp, hb, Ev.fp]; exact hl0) (by simp [Exec.Writes, Exec.acc?, hb, Op.writes, Op.mapR]) (not_init_own hb))
  have hm : 2 ^ 31 ≤ m % 2 ^ 32 ↔ C.before % 2 = 1 := by
    obtain ⟨⟨m', h1, h2⟩, -⟩ := gate_holds hg hbA
    obtain rfl : m = m' := by simpa [Exec.rv, Exec.acc?, hb, Op.rv?, Op.mapR] using h1
    rw [h2]
    refine turned_bit ((hsub (Finset.filter_subset _ _)).resolve_right fun h3 => ?_)
    obtain ⟨x, h4, h5⟩ := h3.2 _ (adds_cta hg hbA)
    obtain ⟨h4, h6⟩ := Finset.mem_filter.1 h4
    rw [hinj x h4 b hbA h5] at h6
    exact W.ha.wf.co_irrefl _ h6
  have hlast : ∀ w' l, l ∈ gl k (bufA k + o) 4 → W.LastW w' l → w' = w := fun w' l hl hw2 => by
    obtain ⟨h1, h2⟩ := lasts hl hw2
    by_contra hne
    exact W.ha.co_cycle (h2 w hwA (Ne.symm hne)) (hwt w' h1 hne)
  have hbits : ∀ l ∈ gl k (bufA k + o) 4, (W.H.space l).bits = 8 := fun l hl => by
    obtain ⟨j, -, h5⟩ := mem_gl hl
    obtain ⟨_, _, _, _, _, _, _, hsp, -⟩ := id W.he
    obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte h5
    rw [hsp]; rfl
  have hfit : n < 256 ^ (gl k (bufA k + o) 4).length := by
    obtain ⟨t', i', m', h1, -⟩ := (gate_adds hg).1 hwA
    have h2 : W.H.wv w = ((Upd.atom (.alu (.add 32)) [inc t'.1] 4).eval (.num m')).getD (.num m') := by simp only [Exec.wv, h1, Exec.acc?, Op.rmw_mapR]
    have h3 : (Upd.atom (.alu (.add 32)) [inc t'.1] 4).eval (.num m') = some (.num ((m' % 2 ^ 32 + inc t'.1) % 2 ^ 32 % 2 ^ 32)) := rfl
    rw [h3, hn, Option.getD_some] at h2
    rw [hlen, Val.num.inj h2]
    exact (Nat.mod_lt _ (by decide)).trans_le (by decide)
  have hne : gl k (bufA k + o) 4 ≠ [] := by intro h0; rw [h0] at hlen; cases hlen
  unfold turned at hn'
  rcases hpc with hpc | hpc
  · obtain ⟨c, z, rfl, hc⟩ := h.spin hat ((congrArg line hpc).trans l3) (.inl rfl) hva (by omega) (by omega) g3 (by decide)
    refine h.number S hbits hne (adds_ hwA).2.2 hn hfit hlast (hc _ ?_)
    have := hm.1 (hb3 hpc)
    rw [sgn_lt, ite_eq_right (by omega)]
  · obtain ⟨c, z, rfl, hc⟩ := h.spin hat ((congrArg line hpc).trans l5) (.inl rfl) hva (by omega) (by omega) g3 (by decide)
    refine h.number S hbits hne (adds_ hwA).2.2 hn hfit hlast (hc _ ?_)
    have h1 := hb5 hpc
    have h3 : ¬C.before % 2 = 1 := fun h2 => by have := hm.2 h2; omega
    rw [sgn_gt, ite_eq_right (by omega)]

variable (S : W.Stopped)
include S

/-- The waits before a warp's last pull is over. -/
theorem no_early (hpc : W.pc t i ∈ [119, 146, 241, 280, 310, 346, 364, 533, 551, 627, 663, 800, 819]) : ¬W.Rests t i := by
  have R : ∀ W : World k d C, Totals W (rowsOf C (rows k)) := told_all_right
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases hpc with h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact not_open S R (by simp [h])
  · exact not_open S R (by simp [h])
  · exact not_open S R (by simp [h])
  · exact no_280 S R h
  · exact no_310 S R h
  · exact no_346 S R h
  · exact no_first S R (.inl h)
  · exact no_pull S (by simp [h])
  · exact no_pull S (by simp [h])
  · exact no_627 S h
  · exact no_663 S h
  · exact no_pull S (by simp [h])
  · exact no_pull S (by simp [h])

theorem pulls_over : ∀ t : Thread k, wp t < 4 → ∃ F ≤ (W.runs t).length, W.Past t F ∧ 1 ≤ cnt (W.st t) 575 F :=
  all_pass S told_all_right (P := fun t => wp t < 4) (fun h h' => h.2 ▸ h') togQ.2.1 (fun {t i} hw hs => by
    rcases stand_ahead a575 (mask_low hw) shuns_nil hs (fun hr h => no_early S (by simpa using h) hr) with h | ⟨h, -⟩
    · exact h
    · have := stands_in hs; rw [h] at this; exact absurd this togQ.2.2)
theorem come_577 (hw : wp t < 4) : W.Comes t 577 0 :=
  all_come S told_all_right (P := fun t => wp t < 4) (fun h h' => h.2 ▸ h') (togQ.1 577 (by simp)).1 (togQ.1 577 (by simp)).2 (fun {t i} hw hs => stand_ahead a577 (mask_low hw) shuns_nil hs fun hr h => no_early S (by simpa using h) hr) (by decide) t hw

variable (T : ∀ {t : Thread k} {i : Nat}, W.pc t i ∈ taskLs → ¬W.Rests t i)
include T

theorem not_task (h : W.pc t i ∈ 119 :: 146 :: 241 :: 2758 :: taskLs) : ¬W.Rests t i := by
  simp only [List.mem_cons] at h
  rcases h with h | h | h | h | h
  · exact not_open S told_all_right (by simp [h])
  · exact not_open S told_all_right (by simp [h])
  · exact not_open S told_all_right (by simp [h])
  · exact no_first S told_all_right (.inr h)
  · exact T (by simpa [List.mem_cons] using h)

theorem come_5399 (hw : wp t = 8) : W.Comes t 5399 0 :=
  all_come S told_all_right (P := fun t => wp t = 8) (fun h h' => h.2 ▸ h') (togQ.1 5399 (by simp)).1 (togQ.1 5399 (by simp)).2 (fun {t i} hw hs => stand_ahead a5399 (by rw [hw]; exact (by decide : ∀ r < 2, (196608 : Nat).testBit (2 * 8 + r) = true) _ (rk_lt t)) (shun5396 hw) hs fun hr h => not_task S T h hr) (by decide) t hw
theorem free_ends (hpc : W.pc t i = 5399) : ¬W.Rests t i := no_5399 S (fun _ h _ => come_5399 S T h) hpc
theorem come_5403 (hw : 8 ≤ wp t) : W.Comes t 5403 0 :=
  all_come S told_all_right (P := fun t => 8 ≤ wp t) (fun h h' => h.2 ▸ h') (togQ.1 5403 (by simp)).1 (togQ.1 5403 (by simp)).2 (fun {t i} hw hs => stand_ahead a5403 (mask_ep W hw) shuns_nil hs fun hr h => by
    simp only [List.mem_cons] at h
    rcases h with h | h | h | h | h | h
    · exact not_task S T (by simp [h]) hr
    · exact not_task S T (by simp [h]) hr
    · exact not_task S T (by simp [h]) hr
    · exact not_task S T (by simp [h]) hr
    · exact free_ends S T h hr
    · exact T (by simpa [List.mem_cons] using h) hr) (by decide) t hw

/-- The line at which a warp comes to barrier 9, and how it is there for the first time. -/
theorem come_nine (hw : 4 ≤ wp t) : ∃ i < (W.runs t).length, W.Past t i ∧ W.pc t i ∈ barLs 9 ∧ cntL (barLs 9) (W.st t) i = 0 ∧ (W.Done t i ∨ W.Rests t i) := by
  have r2 := rk_lt t
  have w16 := W.wp_lt t
  have go : ∀ {p m : Nat} {l l' : List (Nat × Nat × Int)} {L : List Nat} (w : Nat), w < 8 → wp t = w → p ∈ [577, 1919, 2346, 2729, 5399, 5403, 5406, 5419, 5430, 5922] → p ∈ barLs 9 → p ≠ 5923 → (∀ r < 2, m.testBit (2 * w + r) = true) → (tabX m [] l [(p, 1)] && aheadOk m l p L) = true → (∀ q ∈ L, q ∈ 119 :: 146 :: 241 :: 1199 :: taskLs) → tabX m [] l' (bw 9) = true → tab l' p = some ((0 : Nat) : Int) →
      ∃ i < (W.runs t).length, W.Past t i ∧ W.pc t i ∈ barLs 9 ∧ cntL (barLs 9) (W.st t) i = 0 ∧ (W.Done t i ∨ W.Rests t i) := fun {p m l l' L} w _ hw hp hb hne hm ok hL hn h0 => by
    obtain ⟨i, h1, h2, h3, -, h5⟩ := all_come S told_all_right (P := fun t => wp t = w) (K := p) (n := 0) (fun h h' => h.2 ▸ h') (togQ.1 p hp).1 (togQ.1 p hp).2 (fun {t i} hw hs => stand_ahead ok (by rw [hw]; exact hm _ (rk_lt t)) shuns_nil hs fun hr h => by
      have h := hL _ h
      simp only [List.mem_cons] at h
      rcases h with h | h | h | h | h
      · exact not_task S T (by simp [h]) hr
      · exact not_task S T (by simp [h]) hr
      · exact not_task S T (by simp [h]) hr
      · exact no_1199 S told_all_right h hr
      · exact T (by simpa [List.mem_cons] using h) hr) hne t hw
    exact ⟨i, h1, h2, by rw [h3]; exact hb, lapX hn (by decide) (by rw [hw]; exact hm _ (rk_lt t)) shuns_nil h1 h2 (by rw [h3]; exact h0), h5⟩
  obtain ⟨b4, b5, b6, b7⟩ := a4567
  obtain ⟨c4, c5, c6, c7, c8⟩ := nines
  rcases (by omega : wp t = 4 ∨ wp t = 5 ∨ wp t = 6 ∨ wp t = 7 ∨ 8 ≤ wp t) with h | h | h | h | h
  · exact go 4 (by decide) h (p := 5922) (by simp) (by decide) (by decide) (by decide) b4 (by decide) c4 (by decide)
  · exact go 5 (by decide) h (p := 1919) (by simp) (by decide) (by decide) (by decide) b5 (by decide) c5 (by decide)
  · exact go 6 (by decide) h (p := 2346) (by simp) (by decide) (by decide) (by decide) b6 (by decide) c6 (by decide)
  · exact go 7 (by decide) h (p := 2729) (by simp) (by decide) (by decide) (by decide) b7 (by decide) c7 (by decide)
  · obtain ⟨i, h1, h2, h3, -, h5⟩ := come_5403 S T h
    exact ⟨i, h1, h2, by rw [h3]; decide, lapX c8 (by decide) (mask_ep W h) shuns_nil h1 h2 (by rw [h3]; decide), h5⟩
/-- **Nobody halts at barrier 9.** -/
theorem no_nine (hpc : W.pc t i ∈ barLs 9) : ¬W.Rests t i := fun h => by
  have hs : W.Stands t i := .inl h
  have hw : wp t ∈ barW (9 : Fin 16) := bar_warp (b := 9) hs ((by decide : ∀ p ∈ barLs 9, ∀ w < 16, barOf p w = 9) _ hpc) ((by decide +kernel : ∀ p ∈ barLs 9, barI (line p).2 = true) _ hpc)
  have w4 : ∀ {u : Thread k}, wp u ∈ barW (9 : Fin 16) → 4 ≤ wp u := fun {u} h => by
    have h : wp u ∈ [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
  refine no_bar S (b := 9) (m := 0) (fun u hu hw => ?_) h hpc hw ?_
  · obtain ⟨i, h1, h2, h3, h4, h5⟩ := come_nine S T (w4 hw); exact ⟨i, h1, h2, h3, h4, h5⟩
  · obtain ⟨c4, c5, c6, c7, c8⟩ := nines
    have hr := role hs.lt hs.past ((by decide : ∀ p ∈ barLs 9, 24 ≤ p) _ hpc)
    have key := (by decide +kernel : ∀ p ∈ barLs 9, ∀ j < 32, (roleAt p).testBit j = true → ((768 : Nat).testBit j = true ∧ p = 5922) ∨ ((3072 : Nat).testBit j = true ∧ p = 1919) ∨ ((12288 : Nat).testBit j = true ∧ p = 2346) ∨ ((49152 : Nat).testBit j = true ∧ p = 2729) ∨ ((4294901760 : Nat).testBit j = true ∧ p = 5403)) _ hpc _ (by have := W.wp_lt t; have := rk_lt t; omega) hr
    rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact lapX c4 (by decide) h1 shuns_nil hs.lt hs.past (by rw [h2]; decide)
    · exact lapX c5 (by decide) h1 shuns_nil hs.lt hs.past (by rw [h2]; decide)
    · exact lapX c6 (by decide) h1 shuns_nil hs.lt hs.past (by rw [h2]; decide)
    · exact lapX c7 (by decide) h1 shuns_nil hs.lt hs.past (by rw [h2]; decide)
    · exact lapX c8 (by decide) h1 shuns_nil hs.lt hs.past (by rw [h2]; decide)
end World
end Lachesis.MegaMoe
