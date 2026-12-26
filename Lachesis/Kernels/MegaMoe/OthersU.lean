import Kernels.MegaMoe.OthersQ
import Kernels.MegaMoe.OthersK

/-! # The epilogue's farewell ends, if nobody halts at a task -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u v : Thread k} {i j K n : Nat} {a : Access Loc Empty .thread} {rc : Rec} {N : Nat → Nat}

/-- Wherever a thread of a role of `m` meets its warp or stands for good, it has not been at the line of the first table, or it has at the second's. -/
def behindOk (m : Nat) (lK lp : List (Nat × Nat × Int)) : Bool := (List.range len).all fun q => Nat.beq (Nat.land (roleAt q) m) 0 || !((line q).2.mask.isSome || standLs.any (Nat.beq q)) || decide (tab lK q = some 0) || decide (tab lp q = some 1)
def e5411 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (240, 245, 0), (246, 248, 0), (1170, 1172, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 3583, 0), (3613, 4218, 0), (4247, 4857, 0), (4886, 5412, 0), (5412, 5873, 1), (5923, 5924, 1)]
def e5426 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (240, 245, 0), (246, 248, 0), (1170, 1172, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 3583, 0), (3613, 4218, 0), (4247, 4857, 0), (4886, 5427, 0), (5427, 5873, 1), (5923, 5924, 1)]
def e2753 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (240, 245, 0), (246, 248, 0), (1170, 1172, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 2754, 0), (2754, 3583, 1), (3613, 4218, 1), (4247, 4857, 1), (4886, 5873, 1), (5923, 5924, 1)]
theorem t5411 : tabX 196608 [(5407, 5417)] e5411 [(5411, 1)] = true ∧ tabX 196608 [] e5406 [(5406, 1)] = true ∧ behindOk 196608 e5406 e5411 = true := by decide +kernel
theorem line5407 : line 5407 = (some (4924, true), .bra 5417) ∧ look (bankAt 5407) 4924 = some (.binary (.setp .ne 32 false) (.binary (.shl 32) (.binary (.add 32) (.var 284) (.lit 4294967288)) (.lit 5)) (.unary (.neg 32) (.unary .mov (.var 2)))) := by decide +kernel

namespace World
/-- **What a warp's line makes one of its threads do**: a thread whose warp has passed line `K` of all its lanes has been at line `p` behind it, if each way to a later meeting or a later wait leads there. -/
theorem doer (S : W.Stopped) (R : ∀ W : World k d C, Totals W (rowsOf C (rows k))) {m p : Nat} {XK X : List (Nat × Nat)} {lK lp : List (Nat × Nat × Int)} (hm : m.testBit (2 * wp u + rk u) = true) (hX : W.Shuns u X) (hXK : W.Shuns u XK) (okK : tabX m XK lK [(K, 1)] = true) (okp : tabX m X lp [(p, 1)] = true) (hK : together K = true) (hK4 : 24 ≤ K)
    (cover : behindOk m lK lp = true) (HK : ∀ {v : Thread k} {i : Nat}, Mate u v → W.Stands v i → 1 ≤ cnt (W.st v) K i) : ∃ i < (W.runs u).length, W.Past u (i + 1) ∧ W.pc u i = p := by
  have go : ∀ {i}, i < (W.runs u).length → W.Past u i → 24 ≤ W.pc u i → 1 ≤ cnt (W.st u) K i → ((line (W.pc u i)).2.mask.isSome ∨ W.pc u i ∈ standLs) → ∃ i < (W.runs u).length, W.Past u (i + 1) ∧ W.pc u i = p := fun {i} hi hp h24 h1 h2 => by
    have hl := (W.way u).pc_lt hi
    have hr := role hi hp h24
    have h3 := List.all_eq_true.1 cover _ (List.mem_range.2 hl)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h3
    rcases h3 with ((h3 | h3) | h3) | h3
    · exfalso
      have := congrArg (Nat.testBit · (2 * wp u + rk u)) (Nat.beq_eq.symm ▸ h3 : Nat.land (roleAt (W.pc u i)) m = 0)
      rw [show Nat.land (roleAt (W.pc u i)) m = roleAt (W.pc u i) &&& m from rfl] at this
      simp only [Nat.testBit_and, hr, hm, Nat.zero_testBit] at this
      exact absurd this (by simp)
    · exfalso
      rw [Bool.not_eq_true', Bool.or_eq_false_iff] at h3
      rcases h2 with h2 | h2
      · rw [show (line (W.st u i).pc).2.mask.isSome = true from h2] at h3; cases h3.1
      · have : standLs.any (Nat.beq (W.pc u i)) = true := List.any_eq_true.2 ⟨_, h2, Nat.beq_refl _⟩
        rw [show standLs.any (Nat.beq (W.st u i).pc) = true from this] at h3; cases h3.2
    · have := cnt_at (a := 0) okK hm hXK hi hp h3; omega
    · have := cnt_at (a := 1) okp hm hX hi hp h3
      obtain ⟨j, h4, h5, -⟩ := (W.way u).nth (show 0 < cnt (W.st u) p i by omega)
      exact ⟨j, by omega, hp.mono h4, h5⟩
  have stand : ∀ {i}, W.Stands u i → ∃ i < (W.runs u).length, W.Past u (i + 1) ∧ W.pc u i = p := fun {i} hs =>
    go hs.lt hs.past ((by decide : ∀ p ∈ standLs, 24 ≤ p) _ (stands_in hs)) (HK ⟨rfl, rfl⟩ hs) (.inr (stands_in hs))
  rcases S.stands u with ⟨h1, h2⟩ | ⟨i, j, a, h⟩
  · obtain ⟨j, g1, g2, -⟩ := (W.way u).nth (left_by R h1 h2)
    exact stand (.inr ⟨g1, h1.mono g1.le, g2⟩)
  · by_cases hat : W.AtMeet u i a
    · obtain ⟨v, iv, jv, av, g1, g2, g3, g4⟩ := mate_halts S R _ h hat rfl
      have h1 := (HK g1 (.inl ⟨_, _, g2, g3⟩)).trans (g4 K hK)
      have h2 := (h.met hat).1
      obtain ⟨j, g5, g6, -⟩ := (W.way u).nth (show 0 < cnt (W.st u) K i by omega)
      by_cases h24 : 24 ≤ W.pc u i
      · exact go h.lt h.past h24 h1 (.inl h2)
      · exfalso
        have := (W.way u).past23 (i := j) (by have := h.lt; omega) (show 24 ≤ (W.st u j).pc by rw [g6]; exact hK4) g5.le h.lt.le
        exact h24 this
    · exact stand (.inl ⟨_, _, h, hat⟩)

/-- **Threads of a block's epilogue come to each of its last two meetings for one phase.** -/
theorem same_last (hc : t.1.val = u.1.val) (ht : 8 ≤ wp t) (hu : 8 ≤ wp u) {p : Nat} (hp5 : p = 5406 ∨ p = 5419) (hi : i < (W.runs t).length) (hj : j < (W.runs u).length) (hp : W.Past t i) (hq : W.Past u j) (h : W.pc t i = p) (h' : W.pc u j = p) : cntL (barLs 2) (W.st u) j = cntL (barLs 2) (W.st t) i := by
  have key : ∀ {t u : Thread k} {i j : Nat}, t.1.val = u.1.val → 8 ≤ wp t → 8 ≤ wp u → i < (W.runs t).length → j < (W.runs u).length → W.Past t i → W.Past u j → W.pc t i = p → W.pc u j = p → ¬cntL (barLs 2) (W.st t) i < cntL (barLs 2) (W.st u) j := fun {t u i j} hc ht hu hi hj hp hq h h' hlt => by
    obtain ⟨j', h1, h2, h3⟩ := cntL_at hlt
    have h4 := last_same hc ht hu hi (h1.trans hj) hp (hq.mono h1.le) (h ▸ hp5) h2 h3
    have h5 := (W.way u).cnt_mono (K := p) (show j' + 1 ≤ j from h1)
    simp only [cnt, show (W.st u j').pc = p from h4.trans h, ite_true] at h5
    obtain ⟨-, c1, c2⟩ := ep_counts hj (by rw [h']; rcases hp5 with h | h <;> rw [h] <;> decide)
    rw [h'] at c1
    rcases hp5 with rfl | rfl
    · rw [ite_eq_left (by decide)] at c1; omega
    · omega
  have a := key hc ht hu hi hj hp hq h h'
  have b := key hc.symm hu ht hj hi hq hp h' h
  omega
theorem in2 : wp t ∈ barW (2 : Fin 16) ↔ 8 ≤ wp t ∧ wp t < 16 := by
  change wp t ∈ [8, 9, 10, 11, 12, 13, 14, 15] ↔ _; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

/-- **Nobody halts at one of the epilogue's last two meetings**, if all its warps have come. -/
theorem no_two (S : W.Stopped) {p : Nat} (hp5 : p = 5406 ∨ p = 5419) (H : ∀ u : Thread k, 8 ≤ wp u → W.Comes u p 0) (hpc : W.pc t i = p) : ¬W.Rests t i := fun h => by
  have hs : W.Stands t i := .inl h
  have hb : ∀ {q}, q = p → q ∈ barLs 2 := fun h => by rw [h]; rcases hp5 with h | h <;> rw [h] <;> decide
  have hw : wp t ∈ barW (2 : Fin 16) := bar_warp (b := 2) hs (by rw [hpc]; rcases hp5 with h | h <;> rw [h] <;> decide) (by rw [hpc]; rcases hp5 with h | h <;> rw [h] <;> decide +kernel)
  refine no_bar S (b := 2) (m := cntL (barLs 2) (W.st t) i) (fun u hu hw' => ?_) h (hb hpc) hw rfl
  obtain ⟨i', h1, h2, h3, -, h5⟩ := H u (in2.1 hw').1
  exact ⟨i', h1, h2, hb h3, same_last (congrArg Fin.val hu.symm) (in2.1 hw).1 (in2.1 hw').1 hp5 hs.lt h1 hs.past h2 hpc h3, h5⟩

theorem shun5407 (hw : wp t = 8) (h0 : ln t = 0) : W.Shuns t [(5407, 5417)] := fun x hx => by
  rw [List.mem_singleton.1 hx]
  exact shun_br line5407.1 line5407.2 (fun i h1 h2 h3 => by
    have h4 : W.ρ t i 284 = wp t := (fit h1.le h2 (by omega)).1.base 284 rfl
    simp only [Term.eval, op_mov, ln_num h1.le, h4, h0, hw]; decide) (by decide)

variable (S : W.Stopped) (T : ∀ {t : Thread k} {i : Nat}, W.pc t i ∈ taskLs → ¬W.Rests t i)
include S T

theorem come_5406 (hw : 8 ≤ wp t) : W.Comes t 5406 0 :=
  all_come S told_all_right (P := fun t => 8 ≤ wp t) (fun h h' => h.2 ▸ h') (togQ.1 5406 (by simp)).1 (togQ.1 5406 (by simp)).2 (fun {t i} hw hs => stand_ahead a5406 (mask_ep W hw) shuns_nil hs fun hr h => by
    simp only [List.mem_cons] at h
    rcases h with h | h | h | h | h | h | h
    · exact not_task S T (by simp [h]) hr
    · exact not_task S T (by simp [h]) hr
    · exact not_task S T (by simp [h]) hr
    · exact not_task S T (by simp [h]) hr
    · exact free_ends S T h hr
    · exact no_nine S T (by rw [h]; decide) hr
    · exact T (by simpa [List.mem_cons] using h) hr) (by decide) t hw
theorem no_5406 (hpc : W.pc t i = 5406) : ¬W.Rests t i := no_two S (.inl rfl) (fun _ h => come_5406 S T h) hpc

/-- Each block has added to the farewell's word. -/
theorem all_add (c : Nat) (hc : c < 148) : ∃ a ∈ W.adds 4, W.H.ctaOf a = c := by
  have hg : (4, 5411) ∈ gates := by decide
  obtain ⟨u, h1, h2, h3⟩ := W.thread c 8 0 hc (by decide) (by decide)
  obtain ⟨b1, b2, b3⟩ := t5411
  obtain ⟨i, g1, g2, g3⟩ := doer (K := 5406) (p := 5411) S told_all_right (by rw [h2]; exact (by decide : ∀ r < 2, (196608 : Nat).testBit (2 * 8 + r) = true) _ (rk_lt u)) (shun5407 h2 h3) shuns_nil b2 b1 (togQ.1 5406 (by simp)).1 (by decide) b3 fun {v i} hm hs => by
    have hw : 8 ≤ wp v := by rw [← hm.2, h2]
    rcases stand_ahead a5406 (mask_ep W hw) shuns_nil hs (fun hr h => by
      simp only [List.mem_cons] at h
      rcases h with h | h | h | h | h | h | h
      · exact not_task S T (by simp [h]) hr
      · exact not_task S T (by simp [h]) hr
      · exact not_task S T (by simp [h]) hr
      · exact not_task S T (by simp [h]) hr
      · exact free_ends S T h hr
      · exact no_nine S T (by rw [h]; decide) hr
      · exact T (by simpa [List.mem_cons] using h) hr) with h | ⟨h, -⟩
    · exact h
    · exact absurd (hs.resolve_right fun h1 => by rw [h1.2.2] at h; cases h) (no_5406 S T h)
  have hr := List.getElem?_eq_getElem g1
  have hd : W.Done u i := g2 i (Nat.lt_succ_self i)
  have hv := done_step g1 hd
  obtain ⟨x, pk, g4, -⟩ := gate_rec hg g1 (g2.mono (Nat.le_succ i)) g3 hv
  obtain ⟨a, ha⟩ := hd ((own_of hr).2 (by rw [g4]; rfl) : ownAt W.runs u i 0 0 = some (gateE k 4 u.1 x))
  obtain ⟨l0, hl0⟩ : ∃ l, l ∈ gl k (bufA k + 4) 4 := by
    obtain ⟨-, h⟩ := gl_at W (v := bufA k + 4) (w := 4) (by omega) (by omega)
    obtain ⟨l, hl, -⟩ := h 0 (by decide); exact ⟨l, List.mem_of_getElem? hl⟩
  exact ⟨a, (gate_adds hg).2 (gate_writer hg hl0 (by simp only [Exec.In, Exec.fp, ha, Ev.fp]; exact hl0) (by simp [Exec.Writes, Exec.acc?, ha, Op.writes, Op.mapR]) (not_init_own ha)), (cta_own ha).trans h1⟩
theorem no_5414 (hpc : W.pc t i = 5414 ∨ W.pc t i = 5416) : ¬W.Rests t i := no_meeting (o := 4) (p := 5411) (by decide) S (all_add S T) hpc

/-- What is over when the epilogue comes to its last meeting. -/
theorem no_late (h : W.pc t i ∈ 119 :: 146 :: 241 :: 2758 :: 5399 :: 5403 :: 5406 :: 5414 :: 5416 :: taskLs) : ¬W.Rests t i := fun hr => by
  simp only [List.mem_cons] at h
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact not_task S T (by simp [h]) hr
  · exact not_task S T (by simp [h]) hr
  · exact not_task S T (by simp [h]) hr
  · exact not_task S T (by simp [h]) hr
  · exact free_ends S T h hr
  · exact no_nine S T (by rw [h]; decide) hr
  · exact no_5406 S T h hr
  · exact no_5414 S T (.inl h) hr
  · exact no_5414 S T (.inr h) hr
  · exact T (by simpa [List.mem_cons] using h) hr
theorem come_5419 (hw : 8 ≤ wp t) : W.Comes t 5419 0 :=
  all_come S told_all_right (P := fun t => 8 ≤ wp t) (fun h h' => h.2 ▸ h') (togQ.1 5419 (by simp)).1 (togQ.1 5419 (by simp)).2 (fun {t i} hw hs => stand_ahead a5419 (mask_ep W hw) shuns_nil hs fun hr h => no_late S T h hr) (by decide) t hw
theorem no_5419 (hpc : W.pc t i = 5419) : ¬W.Rests t i := no_two S (.inr rfl) (fun _ h => come_5419 S T h) hpc
theorem come_5430 (hw : 8 ≤ wp t) : W.Comes t 5430 0 :=
  all_come S told_all_right (P := fun t => 8 ≤ wp t) (fun h h' => h.2 ▸ h') (togQ.1 5430 (by simp)).1 (togQ.1 5430 (by simp)).2 (fun {t i} hw hs => stand_ahead a5430 (mask_ep W hw) shuns_nil hs fun hr h => by
    by_cases h9 : W.pc t i = 5419
    · exact no_5419 S T h9 hr
    · exact no_late S T (by simp only [List.mem_cons] at h ⊢; tauto) hr) (by decide) t hw
/-- **Nobody halts at the pulls' second barrier.** -/
theorem no_577 (hpc : W.pc t i = 577 ∨ W.pc t i = 5430) : ¬W.Rests t i := fun h => by
  have hs : W.Stands t i := .inl h
  have hw : wp t ∈ barW (1 : Fin 16) := bar_warp (b := 1) hs (by rcases hpc with h | h <;> rw [h] <;> decide) (by rcases hpc with h | h <;> rw [h] <;> decide +kernel)
  refine no_bar S (b := 1) (m := 1) (fun u hu hw => ?_) h (by rcases hpc with h | h <;> rw [h] <;> decide) hw (by rcases hpc with h | h; exacts [lap1 hs.lt (by rw [h]; rfl), lap1' hs.lt (by rw [h]; rfl)])
  rcases in1.1 hw with hw | ⟨hw, -⟩
  · obtain ⟨i', h1, h2, h3, -, h5⟩ := come_577 S hw
    exact ⟨i', h1, h2, by rw [h3]; decide, lap1 h1 (by rw [h3]; rfl), h5⟩
  · obtain ⟨i', h1, h2, h3, -, h5⟩ := come_5430 S T hw
    exact ⟨i', h1, h2, by rw [h3]; decide, lap1' h1 (by rw [h3]; rfl), h5⟩
end World
end Lachesis.MegaMoe
