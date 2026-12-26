import Kernels.MegaMoeEightGpus.OthersQ
import Kernels.MegaMoeEightGpus.FarewellAll

/-! # The epilogue's farewell ends, if nobody halts at a task -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u v : Thread k} {i j K n : Nat} {a : Access Loc Empty .thread} {rc : Rec} {N : Nat → Nat}

/-- Wherever a thread of a role of `m` meets its warp or stands for good, it has not been at the line of the first table, or it has at the second's. -/
def behindOk (m : Nat) (lK lp : List (Nat × Nat × Int)) : Bool := (List.range len).all fun q => Nat.beq (Nat.land (roleAt q) m) 0 || !((line q).2.mask.isSome || standLs.any (Nat.beq q)) || decide (tab lK q = some 0) || decide (tab lp q = some 1)
/-- How often lane 0 of warp 8 has been at line 5783, by the line where it stands. -/
def e5411 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 283, 0), (284, 286, 0), (1088, 1090, 0), (1102, 1107, 0), (3249, 4045, 0), (4056, 4577, 0), (4591, 5129, 0), (5143, 5784, 0), (5784, 6483, 1), (6486, 6487, 1), (6492, 6502, 0)]
/-- How often a lane that tells the ranks has been at line 5799, by the line where it stands; -/
def e5426 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 283, 0), (284, 286, 0), (1088, 1090, 0), (1102, 1107, 0), (3249, 4045, 0), (4056, 4577, 0), (4591, 5129, 0), (5143, 5800, 0), (5800, 6483, 1), (6486, 6487, 1), (6492, 6502, 0)]
/-- and at line 3273. -/
def e2753 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 283, 0), (284, 286, 0), (1088, 1090, 0), (1102, 1107, 0), (3249, 3274, 0), (3274, 4045, 1), (4056, 4577, 1), (4591, 5129, 1), (5143, 6483, 1), (6486, 6487, 1), (6492, 6502, 1)]
theorem t5411 : tabX 196608 [(5779, 5785)] e5411 [(5783, 1)] = true ∧ tabX 196608 [] e5406 [(5777, 1)] = true ∧ behindOk 196608 e5406 e5411 = true := by decide +kernel
theorem line5407 : line 5779 = (some (5136, true), .bra 5785) ∧ look (bankAt 5779) 5136 = some (.binary (.setp .ne 32 false) x3273 (.lit 0)) := by decide +kernel

namespace World
/-- **What a warp's line makes one of its threads do**: a thread whose warp has passed line `K` of all its lanes has been at line `p` behind it, if each way to a later meeting or a later wait leads there. -/
theorem doer (S : W.Stuck) {m p : Nat} {XK X : List (Nat × Nat)} {lK lp : List (Nat × Nat × Int)} (hm : m.testBit (2 * wp u + rk u) = true) (hX : W.Shuns u X) (hXK : W.Shuns u XK) (okK : tabX m XK lK [(K, 1)] = true) (okp : tabX m X lp [(p, 1)] = true) (hK : together K = true) (hK4 : 24 ≤ K ∧ K < 6503)
    (cover : behindOk m lK lp = true) (HK : ∀ {v : Thread k} {i : Nat}, Mate u v → W.Stands v i → 1 ≤ cnt (W.st v) K i) : ∃ i < (W.runs u).length, W.Past u (i + 1) ∧ W.pc u i = p := by
  have go : ∀ {i}, i < (W.runs u).length → W.Past u i → 24 ≤ W.pc u i ∧ W.pc u i < 6503 → 1 ≤ cnt (W.st u) K i → ((line (W.pc u i)).2.mask.isSome ∨ W.pc u i ∈ standLs) → ∃ i < (W.runs u).length, W.Past u (i + 1) ∧ W.pc u i = p := fun {i} hi hp h24 h1 h2 => by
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
    · have := cnt_at (a := 0) okK hm hXK hi hp h3 h24.2; omega
    · have := cnt_at (a := 1) okp hm hX hi hp h3 h24.2
      obtain ⟨j, h4, h5, -⟩ := (W.way u).nth (show 0 < cnt (W.st u) p i by omega)
      exact ⟨j, by omega, hp.mono h4, h5⟩
  have stand : ∀ {i}, W.Stands u i → ∃ i < (W.runs u).length, W.Past u (i + 1) ∧ W.pc u i = p := fun {i} hs =>
    go hs.lt hs.past (stand_lt hs) (HK ⟨rfl, rfl⟩ hs) (.inr (stands_in hs))
  rcases S.stands u with h1 | ⟨i, j, a, h⟩
  · obtain ⟨j, g1, g2, -⟩ := (W.way u).nth (left_by S.toStopped h1)
    exact stand (.inr ⟨g1, h1.1.mono g1.le, g2⟩)
  · by_cases hat : W.AtMeet u i a
    · obtain ⟨v, iv, jv, av, g1, g2, g3, g4⟩ := mate_halts S.toStopped _ h hat rfl
      have h1 := (HK g1 (.inl ⟨_, _, g2, g3⟩)).trans (g4 K hK)
      have h2 := (h.met hat).1
      obtain ⟨j, g5, g6, -⟩ := (W.way u).nth (show 0 < cnt (W.st u) K i by omega)
      have hlt := h.lt
      have hj : skip (env k u) ≤ j := (W.way u).skip_le (by omega) (show (W.st u j).pc < tlen by rw [g6]; exact hK4.2)
      have h24 : 24 ≤ (W.st u i).pc := (W.way u).past23 (i := j) hj (by omega) (by rw [g6]; exact hK4.1) g5.le hlt.le
      have h65 : W.pc u i < 6503 := (W.way u).lt_text (by omega) hlt
      exact go h.lt h.past ⟨h24, h65⟩ h1 (.inl h2)
    · exact stand (.inl ⟨_, _, h, hat⟩)

/-- **Threads of a block's epilogue come to each of its last two meetings for one phase.** -/
theorem same_last (hc : t.1.val = u.1.val) (ht : 8 ≤ wp t) (hu : 8 ≤ wp u) {p : Nat} (hp5 : p = 5777 ∨ p = 5787) (hi : i < (W.runs t).length) (hj : j < (W.runs u).length) (hp : W.Past t i) (hq : W.Past u j) (h : W.pc t i = p) (h' : W.pc u j = p) : cntL (barLs 2) (W.st u) j = cntL (barLs 2) (W.st t) i := by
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
theorem no_two (S : W.Stuck) {p : Nat} (hp5 : p = 5777 ∨ p = 5787) (H : ∀ u : Thread k, 8 ≤ wp u → W.Comes u p 0) (hpc : W.pc t i = p) : ¬W.Rests t i := fun h => by
  have hs : W.Stands t i := .inl h
  have hb : ∀ {q}, q = p → q ∈ barLs 2 := fun h => by rw [h]; rcases hp5 with h | h <;> rw [h] <;> decide
  have hw : wp t ∈ barW (2 : Fin 16) := bar_warp (b := 2) hs (by rw [hpc]; rcases hp5 with h | h <;> rw [h] <;> decide) (by rw [hpc]; rcases hp5 with h | h <;> rw [h] <;> decide +kernel)
  refine no_bar S.toStopped (b := 2) (m := cntL (barLs 2) (W.st t) i) (fun u hu hw' => ?_) h (hb hpc) hw rfl
  obtain ⟨i', h1, h2, h3, -, h5⟩ := H u (in2.1 hw').1
  exact ⟨i', h1, h2, hb h3, same_last (congrArg Fin.val hu.symm) (in2.1 hw).1 (in2.1 hw').1 hp5 hs.lt h1 hs.past h2 hpc h3, h5⟩

theorem shun5407 (hw : wp t = 8) (h0 : ln t = 0) : W.Shuns t [(5779, 5785)] := fun x hx => by
  rw [List.mem_singleton.1 hx]
  exact shun_br line5407.1 line5407.2 (fun i h1 h2 h3 => by
    have h4 : W.ρ t i 284 = wp t := (wp_num h1.le h2 (by omega)).1
    simp only [x3273, Term.eval, op_mov, ln_num h1.le, h4, h0, hw]; decide) (by decide)

variable (S : W.Stuck) (T : ∀ {t : Thread k} {i : Nat}, W.pc t i ∈ taskLs → ¬W.Rests t i)
include S T

theorem no_5403 (h : W.pc t i ∈ 119 :: 146 :: 278 :: 3278 :: 5771 :: 5774 :: taskLs) : ¬W.Rests t i := by
  by_cases h1 : W.pc t i = 5771
  · exact free_ends S T h1
  by_cases h2 : W.pc t i = 5774
  · exact no_nine S T (by rw [h2]; decide)
  · exact not_task S T (by simp only [List.mem_cons] at h ⊢; tauto)
theorem come_5406 (hw : 8 ≤ wp t) : W.Comes t 5777 0 :=
  all_come S.toStopped (P := fun t => 8 ≤ wp t) (fun h h' => h.2 ▸ h') (togQ.1 5777 (by simp)).1 (togQ.1 5777 (by simp)).2 (fun {t i} hw hs => stand_ahead a5406 (mask_ep W hw) shuns_nil hs fun hr h => no_5403 S T h hr) (by decide) t hw
theorem no_5406 (hpc : W.pc t i = 5777) : ¬W.Rests t i := no_two S (.inl rfl) (fun _ h => come_5406 S T h) hpc

/-- Each block has added to the farewell's word. -/
theorem all_add (c : Nat) (hc : c < 148) : ∃ a ∈ W.adds 4, (W.H.ctaOf a).2 = c := by
  have hg : (4, 5783) ∈ gates := by decide
  obtain ⟨u, h1, h2, h3⟩ := W.thread c 8 0 hc (by decide) (by decide)
  obtain ⟨b1, b2, b3⟩ := t5411
  obtain ⟨i, g1, g2, g3⟩ := doer (K := 5777) (p := 5783) S (by rw [h2]; exact mask8 _ (rk_lt u)) (shun5407 h2 h3) shuns_nil b2 b1 (togQ.1 5777 (by simp)).1 (by decide) b3 fun {v i} hm hs => by
    have hw : 8 ≤ wp v := by rw [← hm.2, h2]
    rcases stand_ahead a5406 (mask_ep W hw) shuns_nil hs (fun hr h => no_5403 S T h hr) with h | ⟨h, -⟩
    · exact h
    · exact absurd (hs.resolve_right fun h1 => by rw [h1.2.2] at h; cases h) (no_5406 S T h)
  obtain ⟨x, pk, g4, -⟩ := gate_rec hg g1 (g2.mono (Nat.le_succ i)) g3
  obtain ⟨a, ha⟩ := there g1 (g2 i (Nat.lt_succ_self i)) g4
  exact ⟨a, (gate_adds hg).2 ⟨u, i, x, ha, g3, g1, g2.mono (Nat.le_succ i)⟩, (congrArg Prod.snd (cta_own ha)).trans h1⟩
theorem no_5414 (hpc : W.pc t i = 5784) : ¬W.Rests t i := no_meeting (o := 4) (p := 5783) (by decide) S (all_add S T) hpc

/-- What is over when the epilogue comes to its last meeting. -/
theorem no_late (h : W.pc t i ∈ 119 :: 146 :: 278 :: 3278 :: 5771 :: 5774 :: 5777 :: 5784 :: taskLs) : ¬W.Rests t i := by
  by_cases h1 : W.pc t i = 5777
  · exact no_5406 S T h1
  by_cases h2 : W.pc t i = 5784
  · exact no_5414 S T h2
  · exact no_5403 S T (by simp only [List.mem_cons] at h ⊢; tauto)
theorem come_5419 (hw : 8 ≤ wp t) : W.Comes t 5787 0 :=
  all_come S.toStopped (P := fun t => 8 ≤ wp t) (fun h h' => h.2 ▸ h') (togQ.1 5787 (by simp)).1 (togQ.1 5787 (by simp)).2 (fun {t i} hw hs => stand_ahead a5419 (mask_ep W hw) shuns_nil hs fun hr h => no_late S T h hr) (by decide) t hw
theorem no_5419 (hpc : W.pc t i = 5787) : ¬W.Rests t i := no_two S (.inr rfl) (fun _ h => come_5419 S T h) hpc
theorem come_5430 (hw : 8 ≤ wp t) : W.Comes t 5803 0 :=
  all_come S.toStopped (P := fun t => 8 ≤ wp t) (fun h h' => h.2 ▸ h') (togQ.1 5803 (by simp)).1 (togQ.1 5803 (by simp)).2 (fun {t i} hw hs => stand_ahead a5430 (mask_ep W hw) shuns_nil hs fun hr h => by
    by_cases h9 : W.pc t i = 5787
    · exact no_5419 S T h9 hr
    · exact no_late S T (by simp only [List.mem_cons] at h ⊢; tauto) hr) (by decide) t hw
/-- **Nobody halts at the pulls' second barrier.** -/
theorem no_577 (hpc : W.pc t i = 784 ∨ W.pc t i = 5803) : ¬W.Rests t i := fun h => by
  have hs : W.Stands t i := .inl h
  have hw : wp t ∈ barW (1 : Fin 16) := bar_warp (b := 1) hs (by rcases hpc with h | h <;> rw [h] <;> decide) (by rcases hpc with h | h <;> rw [h] <;> decide +kernel)
  refine no_bar S.toStopped (b := 1) (m := 1) (fun u hu hw => ?_) h (by rcases hpc with h | h <;> rw [h] <;> decide) hw (by
    rcases hpc with h | h
    exacts [lap1 ((bar1_part hs).1 (.inr h)) hs.lt hs.past (by rw [h]; decide), lap1' ((bar1_part hs).2 (.inr h)) hs.lt hs.past (by rw [h]; decide)])
  rcases in1.1 hw with hw | ⟨hw, -⟩
  · obtain ⟨i', h1, h2, h3, -, h5⟩ := come_577 S hw
    exact ⟨i', h1, h2, by rw [h3]; decide, lap1 hw h1 h2 (by rw [h3]; decide), h5⟩
  · obtain ⟨i', h1, h2, h3, -, h5⟩ := come_5430 S T hw
    exact ⟨i', h1, h2, by rw [h3]; decide, lap1' hw h1 h2 (by rw [h3]; decide), h5⟩

/-! ## What a lane of block 0 tells the ranks -/
omit S T in
theorem _root_.Lachesis.MegaMoeEightGpus.mark_tabs : tabX 196608 [(3268, 3274)] e2753 [(3273, 1)] = true ∧ tabX 196608 [] e2758 [(3278, 1)] = true ∧ behindOk 196608 e2758 e2753 = true ∧ tabX 196608 [(5788, 5800)] e5426 [(5799, 1)] = true ∧ tabX 196608 [] e5419 [(5787, 1)] = true ∧ behindOk 196608 e5419 e5426 = true := by decide +kernel
omit S T in
theorem mark_shun (hc : t.1.val = 0) (hw : wp t = 8) (h8 : ln t < 8) : W.Shuns t [(3268, 3274)] ∧ W.Shuns t [(5788, 5800)] := by
  obtain ⟨a1, a2, -, a3, a4, -⟩ := back_who
  constructor <;> intro x hx <;> rw [List.mem_singleton.1 hx]
  · exact shun_br a1 a2 (fun i h1 h2 h3 => adder hc hw h8 h1 h2 (.inl h3)) (by decide)
  · exact shun_br a3 a4 (fun i h1 h2 h3 => adder hc hw h8 h1 h2 (.inr h3)) (by decide)
omit T in
/-- **A kernel that has stopped owes every rank**: its first block is past 3273; -/
theorem owes_all (s : Fin 8) : ∃ a, W.X.ranks.owes k.j W.me s a := by
  obtain ⟨u, u1, u2, u3⟩ := W.thread 0 8 s.val (by decide) (by decide) (by omega)
  obtain ⟨m1, m2, m3, -⟩ := mark_tabs
  obtain ⟨i, g1, g2, g3⟩ := doer (K := 3278) (p := 3273) S (by rw [u2]; exact mask8 _ (rk_lt u)) (mark_shun u1 u2 (by omega)).1 shuns_nil m2 m1 tog1.2.2.1 (by decide) m3 fun {v i} hv hs => by
    rcases stand_ahead a2758 (mask_ep W (show 8 ≤ wp v by rw [← hv.2, u2])) shuns_nil hs (fun hr h => no_fore S (List.mem_append_left [319, 440, 491, 512, 588, 623, 981, 2721, 2743] h) hr) with h | ⟨h, -⟩
    · exact h
    · exact absurd (hs.resolve_right fun h1 => by rw [h1.2.2] at h; cases h) (no_first S (.inr h))
  obtain ⟨-, -, -, _, hr⟩ := at3273 g1 (g2.mono (Nat.le_succ i)) g3
  obtain ⟨a, ha⟩ := there1 g1 g2 hr
  obtain ⟨h8, h9⟩ := owes_at ha g3
  exact ⟨a, by convert h9 using 2; exact u3.symm⟩
/-- **and it has told every rank that its products are there**: the first block is past 5799. -/
theorem done_all (d : Fin 8) : ∃ a, W.X.ranks.done k.j W.me d a := by
  obtain ⟨u, u1, u2, u3⟩ := W.thread 0 8 d.val (by decide) (by decide) (by omega)
  obtain ⟨-, -, -, m1, m2, m3⟩ := mark_tabs
  obtain ⟨i, g1, g2, g3⟩ := doer (K := 5787) (p := 5799) S (by rw [u2]; exact mask8 _ (rk_lt u)) (mark_shun u1 u2 (by omega)).2 shuns_nil m2 m1 (togQ.1 5787 (by simp)).1 (by decide) m3 fun {v i} hv hs => by
    rcases stand_ahead a5419 (mask_ep W (show 8 ≤ wp v by rw [← hv.2, u2])) shuns_nil hs (fun hr h => no_late S T h hr) with h | ⟨h, -⟩
    · exact h
    · exact absurd (hs.resolve_right fun h1 => by rw [h1.2.2] at h; cases h) (no_5419 S T h)
  obtain ⟨-, -, -, _, hr⟩ := at5799 g1 (g2.mono (Nat.le_succ i)) g3
  obtain ⟨a, ha⟩ := there1 g1 g2 hr
  obtain ⟨h8, h9⟩ := done_at ha g3
  exact ⟨a, by convert h9 using 2; exact u3.symm⟩
end World
end Lachesis.MegaMoeEightGpus
