import Kernels.MegaMoeEightGpus.OthersK
import Kernels.MegaMoeEightGpus.OthersS
import Kernels.MegaMoeEightGpus.OthersZ
import Kernels.MegaMoeEightGpus.Farewell5

/-! # Nobody halts at the farewell, if nobody halts at a task -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u v : Thread k} {i j K n : Nat} {a : Access Loc Empty .thread}

theorem togQ : (∀ p ∈ [784, 1286, 2392, 3247, 5771, 5774, 5777, 5787, 5803, 6485], together p = true ∧ (line p).2.mask.isSome) ∧ together 782 = true ∧ 782 ∉ standLs := by decide +kernel

namespace World
/-- What the last writes of a word of numbers hold, if one write is the last of all its bytes. -/
theorem holding_num (S : W.Stopped) {fp : List Loc} {v : Val} (h1 : W.X.Holding fp v) (h8 : ∀ l ∈ fp, (W.H.space l).bits = 8) (h0 : fp ≠ []) {w0 : W.E} {n : Nat} (hf : W.H.fp w0 = fp) (hv : W.H.wv w0 = .num n) (hn : n < 256 ^ fp.length)
    (hl : ∀ w l, l ∈ fp → W.LastW w l → w = w0) : v = .num n := by
  have last : ∀ l ∈ fp, W.LastW w0 l := fun l hm => by
    obtain ⟨w, hw⟩ := S.last_ l
    rw [← hl w l hm hw]; exact hw
  obtain ⟨l0, hl0⟩ := List.exists_mem_of_ne_nil _ h0
  have hsum : ∀ fp : List Loc, (∀ l ∈ fp, (W.H.space l).bits = 8) → (fp.map fun l => (W.H.space l).bits).sum = 8 * fp.length := fun fp => by
    induction fp with
    | nil => intro _; rfl
    | cons x xs ih => intro hx; rw [List.map_cons, List.sum_cons, hx x (List.mem_cons_self ..), ih fun l hl => hx l (List.mem_cons_of_mem _ hl), List.length_cons]; ring
  rcases h1 with ⟨ho, w, l, ⟨h3, h4⟩, rfl⟩ | ⟨⟨n', rfl, h3⟩, h4⟩
  · rw [show W.X.H.wv w = W.H.wv w0 by rw [hl w l h3 h4], hv] at ho; cases ho
  · rw [show (fp.map fun l => (W.X.H.space l).bits).sum = _ from hsum fp h8, pow_mul] at h3
    have key : ∀ i < fp.length, n' / 256 ^ i % 256 = n / 256 ^ i % 256 := fun i hi => by
      have hm : fp[i]? = some fp[i] := List.getElem?_eq_getElem hi
      have h9 : (W.X.H.space fp[i]).bits = 8 := h8 _ (List.getElem_mem hi)
      have := (h4 w0 fp[i] ⟨List.getElem_mem hi, last _ (List.getElem_mem hi)⟩).2 i i _ hm (by rw [show W.X.H.fp w0 = fp from hf]; exact hm) (by rw [show W.X.H.wv w0 = _ from hv, h9]; rfl)
      rw [h9] at this
      have := Option.some.inj this
      rwa [bits8, bits8] at this
    exact congrArg Val.num (le_antisymm (byte_le h3 fun i hi => .inr (key i hi)) (byte_le hn fun i hi => .inr (key i hi).symm))

/-- **The last write of a private byte of the rank's is the kernel's own**, if the kernel has written there and a thread of it halts: no later launch of the rank has begun. -/
theorem last_mine (U : W.X.Each Uses) (h : W.Rests t i) {o : Nat} (ho : ¬MegaMoeEightGpus.Shared o) {w a : W.E} (hw : W.LastW w (buf k o)) (ha : W.Mine a) (wa : W.H.Writes a) (la : W.H.In a (buf k o)) : W.Mine w := by
  by_contra hm
  rcases Run.mine_only U W.set.gpu ho w hw.1 hw.2.1 with hi | ⟨n, hn⟩
  · exact not_init_last hw wa la (Run.Of.not_init (mine_iff.1 ha)) hi
  rcases Nat.lt_trichotomy n k.j with hlt | rfl | hlt
  · rcases other_write U ho hw.1 hw.2.1 hm with h1 | h1
    · exact hw.2.2 a wa la (h1 a ha wa la)
    · have oa : W.X.Of (kernel k.j k.r) a := W.set.number ▸ mine_iff.1 ha
      obtain ⟨κ', hκ'⟩ := oa.fin
      have mw := (Run.mine_iff (h := W.X.ksetup hκ' W.set.gpu)).2 (hκ' ▸ oa)
      exact hw.2.2 a wa la (co_of (Run.cause hn oa (Run.earlier W.set.gpu hlt) (no_start la) ((U κ' _ ⟨a, mw⟩).plain mw (.inr wa) la).1 wa.proxy_ne) hw.1 wa hw.2.1 la fun e => hm (e ▸ ha))
  · exact hm (mine_iff.2 (W.set.number ▸ hn))
  · obtain ⟨_, _, h, -⟩ := h
    obtain ⟨e, m, q, he⟩ := Run.ended (t := k.th t) hn (by
      show Earlier k.κ.val _
      rw [W.set.number]; exact Run.earlier W.set.gpu hlt)
    exact h.no_exit he

open Classical in
/-- **Nobody halts at the poll of a meeting of all blocks**, if each block has added to its word. -/
theorem no_meeting {o p : Nat} (hg : (o, p) ∈ gates) (S : W.Stuck) (H : ∀ c < 148, ∃ a ∈ W.adds o, (W.H.ctaOf a).2 = c) (hpc : W.pc t i = p + 1) : ¬W.Rests t i := by
  intro hrest
  obtain ⟨j, a, h, hat⟩ := id hrest
  obtain ⟨c, u0, u1, hrec, -, hc⟩ := gate_poll hg h.lt h.past hpc
  obtain ⟨-, v, hv, hne⟩ := h.poll ((List.getElem?_eq_getElem h.lt).trans (congrArg some hrec))
  have U := S.uses
  have B := S.begins
  -- the last write of each byte is an atom's, and that is behind all others
  have lasts : ∀ {w b}, b < 4 → W.LastW w (buf k (o + b)) → w ∈ W.adds o ∧ ∀ x ∈ W.adds o, x ≠ w → W.H.co x w := fun {w b} hb hw => by
    obtain ⟨a0, ha0, -⟩ := H 0 (by decide)
    obtain ⟨m0, -, w0, -, l0⟩ := inA hg ha0
    have hm := last_mine U hrest (gate_private hg hb) hw m0 w0 (l0 b hb)
    refine ⟨(gate_adds hg).2 (gate_writer hg hm hw.1 hb hw.2.1), fun x hx hne => ?_⟩
    obtain ⟨-, -, w1, -, l1⟩ := inA hg hx
    exact (W.ha.wf.co_total x w w1 hw.1 ⟨_, l1 b hb, hw.2.1⟩ hne).resolve_right (hw.2.2 x w1 (l1 b hb))
  obtain ⟨w, hw⟩ := S.last_ (buf k (o + 0))
  obtain ⟨hwA, hwt⟩ := lasts (by decide) hw
  have hinj : ∀ a ∈ W.adds o, ∀ b ∈ W.adds o, (W.H.ctaOf a).2 = (W.H.ctaOf b).2 → a = b := fun a ha b hb => adds_one hg ha hb
  have hins : insert w ((W.adds o).filter (W.H.co · w)) = W.adds o := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_filter]
    refine ⟨fun h => h.elim (fun h => h ▸ hwA) (·.1), fun hx => ?_⟩
    by_cases hne : x = w
    · exact .inl hne
    · exact .inr ⟨hx, hwt x hx hne⟩
  have hwv := (gate_holds U hg B hwA).2
  rw [hins] at hwv
  have hsum : ∑ e ∈ W.adds o, inc (W.H.ctaOf e).2 = 2 ^ 31 := by
    have hall : ∑ c ∈ Finset.range 148, inc c = 2 ^ 31 := by decide +kernel
    have himg : (W.adds o).image (fun e => (W.H.ctaOf e).2) = Finset.range 148 := by
      ext c
      simp only [Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨x, h1, h2⟩ => h2 ▸ adds_cta hg h1, fun hc => H c hc⟩
    rw [← hall, ← himg, Finset.sum_image fun a ha b hb => hinj a ha b hb]
  rw [hsum, turned_all] at hwv
  have same : ∀ {w' b}, b < 4 → W.LastW w' (buf k (o + b)) → w' = w := fun {w' b} hb hw2 => by
    obtain ⟨h1, h2⟩ := lasts hb hw2
    by_contra hne
    exact W.ha.co_cycle (h2 w hwA (Ne.symm hne)) (hwt w' h1 hne)
  -- so the word holds the next call's bit, and the thread's own atom has found this call's
  have hvn : v = .num (bit C (k.j + 1)) := by
    have hf : (Lachesis.MegaMoeEightGpus.bytesOf k k.r o 4).map k.byte = wordAt k.r o 4 := byte_words (W := W) W.set.gpu
    rw [hf] at hv
    refine holding_num S.toStopped hv Run.space_word (word_ne (by decide)) (w0 := w) (inA hg hwA).2.2.2.1 hwv (by rw [word_length]; unfold bit; omega) fun w' l hl hw2 => ?_
    obtain ⟨b, hb, rfl⟩ := mem_word.1 hl
    exact same hb hw2
  subst hvn
  refine hne ?_
  obtain ⟨i0, b, v', -, -, -, hb⟩ := gate_found U hg B h.lt h.past hpc
  rw [hc, decide_eq_true (by rw [hb]; unfold bit; omega)]

variable (S : W.Stuck)
include S

/-- The waits before a warp's last pull is over. -/
theorem no_early (hpc : W.pc t i ∈ [119, 146, 278, 319, 440, 491, 512, 530, 588, 623, 658, 753]) : ¬W.Rests t i := by
  by_cases h1 : W.pc t i = 530
  · exact no_first S (.inl h1)
  by_cases h2 : W.pc t i = 658
  · exact no_658 S h2
  by_cases h3 : W.pc t i = 753
  · exact no_pull S h3
  · exact no_fore S (by simp only [List.mem_cons] at hpc ⊢; tauto)

theorem come_577 (hw : wp t < 4) : W.Comes t 784 0 :=
  all_come S.toStopped (P := fun t => wp t < 4) (fun h h' => h.2 ▸ h') (togQ.1 784 (by simp)).1 (togQ.1 784 (by simp)).2 (fun {t i} hw hs => stand_ahead a577 (mask_low hw) shuns_nil hs fun hr h => no_early S (by simpa using h) hr) (by decide) t hw

variable (T : ∀ {t : Thread k} {i : Nat}, W.pc t i ∈ taskLs → ¬W.Rests t i)
include T

theorem not_task (h : W.pc t i ∈ 119 :: 146 :: 278 :: 2721 :: 2743 :: 3278 :: taskLs) : ¬W.Rests t i := by
  by_cases h1 : W.pc t i ∈ taskLs
  · exact T h1
  by_cases h2 : W.pc t i = 3278
  · exact no_first S (.inr h2)
  · exact no_fore S (by simp only [List.mem_cons] at h ⊢; tauto)

theorem come_5399 (hw : wp t = 8) : W.Comes t 5771 0 :=
  all_come S.toStopped (P := fun t => wp t = 8) (fun h h' => h.2 ▸ h') (togQ.1 5771 (by simp)).1 (togQ.1 5771 (by simp)).2 (fun {t i} hw hs => stand_ahead a5399 (by rw [hw]; exact (by decide : ∀ r < 2, (196608 : Nat).testBit (2 * 8 + r) = true) _ (rk_lt t)) (shun5396 hw) hs fun hr h => not_task S T (by simp only [List.mem_cons] at h ⊢; tauto) hr) (by decide) t hw
theorem free_ends (hpc : W.pc t i = 5771) : ¬W.Rests t i := no_5399 S.toStopped (fun _ h => come_5399 S T h) hpc
theorem come_5403 (hw : 8 ≤ wp t) : W.Comes t 5774 0 :=
  all_come S.toStopped (P := fun t => 8 ≤ wp t) (fun h h' => h.2 ▸ h') (togQ.1 5774 (by simp)).1 (togQ.1 5774 (by simp)).2 (fun {t i} hw hs => stand_ahead a5403 (mask_ep W hw) shuns_nil hs fun hr h => by
    by_cases h1 : W.pc t i = 5771
    · exact free_ends S T h1 hr
    · exact not_task S T (by simp only [List.mem_cons] at h ⊢; tauto) hr) (by decide) t hw

/-- The line at which a warp comes to barrier 9, and how it is there for the first time. -/
theorem come_nine (hw : 4 ≤ wp t) : ∃ i < (W.runs t).length, W.Past t i ∧ W.pc t i ∈ barLs 9 ∧ cntL (barLs 9) (W.st t) i = 0 ∧ (W.Done t i ∨ W.Rests t i) := by
  have r2 := rk_lt t
  have w16 := W.wp_lt t
  have go : ∀ {p m : Nat} {l l' : List (Nat × Nat × Int)} {L : List Nat} (w : Nat), w < 8 → wp t = w → p ∈ [784, 1286, 2392, 3247, 5771, 5774, 5777, 5787, 5803, 6485] → p ∈ barLs 9 → p ≠ 6486 → (∀ r < 2, m.testBit (2 * w + r) = true) → (tabX m [] l [(p, 1)] && aheadOk m l p L) = true → (∀ q ∈ L, q ∈ 119 :: 146 :: 278 :: 2721 :: 2743 :: 3278 :: taskLs) → tabX m [] l' (bw 9) = true → tab l' p = some ((0 : Nat) : Int) →
      ∃ i < (W.runs t).length, W.Past t i ∧ W.pc t i ∈ barLs 9 ∧ cntL (barLs 9) (W.st t) i = 0 ∧ (W.Done t i ∨ W.Rests t i) := fun {p m l l' L} w _ hw hp hb hne hm ok hL hn h0 => by
    obtain ⟨i, h1, h2, h3, -, h5⟩ := all_come S.toStopped (P := fun t => wp t = w) (K := p) (n := 0) (fun h h' => h.2 ▸ h') (togQ.1 p hp).1 (togQ.1 p hp).2 (fun {t i} hw hs => stand_ahead ok (by rw [hw]; exact hm _ (rk_lt t)) shuns_nil hs fun hr h => not_task S T (hL _ h) hr) hne t hw
    exact ⟨i, h1, h2, by rw [h3]; exact hb, lapX hn (by decide) (by rw [hw]; exact hm _ (rk_lt t)) shuns_nil h1 h2 (by rw [h3]; exact h0) (by rw [h3]; exact (by decide : ∀ p ∈ [784, 1286, 2392, 3247, 5771, 5774, 5777, 5787, 5803, 6485], p < 6503) p hp), h5⟩
  obtain ⟨b4, b5, b6, b7⟩ := a4567
  obtain ⟨c4, c5, c6, c7, c8⟩ := nines
  rcases (by omega : wp t = 4 ∨ wp t = 5 ∨ wp t = 6 ∨ wp t = 7 ∨ 8 ≤ wp t) with h | h | h | h | h
  · exact go 4 (by decide) h (p := 1286) (by simp) (by decide) (by decide) (by decide) b4 (by decide) c4 (by decide)
  · exact go 5 (by decide) h (p := 6485) (by simp) (by decide) (by decide) (by decide) b5 (by decide) c5 (by decide)
  · exact go 6 (by decide) h (p := 2392) (by simp) (by decide) (by decide) (by decide) b6 (by decide) c6 (by decide)
  · exact go 7 (by decide) h (p := 3247) (by simp) (by decide) (by decide) (by decide) b7 (by decide) c7 (by decide)
  · obtain ⟨i, h1, h2, h3, -, h5⟩ := come_5403 S T h
    exact ⟨i, h1, h2, by rw [h3]; decide, lapX c8 (by decide) (mask_ep W h) shuns_nil h1 h2 (by rw [h3]; decide), h5⟩
/-- **Nobody halts at barrier 9.** -/
theorem no_nine (hpc : W.pc t i ∈ barLs 9) : ¬W.Rests t i := fun h => by
  have hs : W.Stands t i := .inl h
  have hw : wp t ∈ barW (9 : Fin 16) := bar_warp (b := 9) hs ((by decide : ∀ p ∈ barLs 9, ∀ w < 16, barOf p w = 9) _ hpc) ((by decide +kernel : ∀ p ∈ barLs 9, barI (line p).2 = true) _ hpc)
  have w4 : ∀ {u : Thread k}, wp u ∈ barW (9 : Fin 16) → 4 ≤ wp u := fun {u} h => by
    have h : wp u ∈ [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
  refine no_bar S.toStopped (b := 9) (m := 0) (fun u hu hw => ?_) h hpc hw ?_
  · obtain ⟨i, h1, h2, h3, h4, h5⟩ := come_nine S T (w4 hw); exact ⟨i, h1, h2, h3, h4, h5⟩
  · obtain ⟨c4, c5, c6, c7, c8⟩ := nines
    have hr := role hs.lt hs.past (stand_lt hs)
    have key := (by decide +kernel : ∀ p ∈ barLs 9, ∀ j < 32, (roleAt p).testBit j = true → ((768 : Nat).testBit j = true ∧ p = 1286) ∨ ((3072 : Nat).testBit j = true ∧ p = 6485) ∨ ((12288 : Nat).testBit j = true ∧ p = 2392) ∨ ((49152 : Nat).testBit j = true ∧ p = 3247) ∨ ((4294901760 : Nat).testBit j = true ∧ p = 5774)) _ hpc _ (by have := W.wp_lt t; have := rk_lt t; omega) hr
    rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact lapX c4 (by decide) h1 shuns_nil hs.lt hs.past (by rw [h2]; decide)
    · exact lapX c5 (by decide) h1 shuns_nil hs.lt hs.past (by rw [h2]; decide)
    · exact lapX c6 (by decide) h1 shuns_nil hs.lt hs.past (by rw [h2]; decide)
    · exact lapX c7 (by decide) h1 shuns_nil hs.lt hs.past (by rw [h2]; decide)
    · exact lapX c8 (by decide) h1 shuns_nil hs.lt hs.past (by rw [h2]; decide)
end World
end Lachesis.MegaMoeEightGpus
