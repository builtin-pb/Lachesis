import Kernels.MegaMoeEightGpus.RowS
import Kernels.MegaMoeEightGpus.BetweenCalls

/-! # What a thread reads as a count or as a row word, before anything is known of the order

A count's low half is at most 12,543 (`World.count_half`): its bytes are those of counts at most 12,288, though maybe of two of them. A row word that is not 0 is one that was stored, and so at most 12,288 (`World.row_low`): its stores and the reads of it are atomic with one another across the ranks. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem part_num (v i : Nat) : (Val.num v).part 8 i = some (v / 256 ^ i % 256) := by simp [Val.part, bits, pow_mul]

namespace World
/-- Each byte of a word read is what the write there leaves. -/
theorem read_byte {r : W.E} {q o w n i : Nat} (hr : W.H.Reads r) (hf : W.H.fp r = wordAt q o w) (hn : W.H.rv r = .num n) (hi : i < w) :
    ∃ x, W.H.rf x (bufOf q (o + i)) r ∧ W.H.Writes x ∧ W.H.In x (bufOf q (o + i)) ∧ ∀ v, LeavesAt W.X x (bufOf q (o + i)) v → n / 256 ^ i % 256 = v := by
  have hin : W.H.In r (bufOf q (o + i)) := by unfold Exec.In; rw [hf]; exact mem_word.2 ⟨i, hi, rfl⟩
  obtain ⟨x, hx⟩ := W.ha.wf.rf_total r _ hr hin
  obtain ⟨h1, -, h2, -⟩ := W.ha.wf.rf_wf _ _ _ hx
  exact ⟨x, hx, h1, h2, fun v hv => hv.read (Run.space_word (X := W.X) (m := q) (off := o + i) (n := 1) _ (mem_word.2 ⟨0, by decide, rfl⟩)) hx hn (by rw [hf]; simp [wordAt, hi, bufOf])⟩

/-- A byte of the words between the counts and the lists, if nobody has stored there, is 0. -/
theorem start_zero {x : W.E} {q o : Nat} (hq : q < 8) (ho : 28 ≤ o ∧ o < At.words) (hx : W.H.IsInit x) (hw : W.H.Writes x) (hl : W.H.In x (bufOf q o)) : LeavesAt W.X x (bufOf q o) 0 := by
  have h1 := Run.starts_byte W.X (Run.zeros W.X (off := o) (n := 1) hq ho.1 ho.2) (i := 0) (by decide) hx hl
  refine ⟨hw, hl, fun i hi => ?_⟩
  rw [show W.X.H.wv x = _ from h1, part_num]; simp [bits]

/-- Whoever stores in a rank's buffer outside the writers' lists is a kernel. -/
theorem by_kernel {x : W.E} {q o : Nat} (hq : q < 8) (ho : o < At.token) (hw : W.H.Writes x) (hl : W.H.In x (bufOf q o)) : W.H.IsInit x ∨ ∃ (κ : Fin k.S.launches.length) (h : Setup ⟨k.S, κ⟩ C), (W.to κ h).Mine x := by
  by_cases hi : W.H.IsInit x
  · exact .inl hi
  obtain ⟨n, hn⟩ := Run.of_some hi
  obtain ⟨κ, hκ, i, p, rfl | rfl⟩ := Run.of_cases hn
  · have := (Run.writer_region p.isLt hn hw hl).2.1
    omega
  · exact .inr ⟨κ, W.X.ksetup hκ p.isLt, Run.mine_iff.2 (hκ ▸ hn)⟩

/-- A row word's store that is not of 0 is of the whole word, at most 12,288, and atomic with every poll of the word. -/
theorem row_loud {x : W.E} {q o i : Nat} (hq : q < 8) (hi : i < 4) (h0 : o % 4 = 0) (ho : 21140224 ≤ o ∧ o + 4 ≤ 47682304) (hx : ¬W.H.IsInit x) (hw : W.H.Writes x) (hl : W.H.In x (bufOf q (o + i))) :
    W.H.wv x = .num 0 ∨ W.H.fp x = wordAt q o 4 ∧ (∃ v ≤ 12288, W.H.wv x = .num v) ∧
      ∀ {r : W.E} {t : Thread k} {n j : Nat} {u : Use .thread} {v : Val}, W.H.ev r = .own t (t, n) j (.acc ⟨bytesOf k q o 4, .read (.strong .relaxed .sys) u v⟩) → W.H.AtomicWith r x := by
  -- of a kernel `k'` of the program
  have gen : ∀ {k' : Job} (W' : World k' C) {y : W'.E}, W'.Mine y → W'.H.Writes y → W'.H.In y (bufOf q (o + i)) → W'.H.wv y = .num 0 ∨
      ∃ (t : Thread k') (n j v : Nat), W'.H.ev y = .own t (t, n) j (.acc ⟨bytesOf k' q o 4, .write (.strong .relaxed .sys) v⟩) ∧ W'.H.fp y = wordAt q o 4 ∧ v ≤ 12288 ∧ W'.H.wv y = .num v := fun {k'} W' {y} h1 h2 h3 => by
    rcases row_store h1 h2 hq (by omega) h3 with h | ⟨t, n, j, o', v, h4, h5, h6⟩
    · exact .inl h
    right
    have h7 : W'.H.fp y = wordAt q o' 4 := fp_word hq h4
    have h8 := h3
    unfold Exec.In at h8
    rw [h7] at h8
    obtain ⟨b, hb, h8⟩ := mem_word.1 h8
    have h9 : o + i = o' + b := (Loc.heap.inj (Prod.mk.inj h8).2).2
    obtain rfl : o' = o := by omega
    exact ⟨t, n, j, v, h4, h7, h6, by simp [Exec.wv, h4, Exec.acc?, Op.mapR]⟩
  by_cases hm : W.Mine x
  · refine (gen W hm hw hl).imp_right fun ⟨t, n, j, v, h1, h2, h3, h4⟩ => ⟨h2, ⟨v, h3, h4⟩, fun hr => ?_⟩
    exact .inl (.of_acc hr h1 (.inr ⟨by simp [Exec.ScopeIncludes, Exec.scope?, Exec.acc?, hr, Op.scope?, Op.mapR], by simp [Exec.ScopeIncludes, Exec.scope?, Exec.acc?, h1, Op.scope?, Op.mapR]⟩))
  · obtain ⟨κ, h, hκ⟩ := (by_kernel hq (by unfold At.token; omega) hw hl).resolve_left hx
    refine (gen (W.to κ h) hκ hw hl).imp_right fun ⟨t, n, j, v, h1, h2, h3, h4⟩ => ⟨h2, ⟨v, h3, h4⟩, fun {r t' n' j' u v'} hr => ?_⟩
    have h1 : W.H.ev x = _ := h1
    have s1 : W.H.scope? r = some .sys := by simp [Exec.scope?, Exec.acc?, hr, Op.scope?, Op.mapR]
    have s2 : W.H.scope? x = some .sys := by simp only [Exec.scope?, Exec.acc?, h1]; rfl
    refine .inl ⟨.inr ⟨by simp [Exec.ScopeIncludes, s1], by simp [Exec.ScopeIncludes, s2]⟩, ?_, fun _ _ => ⟨fun l => ?_, .inr ⟨?_, s1, s2⟩⟩⟩
    · rw [proxy_own hr (by simp), proxy_own h1 (by simp)]
    · unfold Exec.In; rw [fp_word hq hr, show W.H.fp x = _ from h2]
    · exact fun g => hm ⟨t', by rw [← g]; simp [Exec.thOf, hr]⟩

/-- **A row word that a lane has poll_over is a row's**, or 0: at most 12,288. -/
theorem row_low {r : W.E} {t : Thread k} {q o j m n : Nat} {u : Use .thread} (hq : q < 8) (h0 : o % 4 = 0) (ho : 21140224 ≤ o ∧ o + 4 ≤ 47682304) (hr : W.H.ev r = .own t (t, m) j (.acc ⟨bytesOf k q o 4, .read (.strong .relaxed .sys) u (.num n)⟩)) : n % 2 ^ 32 ≤ 12288 := by
  have hf : W.H.fp r = wordAt q o 4 := fp_word hq hr
  have hrd : W.H.Reads r := by simp [Exec.Reads, Exec.acc?, hr, Op.reads, Op.mapR]
  have hn : W.H.rv r = .num n := by simp [Exec.rv, Exec.acc?, hr, Op.rv?, Op.mapR]
  have byte : ∀ i < 4, n / 256 ^ i % 256 = 0 ∨ ∃ x, W.H.rf x (bufOf q (o + i)) r ∧ W.H.Writes x ∧ W.H.fp x = wordAt q o 4 ∧ W.H.AtomicWith r x ∧ ∃ v ≤ 12288, W.H.wv x = .num v ∧ n / 256 ^ i % 256 = v / 256 ^ i % 256 := fun i hi => by
    obtain ⟨x, h1, h2, h3, h4⟩ := read_byte hrd hf hn hi
    by_cases hx : W.H.IsInit x
    · exact .inl (h4 0 (start_zero hq (by unfold At.words; omega) hx h2 h3))
    rcases row_loud hq hi h0 ho hx h2 h3 with h5 | ⟨h5, ⟨v, h6, h7⟩, h8⟩
    · exact .inl (h4 0 ⟨h2, h3, fun i' _ => by rw [show W.X.H.wv x = _ from h5, part_num]; simp⟩)
    · refine .inr ⟨x, h1, h2, h5, h8 hr, v, h6, h7, h4 _ ⟨h2, h3, fun i' h9 => ?_⟩⟩
      rw [show W.X.H.fp x = _ from h5] at h9
      have h10 : i' < 4 := by simpa [word_length] using (List.getElem?_eq_some_iff.1 h9).1
      obtain rfl : i' = i := by
        rw [wordAt, List.getElem?_map, List.getElem?_range h10] at h9
        have := (Loc.heap.inj (Prod.mk.inj (Option.some.inj h9)).2).2; omega
      rw [show W.X.H.wv x = _ from h7, part_num]
  obtain ⟨v, hv, hb⟩ : ∃ v ≤ 12288, ∀ i < 4, n / 256 ^ i % 256 = 0 ∨ n / 256 ^ i % 256 = v / 256 ^ i % 256 := by
    by_cases hz : ∀ i < 4, n / 256 ^ i % 256 = 0
    · exact ⟨0, by decide, fun i h => .inl (hz i h)⟩
    simp only [not_forall] at hz
    obtain ⟨i, h1, h2⟩ := hz
    obtain ⟨x, a1, a2, a3, a4, v, a5, a6, a7⟩ := (byte i h1).resolve_left h2
    refine ⟨v, a5, fun i' h3 => (byte i' h3).imp_right fun ⟨y, b1, b2, b3, b4, v', b5, b6, b7⟩ => ?_⟩
    obtain rfl : x = y := by
      by_contra hne
      have hin : W.H.In y (bufOf q (o + i)) := by unfold Exec.In; rw [b3]; exact mem_word.2 ⟨i, h1, rfl⟩
      rcases W.ha.wf.co_total x y a2 b2 ⟨_, (W.ha.wf.rf_wf _ _ _ a1).2.2.1, hin⟩ hne with hc | hc
      · exact W.ha.atomic a1 b4 (.inr ⟨_, b1⟩) hc
      · exact W.ha.atomic b1 a4 (.inr ⟨_, a1⟩) hc
    rw [a6] at b6; cases b6; exact b7
  have b0 := hb 0 (by decide); have b1 := hb 1 (by decide); have b2 := hb 2 (by decide); have b3 := hb 3 (by decide)
  norm_num at b0 b1 b2 b3
  clear hb byte hn hr
  omega

/-- **What a lane reads as a count has a low half of at most 12,543.** -/
theorem count_half (N : Counted W.X) {r : W.E} {d e q n : Nat} (hd : d < 8) (he : e < 48) (hq : q < 8) (hrd : W.H.Reads r) (hf : W.H.fp r = wordAt d (At.count e q) 8) (hn : W.H.rv r = .num n) : n % 2 ^ 32 ≤ 12543 := by
  have byte : ∀ i < 4, ∃ v, v % 2 ^ 32 ≤ 12288 ∧ n / 256 ^ i % 256 = v / 256 ^ i % 256 := fun i hi => by
    obtain ⟨x, h1, h2, h3, h4⟩ := read_byte hrd hf hn (show i < 8 by omega)
    by_cases hx : W.H.IsInit x
    · exact ⟨0, by decide, by rw [h4 0 (start_zero hd (by unfold At.count At.words; omega) hx h2 h3)]; simp⟩
    obtain ⟨h5, v, h6, h7⟩ := N hd he hq (show i < 8 by omega) h2 hx h3
    refine ⟨v, h7, h4 _ ⟨h2, h3, fun i' h9 => ?_⟩⟩
    rw [h5] at h9
    have h10 : i' < 8 := by simpa using (List.getElem?_eq_some_iff.1 h9).1
    obtain rfl : i' = i := by
      rw [List.getElem?_map, List.getElem?_range h10] at h9
      have := (Loc.heap.inj (Prod.mk.inj (Option.some.inj h9)).2).2; omega
    rw [h6, part_num]
  obtain ⟨v1, a1, b1⟩ := byte 1 (by decide)
  obtain ⟨v2, a2, b2⟩ := byte 2 (by decide)
  obtain ⟨v3, a3, b3⟩ := byte 3 (by decide)
  norm_num at b1 b2 b3
  clear byte hn
  omega
end World
end Lachesis.MegaMoeEightGpus
