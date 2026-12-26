import Kernels.MegaMoe.Places
import Kernels.MegaMoe.PlacesR

/-! # What the lines that clear, and the last polls, touch among the blocks' words -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- No byte of line `p` lies from `lo` to `hi`. -/
def besides (p lo hi : Nat) : Bool := inTab p 0 lo || inTab p hi 371311872
/-- The words of 4 bytes, and those of 8, that some line clears. -/
def words4 : List (Nat × Nat) := [(37632, 37984), (4231936, 4232288), (16814848, 16815200), (21009152, 21013472), (21140224, 22246144)]
def words8 : List (Nat × Nat) := [(17152, 17280), (8426240, 8426944)]
/-- The lines that clear, by the size of their word: none reaches words of the other size, nor byte 128 to 136; for some the address is found by hand. -/
def sizeOk (p : Nat) : Bool := match line p with
  | (none, .st .weak (.sp .global) 8 _ [_]) => (words4.all fun r => besides p r.1 r.2) && besides p 17152 17280 && besides p 128 136 || [936, 946, 956, 1124].any (Nat.beq p)
  | (none, .st .weak (.sp .global) 4 _ [_]) => (words8.all fun r => besides p r.1 r.2) && besides p 128 136 || Nat.beq p 608 || (clears.any fun x => Nat.beq x.1 p && !x.2.2.2.2) || (rowLs.any (Nat.beq p) && !Nat.beq p 1124)
  | _ => false
theorem sizes_ok : ((List.range len).all fun p => !zeroSt p || sizeOk p) = true := by decide +kernel
theorem clears8 : ∀ p ∈ [936, 946, 956], ∃ v c, (p, v, c, 8426240, true) ∈ clears := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨114338, 128, by decide⟩
  · exact ⟨114339, 256, by decide⟩
  · exact ⟨114340, 384, by decide⟩
theorem line1124 : gtaps (line 1124).2 = [(.disp 834 64 17152, 8)] ∧ ((rd (bankAt 1124) (.disp 834 64 17152)).any fun t => sameT (strip t) cntA) = true ∧ headOf 1124 = 1121 := by decide +kernel
/-- The expert that a warp clears the words of. -/
def expM : Term := .binary (.add 32) (.binary (.add 32) (.binary (.shl 32) (.unary .mov (.var 3)) (.lit 2)) (.var 284)) (.lit 4294967292)
theorem adr1020 : line 1020 = (none, .spin (.strong .relaxed .sys) (.sp .global) 8 760 (.disp 759 64 0) [(.setp .lt 64 false, 761, [.reg 760, .imm 4294967296])] 761 true) ∧
    rd (bankAt 1020) (.disp 759 64 0) = some (.disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) expM (.lit 8))) (.lit 17152)) 64 0) := by decide +kernel
theorem expM_eval (ρ : Valuation) : expM.eval ρ = expT.eval ρ := rfl
/-- The barrier between the last poll for a total and the clearing. -/
theorem lastT_ok : ∀ q < len, potOk (tab [(0, 1122, 0), (1122, 1125, 1), (5924, 5929, 0)]) [(1121, 1)] q = true := tab_ok (by decide +kernel)
theorem line1121 : line 1121 = (none, .barWarp (.imm 4294967295)) ∧ together 1121 = true := by decide +kernel
theorem rowA_low {ρ : Valuation} {t : Term} {b : Nat} (hb : ρ 1036 = b) (hr : b + 371311872 ≤ 2 ^ 64) (h : b ≤ (rowA t).eval ρ) : b + 21140224 ≤ (rowA t).eval ρ := by
  revert h
  rw [rowA, show (21140224 : Int) = ((21140224 : Nat) : Int) from rfl, disp_eval]
  simp only [Term.eval, op_add, op_wide32, hb]
  have := Nat.mod_lt (t.eval ρ) (show 0 < 2 ^ 32 by decide)
  generalize t.eval ρ % 2 ^ 32 = x at *
  omega

namespace World
/-- A thread's block and warp, in its numbers. -/
theorem who_num {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 24 ≤ W.pc t i) : W.ρ t i 3 = t.1.val ∧ W.ρ t i 284 = wp t := by
  refine ⟨?_, (fit hi hp h).1.base 284 rfl⟩
  rw [((W.way t).inv hi).2.2 3 (by decide)]
  change ((env k d t).start.regs _).getD 0 = _
  rw [W.set.initial t]; rfl

/-- Line 1124 clears the total of the expert that its warp has in charge. -/
theorem at1124 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 1124) : 4 ≤ 4 * t.1.val + wp t ∧ 4 * t.1.val + wp t ≤ 19 ∧ (W.st t i).val (env k d t) (.disp 834 64 17152) = some (bufA k + 17152 + 8 * (4 * t.1.val + wp t - 4)) := by
  obtain ⟨h3, h4⟩ := who_num hi.le hp (by omega)
  obtain ⟨g1, g⟩ := at_head W hi.le hpc (by decide) line1124.2.2 (by decide)
  have h := head1121 (i := i - (1124 - 1121)) (by omega) (hp.mono (Nat.sub_le ..)) g1
  rw [← g 3 (by decide), ← g 284 (by decide), h3, h4] at h
  refine ⟨h.1, h.2, ?_⟩
  have Nx := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨tm, h6, h7⟩ := (Option.any_eq_true _ _).1 line1124.2.1
  rw [rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .disp 834 64 17152) (by rw [show (W.st t i).pc = 1124 from hpc]; exact h6), ← strip_eval, sameT_eq h7]
  have he : expT.eval (W.ρ t i) = 4 * t.1.val + wp t - 4 := by rw [exp_eval (by rw [h3, h4]; exact h), h3, h4]
  rw [cntA_eval (buf hi.le hp (by omega) (by rw [hpc]; decide)) (buf_room W).2.1 he (by omega)]
/-- And line 1020 waits for it. -/
theorem at1020 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 1020) : 4 ≤ 4 * t.1.val + wp t ∧ 4 * t.1.val + wp t ≤ 19 ∧ (W.st t i).val (env k d t) (.disp 759 64 0) = some (bufA k + 17152 + 8 * (4 * t.1.val + wp t - 4)) := by
  obtain ⟨h3, h4⟩ := who_num hi.le hp (by omega)
  have h := exp_from hi.le hp (by omega)
  have he : expT.eval (W.ρ t i) = 4 * t.1.val + wp t - 4 := by rw [exp_eval h, h3, h4]
  rw [h3, h4] at h
  refine ⟨h.1, h.2, ?_⟩
  have Nx := W.nx (List.getElem?_eq_getElem hi)
  rw [rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .disp 759 64 0) (by rw [show (W.st t i).pc = 1020 from hpc]; exact adr1020.2)]
  have hb := buf hi.le hp (by omega) (by rw [hpc]; decide)
  have : (Term.disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) expM (.lit 8))) (.lit 17152)) 64 0).eval (W.ρ t i) = bufA k + 17152 + 8 * (4 * t.1.val + wp t - 4) := by
    rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
    simp only [Term.eval, expM_eval, he, hb, op_wide32, op_add]
    exact word_num (by omega) (buf_room W).2.1
  rw [this]

/-- The words that `SafeBuf` is asked for here, with their sizes. -/
def Region (o s : Nat) : Prop := 17152 ≤ o ∧ o < 17280 ∧ s = 8 ∨ (37632 ≤ o ∧ o < 37984 ∨ 21140224 ≤ o ∧ o < 22246144) ∧ s = 4

/-- **A line that clears keeps to the words of its size**; and an expert's total is cleared by line 1124. -/
theorem zero_split {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hz : zeroSt (W.pc t i) = true) {o v j w : Nat} {a x : Src Nat} (hl : line (W.pc t i) = (none, .st .weak (.sp .global) w a [x])) (hv : (W.st t i).val (env k d t) a = some v) (hj : j < w) (h : v + j = bufA k + o) :
    ¬(128 ≤ o ∧ o < 136) ∧ (17152 ≤ o ∧ o < 17280 → W.pc t i = 1124) ∧ (w = 8 ∧ (∀ r ∈ words4, ¬(r.1 ≤ o ∧ o < r.2)) ∨ w = 4 ∧ ∀ r ∈ words8, ¬(r.1 ≤ o ∧ o < r.2)) := by
  have hy : (a, w) ∈ gtaps (line (W.pc t i)).2 := by rw [hl]; exact List.mem_singleton.2 (Prod.ext rfl (Nat.mul_one _).symm)
  have ho := List.all_eq_true.1 sizes_ok _ (List.mem_range.2 ((W.way t).pc_lt hi))
  rw [show (W.st t i).pc = W.pc t i from rfl, hz] at ho
  simp only [Bool.not_true, Bool.false_or] at ho
  have off : ∀ {lo hi'}, besides (W.pc t i) lo hi' = true → ¬(lo ≤ o ∧ o < hi') := fun {lo hi'} hb => by
    unfold besides at hb
    rw [Bool.or_eq_true] at hb
    rcases hb with hb | hb
    · have := in_tab hi hp hb hy hv hj h; omega
    · have := in_tab hi hp hb hy hv hj h; omega
  have far4 : (8426240 ≤ o ∧ o < 8426944 ∨ 17152 ≤ o ∧ o < 17280) → ∀ r ∈ words4, ¬(r.1 ≤ o ∧ o < r.2) := fun h r hr => by
    have := (by decide : ∀ r ∈ words4, 17280 ≤ r.1 ∧ (r.2 ≤ 8426240 ∨ 8426944 ≤ r.1)) r hr; omega
  have far8 : (37632 ≤ o ∧ (o < 8426240 ∨ 8426944 ≤ o)) → ∀ r ∈ words8, ¬(r.1 ≤ o ∧ o < r.2) := fun h r hr => by
    simp only [words8, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp only <;> omega
  unfold sizeOk at ho
  rw [hl] at ho
  split at ho
  · rename_i heq
    cases heq
    simp only [Bool.or_eq_true, Bool.and_eq_true] at ho
    rcases ho with ⟨⟨h1, h2⟩, h3⟩ | h1
    · exact ⟨off h3, fun h => absurd h (off h2), .inl ⟨rfl, fun r hr => off (List.all_eq_true.1 h1 r hr)⟩⟩
    · simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Nat.beq_eq] at h1
      have hc : W.pc t i ∈ [936, 946, 956] ∨ W.pc t i = 1124 := by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto
      rcases hc with hc | hc
      · obtain ⟨v', c, h2⟩ := clears8 _ hc
        obtain ⟨a', h4, -, m, h3, h5⟩ := clears_at hi hp h2 hy
        rw [hv] at h4
        have := (Option.some.inj h4).trans h5
        simp only [Bool.cond_true] at this
        exact ⟨by omega, by omega, .inl ⟨rfl, far4 (by omega)⟩⟩
      · obtain ⟨h2, h3, h4⟩ := at1124 hi hp hc
        rw [hc, line1124.1, List.mem_singleton] at hy
        cases hy
        rw [hv] at h4
        have := Option.some.inj h4
        exact ⟨by omega, fun _ => hc, .inl ⟨rfl, far4 (by omega)⟩⟩
  · rename_i heq
    cases heq
    have fin : (37632 ≤ o ∧ (o < 8426240 ∨ 8426944 ≤ o)) → ¬(128 ≤ o ∧ o < 136) ∧ (17152 ≤ o ∧ o < 17280 → W.pc t i = 1124) ∧ (4 = 8 ∧ (∀ r ∈ words4, ¬(r.1 ≤ o ∧ o < r.2)) ∨ 4 = 4 ∧ ∀ r ∈ words8, ¬(r.1 ≤ o ∧ o < r.2)) := fun h => ⟨by omega, by omega, .inr ⟨rfl, far8 h⟩⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at ho
    rcases ho with ((⟨h1, h3⟩ | ho) | ho) | ⟨ho, ho'⟩
    · exact ⟨off h3, fun h => absurd h (off (List.all_eq_true.1 h1 _ (.head _))), .inr ⟨rfl, fun r hr => off (List.all_eq_true.1 h1 r hr)⟩⟩
    · obtain ⟨a', h1, h2⟩ := in608 hi hp ho hy
      obtain ⟨h3, h4⟩ := loop608 hi.le hp ho
      have h5 := List.all_eq_true.1 (by decide +kernel : ((gtaps (line 608).2).all fun x => (rd (bankAt 608) x.1).any fun t => sameT (strip t) (.disp (.var 108960) 64 0)) = true) (a, 4) (ho ▸ hy)
      obtain ⟨tm, h6, h7⟩ := (Option.any_eq_true _ _).1 h5
      have Nx := W.nx (List.getElem?_eq_getElem hi)
      have h8 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := a) (by rw [show (W.st t i).pc = 608 from ho]; exact h6)
      rw [hv, ← strip_eval, sameT_eq h7, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval] at h8
      have h8 := Option.some.inj h8
      simp only [Term.eval, h4] at h8
      have := (buf_room W).2.1
      exact fin (by omega)
    · obtain ⟨⟨p, v', c, o', two⟩, h1, h2⟩ := List.any_eq_true.1 ho
      simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at h2
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨a', h4, -, m, h3, h5⟩ := clears_at hi hp h1 hy
      have h9 : o' = 37632 ∨ o' = 4231936 ∨ o' = 16814848 := (by decide : ∀ q ∈ clears, q.2.2.2.2 = false → q.2.2.2.1 = 37632 ∨ q.2.2.2.1 = 4231936 ∨ q.2.2.2.1 = 16814848) _ h1 rfl
      rw [hv] at h4
      have := (Option.some.inj h4).trans h5
      simp only [Bool.cond_false] at this
      exact fin (by omega)
    · obtain ⟨p, h1, h2⟩ := List.any_eq_true.1 ho
      rw [Nat.beq_eq] at h2; subst h2
      obtain ⟨a', h2, h3⟩ := rows_in hi hp h1 hy
      rw [hv] at h2; cases h2
      have h4 := List.all_eq_true.1 (List.all_eq_true.1 _root_.Lachesis.MegaMoe.rows_ok _ h1) _ hy
      rw [Bool.and_eq_true] at h4
      obtain ⟨tm, h6, h7⟩ := (Option.any_eq_true _ _).1 h4.2
      obtain ⟨t', ht⟩ : ∃ t', rowT (W.pc t i) = rowA t' := (row_kinds _ h1).resolve_left fun h => by rw [h] at ho'; cases ho'
      have Nx := W.nx (List.getElem?_eq_getElem hi)
      have h8 := rd_ok Nx.win Nx.lt32 Nx.on.2 h6
      rw [hv, ← strip_eval, sameT_eq h7, ht] at h8
      have h8 := Option.some.inj h8
      have := rowA_low (buf hi.le hp (by have : ∀ p ∈ rowLs, 118 ≤ p := by decide
                                         exact this _ h1) ((W.way t).pc_lt hi)) (buf_room W).2.1 (h8 ▸ h3.1)
      exact fin (by omega)
  · cases ho
/-- So it clears one of these words whole. -/
theorem zero_word' {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hz : zeroSt (W.pc t i) = true) {o s v j w : Nat} {a x : Src Nat} (hl : line (W.pc t i) = (none, .st .weak (.sp .global) w a [x])) (hv : (W.st t i).val (env k d t) a = some v) (hj : j < w) (h : v + j = bufA k + o) (hs : Region o s) : w = s ∧ (o < 17280 → W.pc t i = 1124) := by
  obtain ⟨-, h1, h2⟩ := zero_split hi hp hz hl hv hj h
  unfold Region at hs
  refine ⟨?_, fun _ => h1 (by omega)⟩
  rcases h2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · have h3 := h2 (37632, 37984) (by decide); have h4 := h2 (21140224, 22246144) (by decide); simp only at h3 h4; omega
  · have h3 := h2 (17152, 17280) (by decide); simp only at h3; omega

/-- No byte of operand `y` of line `p` lies from `lo` to `hi`, by the ranges that hold when the totals are right. -/
def besideO (p : Nat) (y : Src Nat × Nat) (lo hi : Nat) : Bool := Nat.ble 118 p && (rd (bankAt p) y.1).any fun t => (rngAt (allAt facts (ranges ++ owed) p) p [] t).any fun r => Nat.ble y.2 lo && r.le ⟨1, 0, lo - y.2, 1, 0⟩ || Nat.ble y.2 371311872 && r.le ⟨1, hi, 371311872 - y.2, 1, 0⟩
/-- The words, and the lines that only read them. -/
def readT : List (Nat × Nat × List Nat) := [(128, 136, [5473]), (17152, 17280, [627, 1020]), (37632, 37984, [1437]), (4231936, 4232288, []), (8426240, 8426944, [1483]), (16814848, 16815200, [2965]), (21009152, 21013472, [1443]), (21140224, 22246144, [663])]
theorem reads_ok : ((List.range len).all fun p => gwr (line p).2 || [627, 663, 1020, 1437, 5473].any (Nat.beq p) || (gtaps (line p).2).all fun y => readT.all fun r => r.2.2.any (Nat.beq p) || besideO p y r.1 r.2.1) = true := by decide +kernel
theorem block_known : (11140, (⟨0, 0, 87, 1, 0⟩ : Iv)) ∈ ranges ++ owed := by simp [ranges, owed]

/-- **Who only reads one of these words is at a line of the table.** -/
theorem read_split {N : Nat → Nat} (TN : Totals W N) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hw : gwr (line (W.pc t i)).2 = false) {y : Src Nat × Nat} (hy : y ∈ gtaps (line (W.pc t i)).2) {v j o : Nat} (hv : (W.st t i).val (env k d t) y.1 = some v) (hj : j < y.2) (h : v + j = bufA k + o) :
    ∀ r ∈ readT, r.1 ≤ o → o < r.2.1 → W.pc t i ∈ r.2.2 := by
  have Nx := W.nx (List.getElem?_eq_getElem hi)
  have hlt : W.pc t i < len := Nx.lt
  have hO := owed_all TN t i hi.le hp
  obtain ⟨-, h64, -⟩ := buf_room W
  have ho := List.all_eq_true.1 reads_ok _ (List.mem_range.2 hlt)
  rw [hw] at ho
  simp only [Bool.false_or, Bool.or_eq_true] at ho
  rcases ho with ho | ho
  · -- each by its address
    have fin : ∀ {lo hi'}, lo ≤ o → o < hi' → (∀ r ∈ readT, W.pc t i ∈ r.2.2 ∨ r.2.1 ≤ lo ∨ hi' ≤ r.1) → ∀ r ∈ readT, r.1 ≤ o → o < r.2.1 → W.pc t i ∈ r.2.2 := fun {lo hi'} h1 h2 h3 r hr h4 h5 => (h3 r hr).resolve_right (by omega)
    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Nat.beq_eq] at ho
    rcases ho with ho | ho | ho | ho | ho
    · obtain ⟨e, h1, h2, h3⟩ := at627 hi hp ho hy
      rw [hv] at h2
      have := Option.some.inj h2
      exact fin (lo := 17152) (hi' := 17280) (by omega) (by omega) (by rw [ho]; decide)
    · obtain ⟨a1, a2, -⟩ := line663
      rw [ho, a1, List.mem_singleton] at hy; subst hy
      obtain ⟨e, h1, s, h2, h3⟩ := poll663 TN hi hp ho
      have h4 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .disp 497 64 0) (by rw [show (W.st t i).pc = 663 from ho]; exact a2)
      rw [hv, h3] at h4
      have := Option.some.inj h4
      have := TN.each e (by omega)
      exact fin (lo := 21140224) (hi' := 22246144) (by omega) (by omega) (by rw [ho]; decide)
    · obtain ⟨h1, h2, h3⟩ := at1020 hi hp ho
      rw [ho, adr1020.1, show gtaps (none, _).2 = [((.disp 759 64 0 : Src Nat), 8)] from rfl, List.mem_singleton] at hy; subst hy
      rw [hv] at h3
      have := Option.some.inj h3
      exact fin (lo := 17152) (hi' := 17280) (by omega) (by omega) (by rw [ho]; decide)
    · have hb : W.ρ t i 11140 ≤ 87 := by
        obtain ⟨z, e, -, g, -⟩ := (wide facts_ok ranges_ok owed_ok hi.le hp hO).1 _ block_known
        have e : W.ρ t i 11140 = 0 + z := e
        have g : z ≤ 87 := g
        omega
      have h3 := la_adr hi hp ho rfl hb
      rw [ho, line1437.1, show gtaps (none, _).2 = [((.disp 1093 64 0 : Src Nat), 4)] from rfl, List.mem_singleton] at hy; subst hy
      rw [hv] at h3
      have := Option.some.inj h3
      exact fin (lo := 37632) (hi' := 37984) (by omega) (by omega) (by rw [ho]; decide)
    · obtain ⟨h2, h3⟩ := at5473 hi hp ho y hy
      rw [hv] at h2
      have := Option.some.inj h2
      exact fin (lo := 128) (hi' := 136) (by omega) (by omega) (by rw [ho]; decide)
  · intro r hr h4 h5
    have h1 := List.all_eq_true.1 (List.all_eq_true.1 ho y hy) r hr
    rw [Bool.or_eq_true] at h1
    rcases h1 with h1 | hb
    · obtain ⟨p, h2, h3⟩ := List.any_eq_true.1 h1
      rw [Nat.beq_eq] at h3; rw [h3]; exact h2
    exfalso
    unfold besideO at hb
    rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at hb
    obtain ⟨tm, g1, g2⟩ := (Option.any_eq_true _ _).1 hb.2
    obtain ⟨r, g3, g4⟩ := (Option.any_eq_true _ _).1 g2
    have hK := known_at hi hp hO hb.1
    have hv' := rd_ok Nx.win Nx.lt32 Nx.on.2 g1
    simp only [Bool.or_eq_true, Bool.and_eq_true, ble_dec, decide_eq_true_eq] at g4
    rcases g4 with ⟨g4, g5⟩ | ⟨g4, g5⟩ <;>
    · obtain ⟨z, z1, z2, z3, -⟩ := le_ok (hK.at_ (starts_ok W t) (by simp) g3) g5
      rw [hv, z1, starts_one] at hv'
      have := Option.some.inj hv'
      simp only at z2 z3
      omega
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.zero_word'
#print axioms Lachesis.MegaMoe.World.read_split
