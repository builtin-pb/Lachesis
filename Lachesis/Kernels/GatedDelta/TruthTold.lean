import Kernels.GatedDelta.TruthWarp

/-! # What two lanes are told alike

Parameters, answers of the warp that did not fail, and the warp's own numbers are the same for both lanes. -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

namespace History
variable (H : History k d) {t t' : Thread k} {i i' I I' n : Nat} {r r' : Rec}

/-- No meeting of the first records failed. -/
def Well (t : Thread k) (n : Nat) : Prop := ∀ i < n, ∀ r, (H.runs t)[i]? = some r → (line (H.st t i).pc).2.mask.isSome → r.fails = false

theorem half {t : Thread k} {n : Nat} (hn : n ≤ (H.runs t).length) : H.Known t n [(2327, wp t % 4 * 2097152)] := by
  have h := ((H.known_tid t hn).alu hn 2165 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 2166 rfl (by decide +kernel) rfl (by decide +kernel)
  have key : ∀ x : Fin 384, AluOp.apply (.and 32) [AluOp.apply (.shl 32) [x.val, 16], 6291456] = x.val / 32 % 4 * 2097152 := by decide +kernel
  intro i hi hp z hz hs
  rw [List.mem_singleton] at hz; subst hz
  exact (h i hi hp _ (List.mem_cons_self ..) hs).trans (congrArg some (key ⟨t.2.val, H.setup.tid t⟩))

theorem told2 (h1 : t'.1 = t.1) (h2 : wp t' = wp t) (hI : I ≤ (H.runs t).length) (hI' : I' ≤ (H.runs t').length) (past : H.Past t I) (past' : H.Past t' I')
    (well : H.Well t I) (well' : H.Well t' I')
    (info : ∀ {i i'}, i < I → i' < I' → Tog (H.st t) (H.st t') i i' → (H.st t i).pc = (H.st t' i').pc → infoLoads.contains (H.st t i).pc = true →
      ∀ x ∈ Instr.dsts (line (H.st t i).pc).2, shared x = true → (H.st t (i + 1)).regs x = (H.st t' (i' + 1)).regs x) :
    Told2 (H.st t) (H.st t') I I' := by
  intro i i' hi hi' g hp ht x hx hs
  have T := H.st_tape t
  have T' := H.st_tape t'
  have hr := List.getElem?_eq_getElem (l := H.runs t) (i := i) (by omega)
  have hr' := List.getElem?_eq_getElem (l := H.runs t') (i := i') (by omega)
  have hlt := T.lt H.setup hr
  have hl := line_is hlt
  have w := well i hi _ hr
  have w' := well' i' hi' _ hr'
  have inf := info hi hi' g hp
  obtain ⟨p, hp0⟩ : ∃ p, (H.st t i).pc = p := ⟨_, rfl⟩
  rw [← hp] at w'
  rw [hp0] at ht hx hl w w' inf hlt
  obtain ⟨⟨gd, a⟩, hli⟩ : ∃ l, line p = l := ⟨_, rfl⟩
  have hc : line (H.st t i).pc = (gd, a) := by rw [hp0, hli]
  have hc' : line (H.st t' i').pc = (gd, a) := by rw [← hp, hp0, hli]
  rw [hli] at ht hx hl w w' inf
  have bare : gd = none := hl.bare.resolve_right (by rintro ⟨q, rfl⟩; cases hx)
  subst bare
  simp only at ht hx hl w w' inf
  unfold told at ht
  split at ht
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hx
    rw [H.par hr (past i hi) hc ht.1 ht.2 hj, H.par hr' (past' i' hi') hc' ht.1 ht.2 hj]
  · exact inf ht x hx hs
  · rename_i y q b sh m
    have ne : x ≠ q := by rintro rfl; simp [hs] at ht
    have e : x = y := by simpa [Instr.dsts, ne] using hx
    subst e
    obtain ⟨u, j, v, s, u1, u2, u3, u4, u5, u6, u7, u8, u9⟩ := H.shfl hr (w rfl) hc ne
    obtain ⟨u', j', v', s', u1', u2', u3', u4', u5', u6', u7', u8', u9'⟩ := H.shfl hr' (w' rfl) hc' ne
    have hu : u' = u := by
      refine Prod.ext (u1'.trans (h1.trans u1.symm)) (Fin.ext ?_)
      have e1 : u'.2.val / 32 = u.2.val / 32 := u2'.trans (h2.trans u2.symm)
      have e2 : u'.2.val % 32 = u.2.val % 32 := u3'.trans u3.symm
      omega
    subst hu
    obtain ⟨_, _, _, u5⟩ := u5
    obtain ⟨_, _, _, u5'⟩ := u5'
    obtain rfl := H.once u4 u4' u5 u5' (u6.trans (g.meets.trans u6'.symm))
    rw [u8] at u8'; cases u8'
    rw [u9, u9']
  · rename_i y q m
    have ne : x ≠ q := by rintro rfl; simp [hs] at ht
    have e : x = y := by simpa [Instr.dsts, ne] using hx
    subst e
    rw [H.elect hr (w rfl) hc ne, H.elect hr' (w' rfl) hc' ne, h1, h2]
  · rw [Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq] at ht
    have look : ∀ {q : Nat} {o xs}, line q = (none, .alu o x xs) → p = q → Nat.blt x regs = true → inS (spanOf x) (q + 1) = true → Nat.blt (q + 1) Site.length = true → plain (line q).2 = true → (line q).2.holds = false →
        (∃ v, ∀ u : Thread k, (u = t ∨ u = t') → ∀ n, n ≤ (H.runs u).length → H.Known u n [(x, v)]) → (H.st t (i + 1)).regs x = (H.st t' (i' + 1)).regs x := by
      intro q o xs _ hq _ hs hb hpl hh ⟨v, hv⟩
      subst hq
      have n1 : (H.st t (i + 1)).pc = p + 1 := by rw [T.on H.setup hr (by rw [hp0]; exact hpl) (.inl (by rw [hp0]; exact hh)), hp0]
      have n2 : (H.st t' (i' + 1)).pc = p + 1 := by rw [T'.on H.setup hr' (by rw [← hp, hp0]; exact hpl) (.inl (by rw [← hp, hp0]; exact hh)), ← hp, hp0]
      rw [hv t (.inl rfl) (i + 1) (by omega) (i + 1) le_rfl (by rw [n1]; exact Nat.blt_eq.mp hb) _ (List.mem_singleton_self _) (by rw [n1]; exact hs),
        hv t' (.inr rfl) (i' + 1) (by omega) (i' + 1) le_rfl (by rw [n2]; exact Nat.blt_eq.mp hb) _ (List.mem_singleton_self _) (by rw [n2]; exact hs)]
    rcases ht with ht | ht
    · subst ht
      have e : x = 98 := by
        have : (line 71).2 = .alu (.shr 32 false) 98 [.reg 97, .imm 5] := rfl
        rw [hli] at this; cases this; simpa [Instr.dsts] using hx
      subst e
      refine look (q := 71) rfl rfl rfl (by decide +kernel) rfl rfl rfl ⟨wp t, fun u hu n hn i hi hp z hz => ?_⟩
      rw [List.mem_singleton] at hz; subst hz
      have := H.known_tid u hn i hi hp (98, wp u) (.head _)
      rcases hu with rfl | rfl
      · exact this
      · rw [h2] at this; exact this
    · subst ht
      have e : x = 2327 := by
        have : (line 2166).2 = .alu (.and 32) 2327 [.reg 2326, .imm 6291456] := rfl
        rw [hli] at this; cases this; simpa [Instr.dsts] using hx
      subst e
      refine look (q := 2166) rfl rfl rfl (by decide +kernel) rfl rfl rfl ⟨wp t % 4 * 2097152, fun u hu n hn => ?_⟩
      rcases hu with rfl | rfl
      · exact H.half hn
      · rw [← h2]; exact H.half hn
  · cases ht

end History
end Lachesis.GatedDelta
