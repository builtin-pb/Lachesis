import Kernels.MegaMoeEightGpus.Agree

/-! # A lane that has not come to its mates' meeting is behind them

One lane of a warp stands at a meeting; another has stopped somewhere, with no more meetings than the first. Then the second has stopped where the first has been, or in a stretch that the warp's lanes go through apart, which it entered with the first (`agree_to`): so it has been at every line that all lanes come to at most as often. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp

variable {e e' : Env Nat Loc} {rs rs' : List Rec} {z z' : State} {st st' : Nat → State} {ρ ρ' : Nat → Valuation}

theorem Tog.symm {n i i' : Nat} (h : Tog n st st' ρ ρ' i i') : Tog n st' st ρ' ρ i' i :=
  ⟨h.meets.symm, h.same.symm, fun K hK => (h.cnt K hK).symm, let ⟨j, a, b⟩ := h.hd; ⟨j, b, a⟩⟩

theorem Tog.first (T : Tape e rs z st ρ) (T' : Tape e' rs' z' st' ρ') (M : Mates e e') : Tog e.code.length st st' ρ ρ' 0 0 := by
  refine ⟨by rw [T.start.1, T'.start.1]; exact M.base, by rw [T.start.2, T'.start.2]; exact M.own, fun _ _ => rfl, ?_⟩
  have h1 : (st 0).pc = e.entry := by rw [T.start.1]; rfl
  have h2 : (st' 0).pc = e.entry := by rw [T'.start.1, M.entry]; rfl
  have : together e.entry = true := by rcases M.code.cases with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> decide +kernel
  exact ⟨_, .inl ⟨h1, this⟩, .inl ⟨h2, this⟩⟩

/-- **A lane that stands no further than its mate's meeting stands where the mate has been with it.** -/
theorem agree_to (T : Tape e rs z st ρ) (T' : Tape e' rs' z' st' ρ') (M : Mates e e') {I F : Nat} (hI : I < rs.length) (hF : F ≤ rs'.length)
    (hm : (line (st I).pc).2.mask.isSome) (hmt : (st' F).meets ≤ (st I).meets)
    (ok : ∀ {i r}, i < I → rs[i]? = some r → (line (st i).pc).2.mask.isSome → r.fails = false)
    (ok' : ∀ {i r}, i < F → rs'[i]? = some r → (line (st' i).pc).2.mask.isSome → r.fails = false)
    (heard : ∀ {i i' r r'}, i < I → i' < F → rs[i]? = some r → rs'[i']? = some r' → (st i).meets = (st' i').meets → Heard r r')
    (spec : ∀ {i i'}, i < I → i' < F → Tog e.code.length st st' ρ ρ' i i' → (st i).pc = (st' i').pc → Spec (st i).pc → Alike (st i).pc (st (i + 1)) (st' (i' + 1))) :
    ∃ i ≤ I, Tog e.code.length st st' ρ ρ' i F := by
  have lt' : e'.window < 2 ^ 32 := M.win ▸ M.lt
  have hs := M.lt
  have hlen := M.len
  obtain ⟨_, _, N⟩ := T.nxt M.code hs hI
  have hc := meets_tog N.lt hm
  have walk : ∀ n i i', i ≤ I → i' ≤ F → (I - i) + (F - i') = n → Tog e.code.length st st' ρ ρ' i i' → ∃ i ≤ I, Tog e.code.length st st' ρ ρ' i F := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro i i' hi hi' hn h
    by_cases h0 : i' = F
    · subst h0; exact ⟨i, hi, h⟩
    have h4 : i' < F := by omega
    by_cases h1 : i < I ∧ together (st i).pc = false
    · exact ih _ (by omega) (i + 1) i' h1.1 hi' rfl (h.apart T M.code rfl hs (by omega) h1.2)
    by_cases h2 : together (st' i').pc = false
    · exact ih _ (by omega) i (i' + 1) hi h4 rfl (h.symm.apart T' M.code' M.len.symm lt' (by omega) h2).symm
    have t1 : together (st i).pc = true := by
      by_cases h3 : i < I
      · simpa [h3] using h1
      · rw [show i = I by omega]; exact hc
    have t2 : together (st' i').pc = true := by simpa using h2
    have l1 : (st i).pc < e.code.length := by obtain ⟨_, _, N⟩ := T.nxt M.code hs (i := i) (by omega); exact N.in_code
    have l2 : (st' i').pc < e.code.length := by obtain ⟨_, _, N⟩ := T'.nxt M.code' lt' (i := i') (by omega); rw [hlen]; exact N.in_code
    have hq : (st i).pc = (st' i').pc := by
      obtain ⟨j, a, b⟩ := h.hd
      rcases a with ⟨a, -⟩ | ⟨a, -⟩ | a
      · rcases b with ⟨b, -⟩ | ⟨b, -⟩ | b
        · rw [a, b]
        · rw [b] at t2; cases t2
        · omega
      · rw [a] at t1; cases t1
      · omega
    by_cases h3 : i < I
    · have hr := List.getElem?_eq_getElem (l := rs) (i := i) (by omega)
      have hr' := List.getElem?_eq_getElem (l := rs') (i := i') (by omega)
      exact ih _ (by omega) (i + 1) (i' + 1) h3 h4 rfl (h.both T T' M hr hr' hq t1 (fun hk => ⟨ok h3 hr hk, ok' h4 hr' (hq ▸ hk), heard h3 h4 hr hr' h.meets⟩) (spec h3 h4 h hq))
    · obtain rfl : i = I := by omega
      exfalso
      obtain ⟨r, hr, N1⟩ := T'.nxt M.code' lt' (i := i') (by omega)
      have h5 := N1.counts (hq ▸ hm) (ok' h4 hr (hq ▸ hm))
      have h6 := T'.mono M.code' lt' (i := i' + 1) (j := F) h4 hF
      have := h.meets; omega
  exact walk _ 0 0 (Nat.zero_le _) (Nat.zero_le _) rfl (Tog.first T T' M)
end Lachesis.MegaMoeEightGpus
