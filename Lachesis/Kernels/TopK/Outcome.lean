import Kernels.TopK.Final
import Kernels.TopK.Order

/-! # A launch whose rows end as they should leaves what `Results` says -/

namespace Lachesis.TopK
open Front Exec Phased World Classical
variable {k : KLaunch} {d : KDecoded}

section
variable (h : Setup k d)
include h

/-- A score by the host's words is the score that the blocks load. -/
theorem score_sco {r j : Nat} (hr : r < rows k) (hj : j < len k r) : score k r j = sco k d r j := by
  obtain ⟨h1, -, A2, hA2, e1, e2, e3⟩ := len_le h hr
  obtain ⟨A, hA, g1, g2⟩ := (h.host.arrays .scores).2
  obtain ⟨m, hm⟩ := h.host.stride_.1
  have hsz : (r + 1) * (2 * stride k) ≤ rows k * (2 * stride k) := Nat.mul_le_mul_right _ hr
  rw [Nat.succ_mul] at hsz
  simp only [Arr.size] at g2
  have same {B C : Front.Alloc} (hB : B ∈ k.allocs) (hC : C ∈ k.allocs) {a : Nat} (h1 : B.base ≤ a ∧ a < B.base + B.size) (h2 : C.base ≤ a ∧ a < C.base + C.size) : B = C := by
    obtain ⟨b, hb⟩ := List.mem_iff_getElem?.1 hB
    obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 hC
    obtain rfl : b = c := by
      by_contra hne
      rcases h.admits.apart b c B C hb hc hne with h | h <;> omega
    rw [hb] at hc; exact Option.some.inj hc
  generalize hp : Arr.scores.addr k + r * (2 * stride k) = p at *
  let w := p + 4 * (j / 2)
  let b (i : Nat) : Nat := ((A.init (w - A.base + i)).map Fin.val).getD 0
  have hb (i : Nat) : b i < 256 := by
    change ((A.init (w - A.base + i)).map Fin.val).getD 0 < 256
    cases A.init (w - A.base + i) with
    | none => decide
    | some v => exact v.isLt
  have hw : k.word w = b 0 + 256 * (b 1 + 256 * (b 2 + 256 * b 3)) := by
    obtain ⟨B, hB⟩ : ∃ B, k.allocs.find? (fun A => A.base ≤ w ∧ w + 4 ≤ A.base + A.size) = some B :=
      Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨A, hA, by simp [w]; omega⟩)
    have hBr := List.find?_some hB
    simp only [decide_eq_true_eq] at hBr
    obtain rfl := same (List.mem_of_find?_eq_some hB) hA (a := w) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    unfold KLaunch.word
    rw [hB, Option.map_some, Option.getD_some]
    exact digits_sum b
  have hy {i : Nat} (hi : w + i < p + 2 * len k r) : hby k d (w + i) = b i := by
    obtain rfl := same hA2 hA (a := p) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    have hg : Given k (gb k (w + i)) := ⟨w + i, .inr ⟨r, hr, by omega, by omega⟩, rfl⟩
    have hs := e3 (w + i - p) (by omega)
    rw [show p - A2.base + (w + i - p) = w - A2.base + i by omega] at hs
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hs
    have hbi : b i = v.val := by change ((A2.init (w - A2.base + i)).map Fin.val).getD 0 = _; rw [hv]; rfl
    have hh : k.Holds (w + i) 1 v := ⟨A2, hA, by omega, by omega, fun j hj => by
      obtain rfl : j = 0 := by omega
      rw [show w + i - A2.base + 0 = w - A2.base + i by omega, hv]; simp [Nat.mod_eq_of_lt v.isLt]⟩
    have := Lachesis.KLaunch.Holds.init h.admits hh (j := 0) (by decide) (h.gb_in (Lachesis.KLaunch.Written.buffer ⟨A2, hA, by omega, by omega, e3⟩) (by omega) hi)
    unfold hby mem0
    rw [Nat.add_zero] at this
    rw [hbi, ite_eq_left (given_num h hg).1, ite_eq_left hg, this]
    simp [Nat.mod_eq_of_lt v.isLt]
  unfold score sco sbase
  rw [hp, show p + 4 * (j / 2) = w from rfl, hw]
  have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3
  rcases Nat.mod_two_eq_zero_or_one j with h2 | h2
  · rw [show p + 2 * j = w + 0 by omega, show w + 0 + 1 = w + 1 by omega, hy (by omega), hy (by omega), h2]; omega
  · rw [show p + 2 * j = w + 2 by omega, show w + 2 + 1 = w + 3 by omega, hy (by omega), hy (by omega), h2]; omega

/-- A word of the output, by its address. -/
theorem out_bytes {r i : Nat} (hr : r < rows k) (hi : i < 2048) : bytesAt k (Arr.output.addr k + 4 * (2048 * r + i)) 4 = some (outw k r i) := by
  unfold bytesAt outw
  refine mapM_some fun j hj => ?_
  have hj := List.mem_range.1 hj
  rw [show Arr.output.addr k + 4 * (2048 * r + i) + j = Arr.output.addr k + 8192 * r + 4 * i + j by omega]
  exact h.gb_in (buf_out h hr) (by omega) (by omega)

set_option maxRecDepth 100000 in
/-- **From the rows' last memories to the end of the run.** -/
theorem outcome (hd : decodeKernelText text = .ok d) {D : Nat → Loc → Prop} {N N' B F0 : Nat} (P : ∀ F ≥ F0, Plan h (fun t => T0 (k := k) (t := t) F) (mem0 k d) (Given k) (Mine k) D (Won k d) N N' B)
    {runs : Thread k → List Rec} (hI : (k.prog d).Issued runs) {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} (he : (k.prog d).Executes runs G) (ha : G.Admitted) :
    Confined k G ∧ ((k.prog d).Complete runs → ∃ pick, Picked k G pick) := by
  obtain ⟨F, hF, hl⟩ : ∃ F ≥ F0, ∀ t, (runs t).length < F := by
    refine ⟨F0 + (Finset.univ.sup fun t => (runs t).length) + 1, by omega, fun t => ?_⟩
    have := Finset.le_sup (f := fun t => (runs t).length) (Finset.mem_univ t); omega
  have W := world_full h (T0 := fun t => T0 F) (fun t => follows h t F F le_rfl) hI he ha hl (n := fun t => (runs t).length) (.inl fun _ => rfl)
  have hw := not_wrong (P F hF) W fun _ => le_rfl
  refine ⟨fun e l h1 h2 h3 h4 => ?_, fun hc => ?_⟩
  · have hB : IsB l := by cases l with | byte | heap => exact True.intro | _ => exact h4.elim
    obtain ⟨t, i, hwa⟩ := W.write_at h1 h3 hB h2
    have hm := ((P F hF).write W hwa).2.2.2 (by
      cases l with
      | byte v p o => obtain rfl : p = none := h4; exact .inr ⟨_, _, rfl⟩
      | heap a b => exact .inl ⟨_, _, rfl⟩
      | _ => exact h4.elim)
    obtain ⟨x, a, hx, h5, h6, -, h7⟩ := mine_at h hm
    exact ⟨x, by rcases hx with rfl | rfl <;> simp, a - x.addr k, by omega, by rwa [show x.addr k + (a - x.addr k) = a by omega]⟩
  have hf : ¬G.Failed := fun h => hw (.inr (.inr (.inr (.inr (.inr h)))))
  have W2 := world_full h (fun t => follows h t F F le_rfl) hI he ha hl (n := fun t => (runs t).length + 1) (.inr ⟨fun _ => rfl, hc, hf⟩)
  have hst : Stall runs fun t => (runs t).length + 1 := ⟨((⟨0, by rw [h.nctas]; have := h.rows_pos; omega⟩, ⟨0, by rw [h.nthreads]; decide⟩) : Thread k), by simp⟩
  have hrun := fun t => (hc.run (hc.not_cancels (noCancel h)) t).imp fun _ h => h.1
  have key : ∀ r, ∃ f : Nat → Nat, r < rows k → (∀ i < 2048, Final k G r i (if i < len k r then f i else 2 ^ 32 - 1)) ∧ (∀ i < min 2048 (len k r), f i < len k r) ∧ (∀ i < min 2048 (len k r), ∀ j < min 2048 (len k r), f i = f j → i = j) ∧
      ∀ i < min 2048 (len k r), ∀ p < len k r, (∀ j < min 2048 (len k r), f j ≠ p) → ek (sco k d r p) ≤ ek (sco k d r (f i)) := fun r => by
    by_cases hr : r < rows k
    swap
    · exact ⟨id, fun h => (hr h).elim⟩
    obtain ⟨M, ⟨⟨f, hL⟩, hN⟩, hM⟩ := (P F hF).finals W2 hst (fit_of h hd) hrun hr
    refine ⟨f, fun _ => ⟨fun i hi => ?_, hL.lt, hL.inj, hL.top⟩⟩
    have ends {v : Nat} (hv : v < 2 ^ 32) (hh : M.Has (outw k r i) v) : Final k G r i v := ⟨_, out_bytes h hr hi, ends_word ha (fun l hl => space_bits h W.up.space (by obtain ⟨_, _, rfl⟩ := mine_heap h (outw_mine h hr hi l hl); trivial)) (by simpa [outw] using hv) fun j l hl => by
      have hm := outw_mine h hr hi l (List.mem_of_getElem? hl)
      exact hM l _ (mine_heap h hm) hm (hh j l hl)⟩
    split
    · exact ends (by have := hL.lt i (by omega); have := (len_le h hr).2.1; omega) (hL.word i (by omega))
    · exact ends (by decide) (hN i hi (by omega))
  choose pick hpick using key
  refine ⟨pick, fun r hr => (hpick r hr).1, fun r hr i hi => (hpick r hr).2.1 i hi, fun r hr i hi j hj => (hpick r hr).2.2.1 i hi j hj, fun r hr j hj hn i hi => ?_⟩
  obtain ⟨-, g1, g2, g3⟩ := hpick r hr
  by_cases h2 : i < len k r
  · rw [score_sco h hr hj, score_sco h hr (g1 i (by omega))]
    exact noMore_of_ek (sco_lt k d r j) (sco_lt k d r _) (g3 i (by omega) j hj fun i' hi' => hn i' (by omega))
  · -- a row that fits is listed whole
    exfalso
    have hs : (Finset.range (len k r)).image (pick r) = Finset.range (len k r) := Finset.eq_of_subset_of_card_le (fun x hx => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx; exact Finset.mem_range.2 (g1 a (by have := Finset.mem_range.1 ha; omega)))
      (by rw [Finset.card_image_of_injOn fun a ha b hb e => g2 a (by have := Finset.mem_range.1 ha; omega) b (by have := Finset.mem_range.1 hb; omega) e])
    obtain ⟨a, ha, e⟩ := Finset.mem_image.1 (hs ▸ Finset.mem_range.2 hj)
    exact hn a (by have := Finset.mem_range.1 ha; omega) e
end
end Lachesis.TopK
#print axioms Lachesis.TopK.outcome
