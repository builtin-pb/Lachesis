import Proofs.SealKV.Theorem

namespace Lachesis.SealKV

open Front
open Lachesis.Float (f32 bf16)
open scoped BigOperators

private def sampleBase : Nat := 2^36
private def sampleSize : Nat := 2^17
private def sampleShape : Shape := ⟨3,15,0⟩

/-- Base-two LSEs for the five pieces. `none` is the negative-infinity mask. -/
private def sampleLse (p : Nat) : Option Nat :=
  ([some 0, some 1, none, some 2, some 3] : List (Option Nat))[p]?.join

private def sampleInit (i : Nat) : Fin 256 :=
  let word :=
    if i < 512 * (2 * sampleShape.warps * 4) then
      (f32.round .rn false false (.num (i / (512 * 2 * 4) % 5 == 1) 1 1 0)).getD 0
    else if 65536 ≤ i ∧ i < 65536 + 4 * (2 * sampleShape.warps * 4) then
      match sampleLse ((i - 65536) / (4 * 2 * 4) % 5) with
      | none => maskedWord
      | some l => (f32.round .rn false false (.num false l 1 0)).getD 0
    else
      let j := i - 69632
      if 69632 ≤ i ∧ j < 48 then
        if j % 16 < 4 then 5 * (j / 16) else if j % 16 < 8 then 5 else 0
      else 0
  Fin.ofNat _ (word / 256 ^ (i % 4))

private def sampleAlloc : Alloc := ⟨sampleBase,sampleSize,fun i => some (sampleInit i)⟩

private def sample : KLaunch :=
  { grid := (2,1,1), block := (256,1,1), dyn := 0, arch := Env.b300,
    args := [sampleBase,sampleBase+65536,sampleBase+69632,sampleBase+73728,12,1,4,0,1,0],
    allocs := [sampleAlloc] }

private def sampleDecodes (d : KDecoded) : Prop :=
  sample.args.length = d.params.length ∧
  (∀ pn ∈ d.params.zip sample.args, pn.2 < 256^pn.1.size) ∧
  (∀ v ∈ (d.vars sample.dyn).vars, v.space = .global → v.base+v.size ≤ sampleBase) ∧
  (PTX.checkLaunchDirectives d.dirs {grid := sample.grid, block := sample.block, cluster := some sample.cluster}).toOption =
    some sample.cluster ∧ (checkCluster d.peers sample.cluster).isOk

private instance (d : KDecoded) : Decidable (sampleDecodes d) := by unfold sampleDecodes; infer_instance

private theorem sampleDecoded : (decodeKernelText text).toOption.any (fun d => decide (sampleDecodes d)) = true := by
  native_decide

private theorem sampleAdmits {d : KDecoded} (hdec : decodeKernelText text = .ok d) : sample.Admits d := by
  have hs := sampleDecoded
  rw [hdec] at hs
  obtain ⟨hlen,hargs,hglob,hdir⟩ := of_decide_eq_true (show decide (sampleDecodes d) = true from hs)
  refine ⟨by decide,by decide,hlen,fun v n h => hargs (v,n) h,?_,?_,?_,by decide,by simp [sample],hdir⟩
  · intro a ha
    obtain rfl : a = sampleAlloc := by simpa [sample] using ha
    decide
  · intro k k' a a' ha ha' hne
    have hk := (List.getElem?_eq_some_iff.mp ha).1
    have hk' := (List.getElem?_eq_some_iff.mp ha').1
    change k < 1 at hk
    change k' < 1 at hk'
    exact (hne (by omega)).elim
  · intro a ha c t n hlo hhi
    obtain rfl : a = sampleAlloc := by simpa [sample] using ha
    change sampleBase ≤ n at hlo
    change n < sampleBase+sampleSize at hhi
    have hns : n < sharedGeneric := hhi.trans_le (by decide)
    have hnl : n < localGeneric := hhi.trans_le (by decide)
    simp only [Vars.locateIn_generic,not_le.mpr hns,not_le.mpr hnl,false_and,ite_false]
    unfold Vars.locate
    apply List.findSome?_eq_none_iff.mpr
    intro v hv
    obtain ⟨hm,hsp⟩ := List.mem_filter.mp hv
    have he : v.base+v.size ≤ n := (hglob v hm (by simpa using hsp)).trans hlo
    simp [Nat.not_lt_of_ge he]

private theorem sampleBuffer {a n : Nat} (ha : sampleBase ≤ a) (hn : a+n ≤ sampleBase+sampleSize) :
    sample.Buffer a n := ⟨sampleAlloc, List.mem_cons_self, ha, hn⟩

private theorem sampleWritten {a n : Nat} (ha : sampleBase ≤ a) (hn : a+n ≤ sampleBase+sampleSize) :
    sample.Written a n := ⟨sampleAlloc, List.mem_cons_self, ha, hn, fun _ _ => rfl⟩

private theorem pieceData : ∀ h < 3,
    pieceCount sample h = 5 ∧ firstWarp sample h = 5*h ∧ firstParity sample h = 0 := by native_decide

private theorem tableData : ∀ h < 3, ∀ i < 4,
    let a := tableEntry sample h+4*i
    sampleBase ≤ a ∧ a+4 ≤ sampleBase+sampleSize := by native_decide

private theorem workspaceData : ∀ r < 12, ∀ p < 5,
    let a := lseAddr sample r p
    let a' := opAddr sample r p
    sampleBase ≤ a ∧ a+4 ≤ sampleBase+sampleSize ∧
    sampleBase ≤ a' ∧ a'+512 ≤ sampleBase+sampleSize := by native_decide

/-- Twelve rows over two CTAs, each merging one four-piece batch and one tail piece. -/
theorem sample_contract {d : KDecoded} (hdec : decodeKernelText text = .ok d) : Contract sample d sampleShape := by
  have ha := sampleAdmits hdec
  refine ⟨ha,rfl,rfl,rfl,rfl,rfl,rfl,by decide,by decide,by decide,
    sampleBuffer (by decide) (by decide),sampleBuffer (by decide) (by decide),
    sampleBuffer (by decide) (by decide),sampleBuffer (by decide) (by decide),
    by decide,by decide,by decide,by decide,by simp [seqLens,sample,KLaunch.arg],?_,?_,?_,by unfold Apart; decide⟩
  · intro b hb _ h hh i hi
    change b < 3 at hb
    have hh' : h = 0 := by change h < 1 at hh; omega
    subst h
    change Word sample (tableEntry sample (b*1+0)+4*i)
    rw [Nat.mul_one,Nat.add_zero]
    obtain ⟨h₀,h₁⟩ := tableData b hb i hi
    exact written_word ha (sampleWritten h₀ h₁)
  · intro r hr
    have h := hr.1
    change r < 12 at h
    have hrow : headRow sample r < 3 := by change r/4 < 3; omega
    obtain ⟨hn,hw,hf⟩ := pieceData _ hrow
    rw [hn,hw,hf]
    change 0 < 2 ∧ 5*headRow sample r+5 ≤ 15
    omega
  · intro r hr p hp
    have h := hr.1
    change r < 12 at h
    have hrow : headRow sample r < 3 := by change r/4 < 3; omega
    rw [(pieceData _ hrow).1] at hp
    obtain ⟨h₀,h₁,h₂,h₃⟩ := workspaceData r h p hp
    exact ⟨written_word ha (sampleWritten h₀ h₁),fun _ => sampleWritten h₂ h₃⟩

private theorem sampleWords : ∀ p < 5,
    let z := sample.word (lseAddr sample 0 p)
    let l := sampleLse p
    let x := f32.ex false (sample.word (opAddr sample 0 p))
    (z = maskedWord ↔ l = none) ∧ (f32.ex false z).fin = l.isSome ∧
    (f32.ex false z).toRat = (l.getD 0 : ℚ) ∧
    x.fin = true ∧ x.toRat = (if p = 1 then -1 else 1) := by native_decide

/-- Row 0, column 0 has four finite, distinct LSEs and one masked piece.
Its contributing partials have magnitude 1. -/
theorem sample_numeric_inputs : NumericInputs sample 0 0 1 := by
  have hn : pieceCount sample (headRow sample 0) = 5 := by decide
  have logRange (p : Nat) (hp : p < 5) :
      0 ≤ ((f32.ex false (sample.word (lseAddr sample 0 p))).toRat : ℝ) ∧
      ((f32.ex false (sample.word (lseAddr sample 0 p))).toRat : ℝ) ≤ 3 := by
    have h : ∀ j < 5, (sampleLse j).getD 0 ≤ 3 := by decide
    rw [(sampleWords p hp).2.2.1, Rat.cast_natCast]
    exact ⟨by positivity, by exact_mod_cast h p hp⟩
  refine ⟨by norm_num, by omega, ?_, ?_, ?_⟩
  · intro p hp hm
    obtain ⟨mask, finite, _⟩ := sampleWords p (by omega)
    change (f32.ex false (sample.word (lseAddr sample 0 p))).fin = true
    rw [finite]
    cases h : sampleLse p with
    | none => exact (hm (mask.mpr h)).elim
    | some _ => rfl
  · intro p hp _ q hq _
    obtain ⟨plo, phi⟩ := logRange p (by omega)
    obtain ⟨qlo, qhi⟩ := logRange q (by omega)
    change |((f32.ex false (sample.word (lseAddr sample 0 p))).toRat : ℝ) -
      ((f32.ex false (sample.word (lseAddr sample 0 q))).toRat : ℝ)| ≤ 32
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro p hp _
    obtain ⟨_, _, _, hfin, hval⟩ := sampleWords p (by omega)
    change (f32.ex false (sample.word (opAddr sample 0 p))).fin = true ∧
      |((f32.ex false (sample.word (opAddr sample 0 p))).toRat : ℝ)| ≤ 1
    refine ⟨hfin, ?_⟩
    rw [hval]
    split <;> norm_num

private theorem sampleReference : exactMerge sample 0 0 = 11 / 15 := by
  let w (p : Nat) : ℝ := if sample.word (lseAddr sample 0 p) = maskedWord then 0
    else 2 ^ ((f32.ex false (sample.word (lseAddr sample 0 p))).toRat : ℝ)
  let x (p : Nat) : ℝ := (f32.ex false (sample.word (opAddr sample 0 p))).toRat
  change (∑ p ∈ Finset.range 5, w p * x p) / (∑ p ∈ Finset.range 5, w p * 1) = _
  have weights (p : Nat) (hp : p < 5) : w p = if sampleLse p = none then 0
      else (2 : ℝ) ^ (sampleLse p).getD 0 := by
    have h := sampleWords p hp
    simp only [w, h.1, h.2.2.1, Rat.cast_natCast, Real.rpow_natCast]
  have partials (p : Nat) (hp : p < 5) : x p = if p = 1 then -1 else 1 := by
    dsimp [x]
    rw [(sampleWords p hp).2.2.2.2]
    split <;> norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, mul_one]
  rw [weights 0 (by decide), weights 1 (by decide), weights 2 (by decide),
    weights 3 (by decide), weights 4 (by decide), partials 0 (by decide),
    partials 1 (by decide), partials 2 (by decide), partials 3 (by decide), partials 4 (by decide)]
  norm_num [sampleLse]

/-- The two-CTA sample has a complete admitted run. Every such run writes a
finite BF16 at row 0, column 0 within 0.003919 of the exact value 11/15. -/
theorem sample_bound :
    ∃ d, decodeKernelText text = .ok d ∧
      (∃ runs, (sample.prog d).Complete runs ∧ (sample.prog d).Runs runs ∧
        ∃ (E : Type) (X : Exec (ids (Thread sample) Nat Nat Loc) E),
          (sample.prog d).Executes runs X ∧ X.Admitted) ∧
      ∀ runs, (sample.prog d).Complete runs → (sample.prog d).Runs runs →
        ∀ (E : Type) (X : Exec (ids (Thread sample) Nat Nat Loc) E),
          (sample.prog d).Executes runs X → X.Admitted →
          ∃ ls w, let last := fun ev l => l ∈ ls ∧ X.Writes ev ∧ X.In ev l ∧
              ∀ other, X.Writes other → X.In other l → ¬ X.co ev other
            (List.range 2).mapM (fun j => sample.allocLoc 1 (outAddr sample 0 + j)) = some ls ∧
            (∃ ev, ¬ X.IsInit ev ∧ ∀ l ∈ ls, last ev l) ∧
            (∀ o, X.Returns last ls (.num o) ↔ o = w) ∧ (bf16.ex false w).fin = true ∧
            |((bf16.ex false w).toRat : ℝ) - 11 / 15| ≤ 3919 / 1000000 := by
  obtain ⟨d, hd, all⟩ := narrow_merge
  obtain ⟨_, complete, numeric⟩ := all sample sampleShape (sample_contract hd)
  refine ⟨d, hd, complete, ?_⟩
  intro runs completed ran E X executed admitted
  have hsplit : splitRow sample 0 := by unfold splitRow liveBatch; decide
  obtain ⟨ls, w, locs, _, written, read, finite, bound⟩ :=
    numeric runs completed ran E X executed admitted 0 hsplit 0 (by decide) 1 sample_numeric_inputs
  refine ⟨ls, w, by simpa using locs, written, read, finite, ?_⟩
  rw [← sampleReference]
  refine bound.trans ?_
  let γ : ℝ := (1 + 20 * (1 / 2^24))^5 - 1
  change ((1 + 2*γ/(1-γ)) * (1 + 1/2^24)^2 * (1 + 1/2^8) - 1) * max 1 (1/2^80) +
    ((1 + 1/2^8)/2^150 + 1/2^134) ≤ _
  rw [max_eq_left (by norm_num : (1 : ℝ)/2^80 ≤ 1)]
  norm_num [γ]

/-- **The kernel's claim** (`KernelClaim`): the PTX decodes, the contract admits a launch (the sample), and every launch
it admits at some host shape is safe and has a complete admitted execution. `narrow_merge` adds `NumericClaim`. -/
theorem claim : KernelClaim text fun ℓ d => ∃ sh, Contract ℓ d sh := by
  obtain ⟨d,hd,h⟩ := merge
  exact ⟨d,hd,⟨sample,sampleShape,sample_contract hd⟩,fun ℓ ⟨sh,hc⟩ => h ℓ sh hc⟩

#print axioms claim
#print axioms sample_contract
#print axioms sampleWords
#print axioms sample_numeric_inputs
#print axioms sampleReference
#print axioms sample_bound

end Lachesis.SealKV
