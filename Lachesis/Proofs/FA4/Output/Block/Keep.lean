import Proofs.FA4.Output.Block.Reference
import Proofs.FA4.Output.InputLayout
import Proofs.FA4.Output.SampleRow
import Proofs.FA4.Output.Invariants
import Proofs.FA4.Output.Realize

/-!
# A saved reference strictly below a computed score

Use the sample's 128 physical K rows and any larger active key count.
The additional K rows read zero by tensor clipping. They are visited
first, so the final block starts from zero. Its scores are close to two,
too small to advance the reference at unit scale.
-/

namespace Lachesis.FA4.Out.Sample

open Lachesis.Front
open Lachesis.Float (f16 f32)
open Lachesis.FA4.Matrix (Block)

variable {d : KDecoded} {sk : Nat}

private theorem eighth : val f16 0x3000 = 1/8 := by
  norm_num [val,Float.Ex.toRat,show f16.ex false 0x3000 = .num false 1024 1 (-13) from rfl]

set_option maxRecDepth 8192 in
private theorem inputs_at (hd : decodeKernelText text = .ok d) (sk j : Nat) :
    score f16 (launch 1 sk 0x3f800000 (fun _ => 0x3000)) d 0 j 0 0 = (if j < 128 then 2 else 0) ∧
    size f16 0 (launch 1 sk 0x3f800000 (fun _ => 0x3000)) d 0 j 0 0 = (if j < 128 then 2 else 0) := by
  let ℓ := launch 1 sk 0x3f800000 (fun _ => 0x3000)
  have hw (k : Nat) (h : k < 128) :
      input f16 ℓ d 5 0 k 0 0 = 1/8 ∧ input f16 ℓ d 6 j k 0 0 = if j < 128 then 1/8 else 0 := by
    obtain ⟨hq,hk⟩ := row_zero hd sk 0x3f800000 (data := fun _ => 0x3000)
      (fun _ => by decide) j k h
    dsimp only [ℓ,input]
    rw [hq,hk,eighth]
    refine ⟨rfl,?_⟩
    split
    · exact eighth
    · norm_num [val,Float.Ex.toRat,show f16.ex false 0 = .num false 0 1 (-24) from rfl]
  rw [size_half]
  unfold score
  have hq' k hk := (hw k (Finset.mem_range.mp hk)).1
  have hk' k hk := (hw k (Finset.mem_range.mp hk)).2
  change (∑ k ∈ Finset.range 128, input f16 ℓ d 5 0 k 0 0 * input f16 ℓ d 6 j k 0 0) = _ ∧
    (∑ k ∈ Finset.range 128, charge (input f16 ℓ d 5 0 k 0 0) (1/2^14) *
      charge (input f16 ℓ d 6 j k 0 0) (1/2^14)) = _
  rw [Finset.sum_congr rfl (fun k h => congrArg₂ (· * ·) (hq' k h) (hk' k h)),
    Finset.sum_congr rfl (fun k h =>
      congrArg₂ (· * ·) (congrArg (charge · _) (hq' k h)) (congrArg (charge · _) (hk' k h)))]
  split_ifs <;> norm_num [charge,max_def]

private theorem last_block {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)}
    {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
    {c : Nat} {t : Thread ℓ} {x : ThreadTape d runs t} {rows : List Cut.Row} {s : Row}
    {b : Block ℓ c} (h : Invariant b f G x s) (H : History d f G) (hv : TileInputs ℓ d)
    (hp : Cut.Page (Cut.inspectAll (Cut.census d.body.toArray)) f x rows)
    (ht : work ℓ c b.tile = 0) (hi : 256*query ℓ 0 + 128*b.g + t.2.val%128 = 0)
    (hz : b.z+1 = keys ℓ) (hn : 128 < seqK ℓ) (hc : scale ℓ = 1)
    (hs : score f16 ℓ d 0 0 (head ℓ 0) (batch ℓ 0) = 2)
    (hk : ∀ j, size f16 0 ℓ d 0 j (head ℓ 0) (batch ℓ 0) = if j < 128 then 2 else 0) :
    val f32 s.m = 0 ∧ 1 < val f32 (s.S 0) := by
  have hκ j (_ : j < seqK ℓ) : scale ℓ*size f16 0 ℓ d 0 j (head ℓ 0) (batch ℓ 0) ≤ 2 := by
    rw [hc,hk]; split <;> norm_num
  have he := hv.scaled_score ht hi hκ (h.scores.dot 0 (by decide)).1 (by omega)
  rw [show 128*(keys ℓ-1-b.z)+0 = 0 by omega,hc,hs,one_mul,one_mul] at he
  refine ⟨?_,by linarith only [(abs_le.mp he.2).1]⟩
  have hn' : b.z ≠ 0 := by have := hv.counts.2.2; omega
  obtain ⟨a,ha,s',rfl,h'⟩ := h.previous H hv hp hn'
  obtain ⟨-,b',ht',hg',hz',k,-,-,hw⟩ := h'.maximum H hv hp
  have h₀ := (hv.score_error hw).1
  have hb : 128 ≤ 128*(keys ℓ-1-b'.z)+k := by omega
  rw [ht',hg',show work ℓ c a.tile = 0 from ht,show 256*query ℓ 0 + 128*a.g + t.2.val%128 = 0 from hi,
    hk,ite_eq_right hb.not_gt] at h₀
  obtain ⟨-,move,-,hr,-⟩ := h.centered H hv hp ht hi (by norm_num : (2:ℝ) ≤ 2^10) hκ
  rw [ite_eq_right hn',(h'.next ha h H hp).1,abs_nonpos_iff.mp h₀,hc,one_mul,mul_zero,sub_zero] at move
  rw [hc,one_mul] at hr
  exact (move.resolve_right (fun m => by linarith only [m.1,(abs_le.mp hr).2])).1

set_option maxRecDepth 8192 in
theorem kept_below_peak (hd : decodeKernelText text = .ok d) (hk : 128 < sk ∧ sk ≤ 2^20) :
    let ℓ := launch 1 sk 0x3f800000 (fun _ => 0x3000)
    Contract ℓ d ∧ TileInputs ℓ d ∧ seqQ ℓ < 2^31 ∧ seqK ℓ = sk ∧
    (∀ j < seqK ℓ, scale ℓ*size f16 0 ℓ d 0 j 0 0 ≤ 2) ∧
    (Exist.PlacedMaps (ℓ.prog d) → ∃ runs, (ℓ.prog d).Complete runs ∧ (ℓ.prog d).Runs runs ∧
      ∃ (E : Type) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (f : Profile ℓ runs)
          (t : Thread ℓ) (x : ThreadTape d runs t) (b : Block ℓ t.1) (s : Row),
        History d f G ∧ Invariant b f G x s ∧ work ℓ t.1 b.tile = 0 ∧ t.2.val = 0 ∧
          b.z+1 = keys ℓ ∧ val f32 s.m = 0 ∧ 1 < val f32 (s.S 0)) := by
  intro ℓ
  have hc : Contract ℓ d := contract hd (by decide) (by omega) (by decide)
  have hv : TileInputs ℓ d := values hd (by omega) (by decide) rfl (fun _ =>
    ⟨by decide,rfl,by rw [eighth]; norm_num⟩)
  have hs : scale ℓ = 1 := by
    rw [scale,show arg ℓ 9 0 4 = 0x3f800000 by norm_num [ℓ,launch,arg,List.getD]]
    exact Float.f32_one
  have hn : seqK ℓ = sk := by norm_num [seqK,ℓ,launch,arg,List.getD]; omega
  have ht : 0 < tiles ℓ := by norm_num [tiles,ℓ,launch,arg,List.getD]
  refine ⟨hc,hv,by norm_num [seqQ,ℓ,launch,arg,List.getD],hn,?_,fun maps => ?_⟩
  · intro j _
    rw [hs,(inputs_at hd sk j).2]; split <;> norm_num
  obtain ⟨runs,hcpl,hr,E,G,he,ha⟩ := Proof.realizable hd hc maps
  obtain ⟨f,H,rows⟩ := invariants hd hc hv hr hcpl he ha
  obtain ⟨t,x,_,p,ht,hrw,hp,hpass,hg,s,inv⟩ := rows 0 ht 0 (by decide)
  let z : Fin (keys ℓ) := ⟨keys ℓ-1,by have := hv.counts.1; omega⟩
  let b : Block ℓ t.1 := ⟨p,z,0/128,hpass,z.isLt,hg⟩
  have hz : b.z+1 = keys ℓ := Nat.sub_add_cancel hv.counts.1
  refine ⟨runs,hcpl,hr,E,G,f,t,x,b,s z,H,inv z,ht,hrw,hz,?_⟩
  refine last_block (inv z) H hv hp ht (by simp [hrw,query]) hz (by omega) hs ?_ ?_
  · simpa [head,batch] using (inputs_at hd sk 0).1
  · intro j; simpa [head,batch] using (inputs_at hd sk j).2

#print axioms kept_below_peak

end Lachesis.FA4.Out.Sample
