import Proofs.FA4.Output.Guard
import Proofs.FA4.Output.Sample
import Proofs.FA4.Output.Realize
import Proofs.FA4.Statement

/-!
# A qualifying row whose LSE is never stored

The host comment on Contract.rows mentions the signed range of seqQ.
The field itself constrains only the number of query blocks. With one
block, seqQ = 0xffffffff, two keys and all data zero, the specified LSE
of the first row is log 2. Its four initialized bytes stay zero. This
witness uses a complete admitted execution of the decoded program.
-/

namespace Lachesis.FA4.Out.Sample

open Lachesis.Front
open Lachesis.Float (f16 f32)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def skipped : KLaunch := launch 0xffffffff 2 0x3f800000 (fun _ => 0)

private def first : List Loc := (List.range 4).map fun j => .heap 0 (2^24 + j)

variable {d : KDecoded} {E : Type} {X : Exec (ids (Thread skipped) Nat Nat Loc) E}

private theorem admitted_values (hd : decodeKernelText text = .ok d) :
    TileInputs skipped d := by
  refine values hd (by decide) (by decide) rfl (fun i => ?_)
  norm_num [val, show f16.ex false 0 = .num false 0 1 (-24) from rfl, Float.Ex.toRat, Float.Ex.fin]

private theorem complete (hd : decodeKernelText text = .ok d) (hc : Contract skipped d) :
    realizable hd hc := Proof.realizable hd hc

private theorem initial {runs : Thread skipped → List (StepOut Loc)}
    (hd : decodeKernelText text = .ok d) (hc : Contract skipped d)
    (hr : (skipped.prog d).Runs runs) (he : (skipped.prog d).Executes runs X) (ha : X.Admitted) :
    ∀ e l, l ∈ first → X.Writes e → X.In e l → X.wv e = .num 0 := by
  obtain ⟨f,book⟩ := Cut.paths (Cut.checked hd) hd hc hr (warp_inputs hd hc hr he ha)
  intro e l hl hw hin
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  replace hj := List.mem_range.mp hj
  have hm : Output.Writes skipped d (.lse 0 0) (2^25+j) :=
    ⟨by decide,by decide,by decide,j,hj,rfl⟩
  have hloc : skipped.allocLoc 1 (2^25+j) = some (.heap 0 (2^24+j)) := by
    unfold skipped
    rw [loc (Nat.mod_one _) (by omega) (by omega),show 2^25+j-2^24 = 2^24+j by omega]
  rw [skipped_init book he rfl rfl hm hloc hw hin]
  exact zero_init _ _ _ _ _ (by omega)

private theorem ends (h : ∀ e l, l ∈ first → X.Writes e → X.In e l → X.wv e = .num 0) :
    Ends X first 0 := by
  refine .inr ⟨⟨0,rfl,Nat.two_pow_pos _⟩,?_⟩
  rintro e l ⟨hl,hw,hin,_⟩
  rw [h e l hl hw hin]
  refine ⟨rfl,?_⟩
  intro i j x _ _ hx
  simpa [Val.part,bits] using hx

/-- Every key meets the repaired charge premise at zero. -/
theorem reference (hd : decodeKernelText text = .ok d) (r a b : Nat) :
    (∀ j, scale skipped * size f16 0 skipped d r j a b = 0) ∧
    attnL f16 skipped d (seqK skipped) r a b = Real.log 2 := by
  have hq (k : Nat) : input f16 skipped d 5 r k a b = 0 := by
    have h : word16 skipped d 5 [k,r,a,b] = 0 := by
      rcases word (sq := 0xffffffff) (sk := 2) (c := 0x3f800000) (data := fun _ => 0)
        (i := 5) hd (by simp) (fun _ => by decide) [k,r,a,b] with hw|⟨_,hw⟩ <;> exact hw
    rw [input,h]
    norm_num [val,show f16.ex false 0 = .num false 0 1 (-24) from rfl,Float.Ex.toRat]
  constructor
  · simp [size,hq,charge]
  · simp [attnL,weight,score,hq,show seqK skipped = 2 from rfl]

private theorem fails (hd : decodeKernelText text = .ok d) (hz : Ends X first 0) :
    ¬LBound skipped d X := by
  intro hl
  have hr := reference hd (256 * query skipped 0 + 0) (head skipped 0) (batch skipped 0)
  have he := ((hl 0 (by decide) 0 (by decide) first (by decide) rfl).2 0 (by decide) hz 0
    (by norm_num) (fun j _ => (hr.1 j).le)).2
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [Real.log_inv] at hlog
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hv : val f32 0 = 0 := by
    norm_num [val,show f32.ex false 0 = .num false 0 1 (-149) from rfl,Float.Ex.toRat]
  rw [hv,hr.2,zero_sub,abs_neg,abs_of_pos hp,logError,show keys skipped = 1 from rfl] at he
  norm_num at he hlog
  linarith

/-- On a decoded launch satisfying both input predicates, where the kernel's tile copies read the maps the launch
places (`Exist.PlacedMaps`), complete admitted runs exist and every such execution violates the LSE estimate at κ = 0. -/
theorem guard_witness :
    ∃ d, ∃ hd : decodeKernelText text = .ok d, ∃ hc : Contract skipped d, ∃ hv : TileInputs skipped d,
      realizable hd hc ∧ (Exist.PlacedMaps (skipped.prog d) → ¬output hd hc hv) := by
  have decoded (x : Except String KDecoded) (h : x.toOption.isSome) : ∃ d, x = .ok d := by
    cases x with
    | error => cases h
    | ok d => exact ⟨d,rfl⟩
  obtain ⟨d,hd⟩ := decoded _ decodes
  have hc : Contract skipped d := contract hd (by decide) (by decide) (by decide)
  have hv := admitted_values hd
  have h := complete hd hc
  refine ⟨d,hd,hc,hv,h,fun maps => ?_⟩
  obtain ⟨rs,hcpl,hr,E,X,he,ha⟩ := h maps
  intro ho
  exact fails hd (ends (initial hd hc hr he ha)) (ho rs hr hcpl E X he ha).2

#print axioms reference
#print axioms guard_witness

end Lachesis.FA4.Out.Sample
