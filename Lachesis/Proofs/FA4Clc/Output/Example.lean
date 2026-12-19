import Proofs.FA4Clc.Output.Column
import Proofs.FA4Clc.Output.Mask
import Proofs.FA4Clc.Host
import Proofs.FA4.Output.HostWitness

/-! # Mask boundary, common-size evaluation and the input domain -/

namespace Lachesis.FA4Clc

open Front
open Lachesis.Float (bf16 f32)
open FA4 (Host arg mapRows seqQ)
open FA4.Out (val word16)
open FA4.Out (seqK scale charge input κ Values Precision logError)

variable {ℓ : KLaunch} {d : KDecoded} {i h b : Nat}

/-- The signed mask-distance premise has a one-row boundary. Compute
the fourth group of the first row with one key. The diagonal keeps
nothing on either side, but past the boundary the signed subtraction
wraps and the group mask is all ones. Only the length words and the
mask arithmetic enter this test. -/
theorem distance_edge :
    let test (q : Nat) :=
      let ℓ := grouped (Host.packed 1 q 1 1 1) 1 1
      let idx := ofInt 32 (keyBlocks ℓ 0 - 1)
      let m := Mask.limit AluOp.apply id true (seqQ ℓ) (seqK ℓ) 0 idx
      (kept ℓ 0, FA4.Out.Softmax.maskWord (Mask.distance AluOp.apply id true 3 m))
    test (2^31-127) = (0,0) ∧ test (2^31-126) = (0,0xffffffff) := by decide

set_option maxRecDepth 4096 in
/-- The scaled budget alone cannot control the unscaled QK accumulator.
Take 128 entries of 2⁶⁴ for Q and K and use the least normal positive
f32 scale. The charge is 512, within budget, but the very first group
of 16 products returns positive infinity on the measured path. -/
theorem unscaled_overflow :
    let a : { xs : List Nat // xs.length = 16 } := ⟨List.replicate 16 0x5f80,by simp⟩
    let x := charge (val bf16 0x5f80) (1/2^126)
    (bf16.ex false 0x5f80).fin ∧ (f32.ex false 0x00800000).pos ∧
      val f32 0x00800000 * max (1/2^126) (128*x*x) = 512 ∧
      Numerics.dot ⟨.tc,bf16,bf16,f32,f32,16,Env.b300,none,false⟩ Numerics.blackwell [] [] a a 0 =
        some 0x7f800000 ∧ (f32.ex false 0x7f800000).fin = false := by
  refine ⟨rfl,rfl,?_,by decide +kernel,rfl⟩
  norm_num [charge,val,Float.Ex.toRat,
    show bf16.ex false 0x5f80 = .num false 128 1 57 from rfl,
    show f32.ex false 0x00800000 = .num false 8388608 1 (-149) from rfl]

/-- At scale 1/√128, changing to base two gives a number within half
the f32 spacing of the word used below. The reference uses the word
itself. -/
theorem usual_scale :
    let c := val f32 0x3e0293ee
    c = 8557550/2^26 ∧ c ≤ 0.12757 ∧
      |c - 1/(Real.sqrt 128 * Real.log 2)| < 1/2^27 := by
  have he : val f32 0x3e0293ee = 8557550/2^26 := by
    norm_num [val,Float.Ex.toRat,show f32.ex false 0x3e0293ee = .num false 8557550 1 (-26) from rfl]
  have l : 11.31370849 < Real.sqrt 128 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have u : Real.sqrt 128 < 11.31370850 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have ls : 0 < Real.sqrt 128 := lt_trans (by norm_num) l
  have ll : 0 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have p := mul_pos ls ll
  have lo := mul_lt_mul_of_pos l Real.log_two_gt_d9 (by norm_num) ll
  have hi := mul_lt_mul_of_pos u Real.log_two_lt_d9 ls (by norm_num)
  have a : (8557550:ℝ)/2^26 - 1/2^27 < 1/(Real.sqrt 128 * Real.log 2) :=
    (lt_div_iff₀ p).mpr (by linarith only [hi])
  have b : 1/(Real.sqrt 128 * Real.log 2) < (8557550:ℝ)/2^26 + 1/2^27 :=
    (div_lt_iff₀ p).mpr (by linarith only [lo])
  dsimp only
  rw [he]
  exact ⟨rfl,by norm_num,abs_lt.mpr ⟨by linarith only [b],by linarith only [a]⟩⟩

/-- With entries of magnitude at most one and the scale rounded up, FA4's
uniform bound (`FA4.Out.κ_le`) gives the budget. -/
private theorem unit_budget (hc : scale ℓ ≤ 0.12757)
    (hq : ∀ k < 128, |input bf16 ℓ d 5 i k h b| ≤ 1)
    (hk : ∀ j < kept ℓ i, ∀ k < 128, |input bf16 ℓ d 6 j k h b| ≤ 1) :
    κ bf16 (1/2^126) ℓ d (kept ℓ i) i h b ≤ 16.33 := by
  have hm : (2:ℝ) ^ (1 - (bf16.exponentBias : ℤ)) = 1/2^126 := by change (2:ℝ)^(-126:ℤ) = _; norm_num
  refine (FA4.Out.κ_le hc (by norm_num) hq hk).trans ?_
  rw [hm]
  norm_num

/-- The decoded parameter for the conventional scale 1/√128 is about
0.12751743 after the change of base. This calculation uses an upper
bound on the actual parameter, including its rounding. -/
theorem common_size (hs : TileShape ℓ d) (hi : i < FA4.seqQ ℓ)
    (hn : seqK ℓ = 8192) (hc : scale ℓ ≤ 0.12757)
    (hq : ∀ k < 128, |input bf16 ℓ d 5 i k h b| ≤ 1)
    (hk : ∀ j < kept ℓ i, ∀ k < 128, |input bf16 ℓ d 6 j k h b| ≤ 1) :
    visits ℓ i ≤ 64 ∧ κ bf16 (1/2^126) ℓ d (kept ℓ i) i h b ≤ 16.33 ∧
    (∀ A M : ℝ, 0 ≤ A → 0 ≤ M → Precision.bfloat.error (visits ℓ i) (κ bf16 (1/2^126) ℓ d (kept ℓ i) i h b) A M ≤
      0.00941*A + 0.000039*M + 1/2^134) ∧
    logError (visits ℓ i) (κ bf16 (1/2^126) ℓ d (kept ℓ i) i h b) ≤ 0.00031 := by
  have hB : visits ℓ i ≤ 64 := by
    have hq' : 256*(i/256) < seqQ ℓ := by omega
    rw [visits,hs.count hq',hn]
    omega
  have hu := unit_budget hc hq hk
  have hb : (visits ℓ i:ℝ) ≤ 64 := by exact_mod_cast hB
  refine ⟨hB,hu,?_,by unfold logError; linarith only [hb,hu]⟩
  intro A M ha hm
  change ((9:ℝ)/2^10 + ((visits ℓ i:ℝ)+κ bf16 (1/2^126) ℓ d (kept ℓ i) i h b)/2^17)*A +
    (5/8)*(visits ℓ i:ℝ)/2^20*M + 1/2^134 ≤ _
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hu,hb]) ha)
    (mul_le_mul_of_nonneg_right (by linarith only [hb]) hm)) (by norm_num)

/-- A positive-scale launch with nonzero data and an in-budget row at
every index. The same construction works on either side of the diagonal,
including when the signed number of key blocks is nonpositive or the
logical key count is zero. The latter uses one physical row for K and V. -/
theorem nonzero_inputs (hd : decodeKernelText text = .ok d) {sq sk nh nb : Nat}
    (rows : 0 < sq ∧ sq < 2^31) (keys : sk ≤ 2^20)
    (dist : sq + 128 ≤ sk + 2^31) (heads' : 0 < nh ∧ nh ≤ 65535)
    (batches' : 0 < nb ∧ nb ≤ 65535) (count : ((sq+255)/256)*nh*nb < 2^31) :
    ∃ x : Host, x.Range ∧ sk ≤ x.sk ∧ (∀ A ∈ x.allocs, ∀ j < A.size, A.init j = some 0x3f) ∧
      let ℓ := grouped x 1 sk
      seqQ ℓ = sq ∧ seqK ℓ = sk ∧ heads ℓ = nh ∧ batches ℓ = nb ∧
      Contract ℓ d ∧ Shape ℓ d ∧ Values bf16 ℓ d ∧ scale ℓ = 8557550 / 2^26 ∧
      (∀ a ∈ [5,6,7], ∀ r < mapRows sq sk a, ∀ e < 128, ∀ h < nh, ∀ b < nb,
        input bf16 ℓ d a r e h b = 191 / 256) ∧
      ∀ i < sq, ∀ h < nh, ∀ b < nb, κ bf16 (1/2^126) ℓ d (kept ℓ i) i h b ≤ 16.33 := by
  obtain ⟨x,_,nq,nk,hh,hb,sc,hx,A,alloc,data⟩ :=
    (FA4.Out.host_sizes 1 sq (max sk 1) nh nb 0x3e0293ee (fun _ => 0x3f)).2
      ⟨by decide,rows,by omega,heads'.1,batches'.1,count⟩
  subst sq nh nb
  have hn : sk ≤ x.sk := by omega
  let ℓ := grouped x 1 sk
  have hc := grouped_contract (w:=1) hd hx hn heads'.2 batches'.2 (by decide)
    (by have := hx.rows_fit; omega)
  have hs := grouped_shape hd hx 1 hn dist
  have dims := (grouped_grid hx 1 sk).2
  have hq : seqQ ℓ = x.sq := hx.seqQ_eq
  have hk : seqK ℓ = sk := grouped_keys hx 1 hn
  have hv : arg ℓ 9 0 4 = 0x3e0293ee := x.scale_eq.trans (congrArg Fin.val sc)
  have hscale : scale ℓ = 8557550 / 2^26 := by
    rw [scale,hv]; exact usual_scale.1
  have fill : ∀ C ∈ ℓ.allocs, ∀ j < C.size, C.init j = some 0x3f := by
    intro C hC
    obtain rfl := List.mem_singleton.mp (alloc ▸ (show C ∈ x.allocs from hC) : C ∈ [A])
    exact data
  have bits (a) (ha : a ∈ [5,6,7]) r (hr : r < mapRows x.sq x.sk a)
      e (he : e < 128) h (hh : h < x.nh) b (hb : b < x.nb) :
      word16 ℓ d a [e,r,h,b] = 0x3f3f := by
    exact FA4.Out.constant_word (x:=x) hs.toMapped hc.toForward
      (fun _ => grouped_map hd) fill a ha r hr e he h hh b hb
  have v : val bf16 0x3f3f = 191 / 256 := by
    norm_num [val,Float.Ex.toRat,show bf16.ex false 0x3f3f = .num false 191 1 (-8) from rfl]
  have logical (a) (ha : a ∈ [5,6,7]) r (hr : r < mapRows x.sq sk a)
      e (he : e < 128) h (hh : h < x.nh) b (hb : b < x.nb) :
      input bf16 ℓ d a r e h b = 191 / 256 := by
    have hp : r < mapRows x.sq x.sk a := hr.trans_le (by unfold mapRows; split <;> first | exact hn | exact le_rfl)
    rw [input,bits a ha r hp e he h hh b hb,v]
  have value (a) (ha : a ∈ [5,6,7]) xs :
      (bf16.ex false (word16 ℓ d a xs)).fin = true ∧ |val bf16 (word16 ℓ d a xs)| ≤ 1 := by
    refine FA4.Out.host_word (x:=x) (i:=a)
      (P:=fun u => (bf16.ex false u).fin = true ∧ |val bf16 u| ≤ 1)
      (grouped_map hd (List.mem_append_left [8] ha)) ?_ ?_ xs
    · exact ⟨rfl,by norm_num [val,Float.Ex.toRat,show bf16.ex false 0 = .num false 0 1 (-133) from rfl]⟩
    intro r hr e he h hh b hb
    rw [bits a ha r hr e he h hh b hb,v]
    exact ⟨rfl,by norm_num⟩
  refine ⟨x,hx,hn,fill,hq,hk,dims,rfl,hc,hs,⟨?_,fun a ha xs => (value a ha xs).1,
    fun a ha xs => (value a (List.mem_append_left [7] ha) xs).2.trans (by norm_num),
    fun xs => (value 7 (by decide) xs).2.trans (by norm_num)⟩,hscale,logical,?_⟩
  · rw [hv]; decide
  intro i _ h _ b _
  exact unit_budget (by rw [scale,hv]; exact usual_scale.2.1) (fun k _ => (value 5 (by decide) _).2)
    (fun j _ k _ => (value 6 (by decide) _).2)

#print axioms distance_edge
#print axioms unscaled_overflow
#print axioms usual_scale
#print axioms common_size
#print axioms nonzero_inputs

end Lachesis.FA4Clc
