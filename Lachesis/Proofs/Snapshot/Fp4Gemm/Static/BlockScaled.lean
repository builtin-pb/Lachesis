import Proofs.Kit.Value.Dot
import Proofs.Kit.Launch
import Proofs.Snapshot.Shared.Decode.Parse
import Mathlib.Algebra.BigOperators.Intervals

/-! # The error of block-scaled MMAs on 4-bit numbers

`tcgen05.mma` with `.kind::mxf4nvf4` and `.ue4m3` scale factors adds 64 products to a running sum in single precision: the
exact sum of each 16, times the block's two scales, is one term; the four terms and the running sum are cut to 35 bits below
the largest place among them, summed exactly, and rounded toward zero (D15). `link_error` bounds one such step and `Running`
a chain of them: after `q` steps the sum is finite and within `q · 9 · 2⁻²⁶` of the terms' whole size of the exact one, a
subnormal scale counting as the smallest normal (`bulk`), whose place it has in the window. -/
namespace Lachesis.Numerics
open Lachesis.Float (Fmt Term Scale e2m1 e4m3 f32)
open Finset (range)

/-- The path's parameters. -/
def gst : Arch := { F := 35, chunk := 32, floor := fun _ => -139, group := some 16 }
def scaledKey : Key := { instr := .tc, a := e2m1, b := e2m1, d := f32, k := 64, arch := 103, scale := some (.ue4m3, 16) }

/-- The term a 4-bit element encodes. -/
def item (w : Nat) : Term := (e2m1.decode w).getD ⟨0,0,0⟩
def gain (u : Nat) : Term := (Scale.ue4m3.decode u).getD ⟨0,0,0⟩

theorem item_some : ∀ w < 16, e2m1.decode w = some (item w) ∧ (item w).frac = 1 ∧ 0 ≤ (item w).exp ∧ (item w).exp ≤ 2 ∧ ((item w).sig ≠ 0 → 1 ≤ (item w).sig.natAbs) ∧ (item w).sig.natAbs ≤ 3 := by
  decide +kernel
theorem gain_some : ∀ u < 128, u ≠ 127 → e4m3.decode u = some (gain u) ∧ (gain u).frac = 3 ∧ -6 ≤ (gain u).exp ∧ (gain u).exp ≤ 8 ∧
    0 ≤ (gain u).sig ∧ (gain u).sig ≤ 15 ∧ ((gain u).exp ≠ -6 → 8 ≤ (gain u).sig) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunked (p : Nat → Term) : ((List.range 64).map p).toChunks 16 = (List.range 4).map fun j => (List.range 16).map fun i => p (16*j+i) := by by_reduction
theorem four {α : Type} (p : Nat → α) : ((List.range 4).map p).toChunks 4 = [(List.range 4).map p] := by rfl

theorem unfolded {a b u v : Nat → Nat} {c : Nat} (ha : ∀ i < 64, a i < 16) (hb : ∀ i < 64, b i < 16) (hu : ∀ j < 4, u j % 128 ≠ 127) (hv : ∀ j < 4, v j % 128 ≠ 127) :
    let p := fun i => (item (a i)).mul (item (b i))
    let σ := fun j => (gain (u j % 128)).mul (gain (v j % 128))
    let grp := fun j => (List.range 16).map fun i => p (16*j+i)
    let g := fun j => (⟨(exact (grp j)).1 * (σ j).sig,(σ j).exp,(σ j).frac + (-(exact (grp j)).2).toNat⟩ : Term)
    let on := fun j => (grp j).any (·.sig != 0) && (σ j).sig != 0
    dot scaledKey gst ((List.range 4).map u) ((List.range 4).map v) ⟨(List.range 64).map a,operand_length⟩ ⟨(List.range 64).map b,operand_length⟩ c =
      addChunk f32 false 35 (((((List.range 4).map fun j => (g j,on j)).filter (·.2)).map (·.1.exp)).foldl max (-139)) c ((List.range 4).map g) := by
  intro p σ grp g on
  have products : (((List.range 64).map a).zip ((List.range 64).map b)).mapM (fun x =>
      (e2m1.decode x.1).bind fun y => (e2m1.decode x.2).bind fun z => some (y.mul z)) = some ((List.range 64).map p) := by
    rw [List.zip_map',List.mapM_map]
    refine Front.mapM_some fun i hi => ?_
    have hi := List.mem_range.mp hi
    simp [(item_some _ (ha i hi)).1,(item_some _ (hb i hi)).1,p]
  have scales : (((List.range 4).map u).zip ((List.range 4).map v)).mapM (fun x =>
      (Scale.ue4m3.decode x.1).bind fun y => (Scale.ue4m3.decode x.2).bind fun z => some (y.mul z)) = some ((List.range 4).map σ) := by
    rw [List.zip_map',List.mapM_map]
    refine Front.mapM_some fun i hi => ?_
    have hi := List.mem_range.mp hi
    simp [Scale.decode,(gain_some _ (Nat.mod_lt _ (by decide)) (hu i hi)).1,(gain_some _ (Nat.mod_lt _ (by decide)) (hv i hi)).1,σ]
  have ka : scaledKey.a.decode = e2m1.decode := rfl
  have kb : scaledKey.b.decode = e2m1.decode := rfl
  unfold dot
  simp only [ka,kb,Option.bind_eq_bind,Option.pure_def,products,Option.bind_some,Key.terms,show scaledKey.scale = some (.ue4m3,16) from rfl,
    show gst.group = some 16 from rfl,scales,chunked]
  have terms : ((List.range 4).map fun j => (List.range 16).map fun i => p (16*j+i)).zipIdx.mapM (fun x =>
      ((List.range 4).map σ)[x.2 * 16 / 16]?.bind fun s => some ((⟨(exact x.1).1 * s.sig,s.exp,s.frac + (-(exact x.1).2).toNat⟩ : Term),
        x.1.any (·.sig != 0) && s.sig != 0)) = some ((List.range 4).map fun j => (g j,on j)) := by
    rw [show ((List.range 4).map fun j => (List.range 16).map fun i => p (16*j+i)).zipIdx = (List.range 4).map fun j => (grp j,j) from rfl,List.mapM_map]
    refine Front.mapM_some fun j hj => ?_
    have hj := List.mem_range.mp hj
    simp only [Function.comp_def,Nat.mul_div_cancel _ (show 0 < 16 by decide),List.getElem?_map,List.getElem?_range hj,Option.map_some,Option.bind_some,g,on]
  rw [terms]
  simp only [Option.bind_some,show 8 * gst.chunk / scaledKey.a.bits / (some 16).getD 1 = 4 from rfl,four,List.foldlM_cons,List.foldlM_nil,List.map_map,Function.comp_def]
  exact bind_pure _

/-! ## In real numbers -/

noncomputable def real (t : Term) : ℝ := (t.sig : ℝ) * 2 ^ (t.exp - t.frac : ℤ)

theorem real_mul (s t : Term) : real (s.mul t) = real s * real t := by
  unfold real Term.mul
  rw [Int.cast_mul,Nat.cast_add,show s.exp + t.exp - ((s.frac : ℤ) + t.frac) = (s.exp - s.frac) + (t.exp - t.frac) by omega,zpow_add₀ two_ne_zero]
  ring

theorem least (ts : List Term) (q₀ : ℤ) : let q := ts.foldl (fun q t => min q (t.exp - (t.frac : ℤ))) q₀
    q ≤ q₀ ∧ (∀ t ∈ ts, q ≤ t.exp - t.frac) ∧ ∀ m : ℤ, m ≤ q₀ → (∀ t ∈ ts, m ≤ t.exp - t.frac) → m ≤ q := by
  induction ts generalizing q₀ with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨a,b,c⟩ := ih (min q₀ (t.exp - t.frac))
    refine ⟨a.trans (min_le_left ..),?_,fun m h all => c m (le_min h (all t (.head _))) fun u hu => all u (.tail _ hu)⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact a.trans (min_le_right ..)
    · exact b u hu

theorem summed (q : ℤ) (ts : List Term) (s₀ : ℤ) (low : ∀ t ∈ ts, q ≤ t.exp - t.frac) :
    ((ts.foldl (fun s t => s + t.sig * 2 ^ (t.exp - (t.frac : ℤ) - q).toNat) s₀ : ℤ) : ℝ) * 2 ^ q = s₀ * 2 ^ q + (ts.map real).sum := by
  induction ts generalizing s₀ with
  | nil => simp
  | cons t ts ih =>
    rw [List.foldl_cons,ih _ fun u hu => low u (.tail _ hu),List.map_cons,List.sum_cons]
    have h := low t (.head _)
    have : (2:ℝ) ^ (t.exp - (t.frac : ℤ) - q).toNat * 2 ^ q = 2 ^ (t.exp - t.frac : ℤ) := by
      rw [← zpow_natCast,Int.toNat_of_nonneg (by omega),← zpow_add₀ two_ne_zero]; congr 1; omega
    push_cast
    unfold real
    rw [← this]; ring

/-- The exact sum is one, at a place no lower than its terms'. -/
theorem exact_real (ts : List Term) : ((exact ts).1 : ℝ) * 2 ^ (exact ts).2 = (ts.map real).sum ∧ (exact ts).2 ≤ 0 ∧
    ∀ m : ℤ, m ≤ 0 → (∀ t ∈ ts, m ≤ t.exp - t.frac) → m ≤ (exact ts).2 := by
  obtain ⟨a,b,c⟩ := least ts 0
  exact ⟨(summed _ ts 0 b).trans (by simp),a,c⟩

theorem active (ts : List Term) (h : (exact ts).1 ≠ 0) : ts.any (·.sig != 0) = true := by
  by_contra no
  have zero : ∀ t ∈ ts, t.sig = 0 := by simpa using no
  have : ((exact ts).1 : ℝ) * 2 ^ (exact ts).2 = 0 := by
    rw [(exact_real ts).1]; exact List.sum_eq_zero fun x hx => by
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx; simp [real,zero t ht]
  rcases mul_eq_zero.mp this with e | e
  · exact h (by exact_mod_cast e)
  · exact absurd e (by positivity)

/-- What a 4-bit number and a scale factor's byte stand for. -/
noncomputable def number (w : Nat) : ℝ := real (item w)
noncomputable def scale (u : Nat) : ℝ := real (gain (u % 128))
/-- A scale's size: a subnormal one counts as the smallest normal, whose place it has in the window. -/
noncomputable def bulk (u : Nat) : ℝ := if scale u = 0 then 0 else max (scale u) (1/2^6)

theorem number_big {w : Nat} (hw : w < 16) (h : (item w).sig ≠ 0) : 1/2 ≤ |number w| := by
  obtain ⟨_,f,e0,_,one,_⟩ := item_some w hw
  unfold number real
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2 ^ ((item w).exp - (item w).frac : ℤ)),f]
  have a : (1:ℝ) ≤ |((item w).sig : ℝ)| := by rw [← Int.cast_abs,Int.abs_eq_natAbs]; exact_mod_cast one h
  have b : (2:ℝ) ^ (-1:ℤ) ≤ 2 ^ ((item w).exp - ((1:Nat):ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
  calc (1/2:ℝ) = 1 * 2 ^ (-1:ℤ) := by norm_num
    _ ≤ _ := mul_le_mul a b (by positivity) (by positivity)

theorem bulk_nonneg (u : Nat) : 0 ≤ bulk u := by unfold bulk; split_ifs <;> positivity

theorem scale_facts {u : Nat} (hu : u % 128 ≠ 127) : 0 ≤ scale u ∧ scale u ≤ bulk u ∧ (gain (u % 128)).frac = 3 ∧ ((gain (u % 128)).sig ≠ 0 → (2:ℝ) ^ (gain (u % 128)).exp ≤ bulk u) := by
  obtain ⟨_,f,e0,_,s0,_,big⟩ := gain_some (u % 128) (Nat.mod_lt _ (by decide)) hu
  have nn : 0 ≤ scale u := by unfold scale real; have : (0:ℝ) ≤ (gain (u%128)).sig := by exact_mod_cast s0
                              positivity
  refine ⟨nn,?_,f,fun h => ?_⟩
  · unfold bulk; split_ifs with z
    · exact z.le
    · exact le_max_left ..
  have pos : scale u ≠ 0 := by
    unfold scale real; exact mul_ne_zero (by exact_mod_cast h) (by positivity)
  unfold bulk; rw [ite_eq_right pos]
  by_cases e : (gain (u%128)).exp = -6
  · rw [e]; exact le_max_of_le_right (by norm_num)
  · apply le_max_of_le_left
    have b : (8:ℝ) ≤ (gain (u%128)).sig := by exact_mod_cast big e
    unfold scale real
    rw [f,zpow_sub₀ two_ne_zero]
    have : (0:ℝ) < 2 ^ (gain (u%128)).exp := by positivity
    calc (2:ℝ) ^ (gain (u%128)).exp = 8 * (2 ^ (gain (u%128)).exp / 2 ^ ((3:Nat):ℤ)) := by norm_num; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right b (by positivity)

theorem raised {lo : ℤ} {xs : List ℤ} {B : ℝ} (h : (2:ℝ) ^ lo ≤ B) (hx : ∀ x ∈ xs, (2:ℝ) ^ x ≤ B) : (2:ℝ) ^ (xs.foldl max lo) ≤ B := by
  induction xs generalizing lo with
  | nil => exact h
  | cons x xs ih =>
    refine ih ?_ fun y hy => hx y (.tail _ hy)
    rcases le_total lo x with l | l
    · rw [max_eq_right l]; exact hx x (.head _)
    · rwa [max_eq_left l]

private theorem on_grid (s : ℤ) {q : ℤ} (h : -149 ≤ q) : ∃ v : Nat, (s.natAbs : ℝ) * 2 ^ q = v * 2 ^ (-149:ℤ) := by
  refine ⟨s.natAbs * 2 ^ (q+149).toNat,?_⟩
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc,← zpow_natCast,Int.toNat_of_nonneg (by omega),← zpow_add₀ two_ne_zero,
    show q+149+-149=q by omega]

/-- The `i`-th scaled product of an element's 64, and its size. -/
noncomputable def term (a b u v : Nat → Nat) (i : Nat) : ℝ := number (a i) * number (b i) * (scale (u (i/16)) * scale (v (i/16)))
noncomputable def weight (a b u v : Nat → Nat) (i : Nat) : ℝ := |number (a i) * number (b i)| * (bulk (u (i/16)) * bulk (v (i/16)))

theorem blocks_sum (f : Nat → ℝ) : ∑ i ∈ range 64, f i = ∑ j ∈ range 4, ∑ i ∈ range 16, f (16*j+i) := by
  simp only [show (64:Nat) = 16*4 from rfl,Finset.sum_range_succ (n := 3),Finset.sum_range_succ (n := 2),Finset.sum_range_succ (n := 1),Finset.sum_range_succ (n := 0),Finset.sum_range_zero,
    show (16*4 : Nat) = 16*0+16+16+16+16 from rfl,Finset.sum_range_add]
  norm_num

variable {a b u v : Nat → Nat} {c : Nat}

set_option maxRecDepth 4000 in
/-- **One block-scaled MMA of 64 terms**, from a finite running sum `c`: finite, no larger than its terms' sizes, and within
`9·2⁻²⁶` of them of the exact sum. -/
theorem link_error (ha : ∀ i < 64, a i < 16) (hb : ∀ i < 64, b i < 16) (hu : ∀ j < 4, u j % 128 ≠ 127) (hv : ∀ j < 4, v j % 128 ≠ 127)
    (fc : (f32.ex false c).fin = true) {S : ℝ} (small : S ≤ 2^126)
    (hS : |((f32.ex false c).toRat : ℝ)| + ∑ i ∈ range 64, weight a b u v i ≤ S) :
    ∃ d, dot scaledKey gst ((List.range 4).map u) ((List.range 4).map v) ⟨(List.range 64).map a,operand_length⟩ ⟨(List.range 64).map b,operand_length⟩ c = some d ∧
      (f32.ex false d).fin = true ∧
      |((f32.ex false d).toRat : ℝ)| ≤ |((f32.ex false c).toRat : ℝ)| + ∑ i ∈ range 64, weight a b u v i ∧
      |((f32.ex false d).toRat : ℝ) - (((f32.ex false c).toRat : ℝ) + ∑ i ∈ range 64, term a b u v i)| ≤ 9/2^26*S := by
  rw [unfolded ha hb hu hv]
  set p := fun i => (item (a i)).mul (item (b i)) with hp
  set σ := fun j => (gain (u j % 128)).mul (gain (v j % 128)) with hσ
  set grp := fun j => (List.range 16).map fun i => p (16*j+i) with hgrp
  set g := fun j => (⟨(exact (grp j)).1 * (σ j).sig,(σ j).exp,(σ j).frac + (-(exact (grp j)).2).toNat⟩ : Term) with hg
  set on := fun j => (grp j).any (·.sig != 0) && (σ j).sig != 0 with hon
  set lo := ((((List.range 4).map fun j => (g j,on j)).filter (·.2)).map (·.1.exp)).foldl max (-139) with hlo
  set C := ((f32.ex false c).toRat : ℝ) with hC
  have wn (i : Nat) : 0 ≤ weight a b u v i := mul_nonneg (abs_nonneg _) (mul_nonneg (bulk_nonneg _) (bulk_nonneg _))
  have Wn : 0 ≤ ∑ i ∈ range 64, weight a b u v i := Finset.sum_nonneg fun i _ => wn i
  have in4 {i : Nat} (hi : i < 64) : i/16 < 4 := by omega
  -- each group's term is the sum of its products, scaled
  have value (j : Nat) : real (g j) = ∑ i ∈ range 16, term a b u v (16*j+i) := by
    obtain ⟨e,q0,_⟩ := exact_real (grp j)
    have : real (g j) = ((exact (grp j)).1 : ℝ) * 2 ^ (exact (grp j)).2 * real (σ j) := by
      unfold real
      simp only [hg]
      rw [Int.cast_mul,Nat.cast_add,Int.toNat_of_nonneg (by omega),show (σ j).exp - (((σ j).frac : ℤ) + -(exact (grp j)).2) = (exact (grp j)).2 + ((σ j).exp - (σ j).frac) by omega,
        zpow_add₀ two_ne_zero]
      ring
    rw [this,e]
    simp only [hgrp,List.map_map,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.mp hi
    simp only [Function.comp_apply,hp,hσ,real_mul,term,number,scale,show (16*j+i)/16 = j by omega]
  have total : (((List.range 4).map g).map real).sum = ∑ i ∈ range 64, term a b u v i := by
    rw [blocks_sum,List.map_map,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
    exact Finset.sum_congr rfl fun j _ => value j
  have tw {i : Nat} (hi : i < 64) : |term a b u v i| ≤ weight a b u v i := by
    obtain ⟨n1,l1,_⟩ := scale_facts (hu _ (in4 hi)); obtain ⟨n2,l2,_⟩ := scale_facts (hv _ (in4 hi))
    unfold term weight
    rw [abs_mul,abs_of_nonneg (mul_nonneg n1 n2)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul l1 l2 n2 (bulk_nonneg _)) (abs_nonneg _)
  -- a group that sets the window pays for its place
  have pays {j : Nat} (hj : j < 4) (h : on j = true) : (2:ℝ) ^ (σ j).exp ≤ 4*S ∧ 1/2^14 ≤ S := by
    simp only [hon,Bool.and_eq_true,bne_iff_ne,ne_eq,List.any_eq_true] at h
    obtain ⟨⟨t,ht,nz⟩,sz⟩ := h
    simp only [hgrp,List.mem_map,List.mem_range] at ht
    obtain ⟨i,hi,rfl⟩ := ht
    simp only [hp,Term.mul,hσ] at nz sz
    obtain ⟨na,nb⟩ := mul_ne_zero_iff.mp nz
    obtain ⟨nu,nv⟩ := mul_ne_zero_iff.mp sz
    have hi' : 16*j+i < 64 := by omega
    obtain ⟨_,_,_,b1⟩ := scale_facts (hu j hj); obtain ⟨_,_,_,b2⟩ := scale_facts (hv j hj)
    have big : 1/4 ≤ |number (a (16*j+i)) * number (b (16*j+i))| := by
      rw [abs_mul]
      calc (1/4:ℝ) = 1/2*(1/2) := by norm_num
        _ ≤ _ := mul_le_mul (number_big (ha _ hi') na) (number_big (hb _ hi') nb) (by norm_num) (abs_nonneg _)
    have one := Finset.single_le_sum (f := weight a b u v) (fun k _ => wn k) (Finset.mem_range.mpr hi')
    have place : (2:ℝ) ^ (σ j).exp ≤ bulk (u j) * bulk (v j) := by
      simp only [hσ,Term.mul]; rw [zpow_add₀ two_ne_zero]
      exact mul_le_mul (b1 nu) (b2 nv) (by positivity) (bulk_nonneg _)
    have w : 1/4 * (bulk (u j) * bulk (v j)) ≤ weight a b u v (16*j+i) := by
      unfold weight; rw [show (16*j+i)/16 = j by omega]
      exact mul_le_mul_of_nonneg_right big (mul_nonneg (bulk_nonneg _) (bulk_nonneg _))
    have low : 1/2^12 ≤ (2:ℝ) ^ (σ j).exp := by
      have e1 := (gain_some _ (Nat.mod_lt _ (by decide)) (hu j hj)).2.2.1
      have e2 := (gain_some _ (Nat.mod_lt _ (by decide)) (hv j hj)).2.2.1
      calc (1/2^12:ℝ) = 2 ^ (-12:ℤ) := by norm_num
        _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by simp only [hσ,Term.mul]; omega)
    have := abs_nonneg C
    constructor <;> linarith
  -- the window
  obtain ⟨t,ht⟩ := Fmt.decode_fin fc
  obtain ⟨tf,te,tb⟩ := Fmt.decode_place ht
  change t.frac = 23 at tf
  change -126 ≤ t.exp at te
  change (2:ℝ)^t.exp ≤ max |C| (2 ^ (-126:ℤ)) at tb
  have Cr : real t = C := (Fmt.signed_decode ht).symm
  have fr {j : Nat} (hj : j < 4) : (g j).frac ≤ 35 := by
    obtain ⟨_,_,f1,_⟩ := scale_facts (hu j hj); obtain ⟨_,_,f2,_⟩ := scale_facts (hv j hj)
    have := (exact_real (grp j)).2.2 (-2) (by norm_num) (by
      intro t ht
      simp only [hgrp,List.mem_map,List.mem_range] at ht
      obtain ⟨i,hi,rfl⟩ := ht
      have x := item_some _ (ha (16*j+i) (by omega)); have y := item_some _ (hb (16*j+i) (by omega))
      simp only [hp,Term.mul]; omega)
    simp only [hg,hσ,Term.mul]; omega
  have size : (((exact []).1 : ℤ) : ℝ) = 0 := by simp [exact]
  have bound := fused_abs 35 lo (t :: (List.range 4).map g)
  have sums : ((t :: (List.range 4).map g).map fun t => (t.sig.natAbs : ℝ) * 2 ^ (t.exp - t.frac : ℤ)).sum ≤ |C| + ∑ i ∈ range 64, weight a b u v i := by
    have ab (t : Term) : (t.sig.natAbs : ℝ) * 2 ^ (t.exp - t.frac : ℤ) = |real t| := by
      unfold real; rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2 ^ (t.exp - t.frac : ℤ))]; simp
    simp only [ab,List.map_cons,List.sum_cons,Cr,List.map_map]
    refine add_le_add_right ?_ _
    rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range,blocks_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj := Finset.mem_range.mp hj
    simp only [Function.comp_apply,value]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => tw ?_)
    have := Finset.mem_range.mp hi; omega
  have close : |((fused 35 lo (t :: (List.range 4).map g)).1 : ℝ) * 2 ^ (fused 35 lo (t :: (List.range 4).map g)).2 - (C + ∑ i ∈ range 64, term a b u v i)| ≤ S/2^30 ∧
      ((2:ℝ) ^ (-126:ℤ) ≤ S ∨ ∃ w : Nat, ((fused 35 lo (t :: (List.range 4).map g)).1.natAbs : ℝ) * 2 ^ (fused 35 lo (t :: (List.range 4).map g)).2 = w * 2 ^ (-149:ℤ)) := by
    by_cases act : ∃ j < 4, on j = true
    · obtain ⟨j,hj,h⟩ := act
      have S14 := (pays hj h).2
      have S126 : (2:ℝ) ^ (-126:ℤ) ≤ S := le_trans (by norm_num) S14
      have lo4 : (2:ℝ) ^ lo ≤ 4*S := by
        refine raised (le_trans (by norm_num) (S14.trans (by linarith))) fun x hx => ?_
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
        obtain ⟨hy,yes⟩ := List.mem_filter.mp hy
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hy
        exact (pays (List.mem_range.mp hk) yes).1
      have err := fused_error (F := 35) (lo := lo) (ts := t :: (List.range 4).map g) (B := 8*S) (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx; exact fr (List.mem_range.mp hk)) (fun x hx nz => by
          rcases List.mem_cons.mp hx with rfl | hx
          · refine tb.trans (max_le ?_ (S126.trans (by linarith)))
            linarith
          · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
            have hk := List.mem_range.mp hk
            obtain ⟨n1,n2⟩ := mul_ne_zero_iff.mp nz
            have : on k = true := by simp only [hon,Bool.and_eq_true,bne_iff_ne]; exact ⟨active _ n1,n2⟩
            exact (pays hk this).1.trans (by linarith)) (by linarith) (by simp)
      refine ⟨?_,.inl S126⟩
      have sumt : ((t :: (List.range 4).map g).map (fun t => (t.sig : ℝ) * 2 ^ (t.exp - t.frac : ℤ))).sum = C + ∑ i ∈ range 64, term a b u v i := by
        rw [← total,← Cr]; rfl
      dsimp only at err
      rw [sumt] at err
      refine err.trans (le_of_eq ?_)
      simp only [List.length_cons,List.length_map,List.length_range]; push_cast; ring
    · have none (j : Nat) (hj : j < 4) : (g j).sig = 0 := by
        by_contra nz
        obtain ⟨n1,n2⟩ := mul_ne_zero_iff.mp nz
        exact act ⟨j,hj,by simp only [hon,Bool.and_eq_true,bne_iff_ne]; exact ⟨active _ n1,n2⟩⟩
      have lo0 : lo = -139 := by
        rw [hlo,show ((List.range 4).map fun j => (g j,on j)).filter (·.2) = [] from List.filter_eq_nil_iff.mpr fun x hx => by
          obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
          exact fun yes => act ⟨j,List.mem_range.mp hj,yes⟩]; rfl
      have z := fused_zero (F := 35) (lo := lo) (t := t) (ps := (List.range 4).map g) (by omega) (by omega) fun x hx => by
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx; exact none j (List.mem_range.mp hj)
      have rest : ∑ i ∈ range 64, term a b u v i = 0 := by
        rw [← total]; exact List.sum_eq_zero fun x hx => by
          obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
          simp [real,none j (List.mem_range.mp hj)]
      have := (abs_nonneg C).trans (le_add_of_nonneg_right Wn)
      refine ⟨?_,.inr ?_⟩
      · dsimp only at z
        rw [z,rest,add_zero,← Cr]
        change |real t - real t| ≤ _
        rw [sub_self,abs_zero]; have := this.trans hS; positivity
      · dsimp only at z
        have m : ((fused 35 lo (t :: (List.range 4).map g)).1.natAbs : ℝ) * 2 ^ (fused 35 lo (t :: (List.range 4).map g)).2 = t.sig.natAbs * (2:ℝ) ^ (t.exp - t.frac : ℤ) := by
          simpa [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2 ^ (fused 35 lo (t :: (List.range 4).map g)).2),
            abs_of_pos (by positivity : (0:ℝ) < 2 ^ (t.exp - t.frac : ℤ))] using congrArg abs z
        rw [m]; exact on_grid _ (by omega)
  obtain ⟨d,hd,fd,top,round,_⟩ := roundD_error (s := (fused 35 lo (t :: (List.range 4).map g)).1) (q := (fused 35 lo (t :: (List.range 4).map g)).2)
    ((bound.trans (sums.trans hS)).trans_lt (small.trans_lt (by norm_num)))
  refine ⟨d,?_,fd,top.trans (bound.trans sums),?_⟩
  · have dc : (Elt.fl f32).decode c = some t := ht
    simp only [addChunk,dc,Option.bind_eq_bind,Option.bind_some]
    exact hd
  · have r := round S (bound.trans (sums.trans hS)) close.2
    refine (abs_sub_le _ (((fused 35 lo (t :: (List.range 4).map g)).1 : ℝ) * 2 ^ (fused 35 lo (t :: (List.range 4).map g)).2) _).trans ((add_le_add r close.1).trans ?_)
    have := ((abs_nonneg C).trans (le_add_of_nonneg_right Wn)).trans hS
    linarith

/-! ## The running sum -/

/-- What is known of a running sum `z` over the first `q` groups of 64 terms, `S` being the size of them all. -/
structure Running (a b u v : Nat → Nat) (S : ℝ) (q z : Nat) : Prop where
  fin : (f32.ex false z).fin = true
  size : |((f32.ex false z).toRat : ℝ)| ≤ ∑ i ∈ range (64*q), weight a b u v i
  close : |((f32.ex false z).toRat : ℝ) - ∑ i ∈ range (64*q), term a b u v i| ≤ q*(9/2^26*S)

theorem Running.zero {S : ℝ} : Running a b u v S 0 0 := by
  have z : ((f32.ex false 0).toRat : ℝ) = 0 := by simpa using dot_zero.2
  exact ⟨dot_zero.1,by simp [z],by simp [z]⟩

/-- **The next MMA keeps it**: from a running sum over `q` groups, one over `q+1`. -/
theorem Running.next {S : ℝ} {q z : Nat} (r : Running a b u v S q z) (small : S ≤ 2^126) (all : ∑ i ∈ range (64*(q+1)), weight a b u v i ≤ S)
    (ha : ∀ i, a i < 16) (hb : ∀ i, b i < 16) (hu : ∀ j, u j % 128 ≠ 127) (hv : ∀ j, v j % 128 ≠ 127) :
    ∃ d, dot scaledKey gst ((List.range 4).map fun j => u (4*q+j)) ((List.range 4).map fun j => v (4*q+j))
      ⟨(List.range 64).map fun i => a (64*q+i),operand_length⟩ ⟨(List.range 64).map fun i => b (64*q+i),operand_length⟩ z = some d ∧ Running a b u v S (q+1) d := by
  have at_ (i : Nat) : (64*q+i)/16 = 4*q + i/16 := by omega
  have w (i : Nat) : weight (fun i => a (64*q+i)) (fun i => b (64*q+i)) (fun j => u (4*q+j)) (fun j => v (4*q+j)) i = weight a b u v (64*q+i) := by
    simp only [weight,at_]
  have t (i : Nat) : term (fun i => a (64*q+i)) (fun i => b (64*q+i)) (fun j => u (4*q+j)) (fun j => v (4*q+j)) i = term a b u v (64*q+i) := by
    simp only [term,at_]
  have split (f : Nat → ℝ) : ∑ i ∈ range (64*(q+1)), f i = ∑ i ∈ range (64*q), f i + ∑ i ∈ range 64, f (64*q+i) := by
    rw [Nat.mul_succ,Finset.sum_range_add]
  rw [split] at all
  obtain ⟨d,e,f,m,c⟩ := link_error (a := fun i => a (64*q+i)) (b := fun i => b (64*q+i)) (u := fun j => u (4*q+j)) (v := fun j => v (4*q+j)) (c := z)
    (fun i _ => ha _) (fun i _ => hb _) (fun j _ => hu _) (fun j _ => hv _) r.fin small (by simp only [w]; exact (add_le_add_left r.size _).trans all)
  simp only [w,t] at m c
  refine ⟨d,e,f,?_,?_⟩
  · rw [split]; exact m.trans (add_le_add_left r.size _)
  · rw [split]
    have := r.close
    calc _ ≤ _ := abs_sub_le _ (((f32.ex false z).toRat : ℝ) + ∑ i ∈ range 64, term a b u v (64*q+i)) _
      _ ≤ 9/2^26*S + q*(9/2^26*S) := add_le_add c (by rw [add_sub_add_right_eq_sub]; exact this)
      _ = _ := by push_cast; ring

end Lachesis.Numerics
