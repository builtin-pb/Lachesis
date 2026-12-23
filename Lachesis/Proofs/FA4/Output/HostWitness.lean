import Front.Litmus
import Proofs.FA4.Shape
import Proofs.FA4.Output.Maxima

/-!
# Witnesses for the host domain

First pack a dense launch into one allocation, for every tuple of sizes that
passes the arithmetic checks. This is addressability in the model. Physical
device capacity is a separate limit.

Keep the allocations, strides and scheduler, fill the allocated bytes with 0x38
and pass 1.0 as the multiplier. Each logical input is 0x3838 (135/256). This also
works when several inputs share storage. The proof reads the initial bytes at the
addresses given by the maps.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front
open Lachesis.Float (f16 f32)

/-- The storage conditions impose no further *size* restriction in the model.
All five buffers fit in one allocation with arbitrary initial contents. -/
theorem host_sizes (g sq sk nh nb : Nat) (c : Fin (2^32)) (data : Nat → Fin 256) :
    (∃ x : Host, x.g = g ∧ x.sq = sq ∧ x.sk = sk ∧ x.nh = nh ∧ x.nb = nb ∧
      x.scaleBits = c ∧ x.Range ∧ ∃ A, x.allocs = [A] ∧ ∀ j < A.size, A.init j = some (data j)) ↔
    0 < g ∧ (0 < sq ∧ sq < 2^31) ∧ (0 < sk ∧ sk ≤ 2^20) ∧ 0 < nh ∧ 0 < nb ∧
      ((sq+255)/256)*nh*nb + g ≤ 2^31 := by
  constructor
  · rintro ⟨x,rfl,rfl,rfl,rfl,rfl,_,hx,_⟩
    exact ⟨hx.grid,hx.rows,hx.keys,hx.heads_pos,hx.batches_pos,hx.schedule⟩
  rintro ⟨hg,hq,hk,hh,hb,hstep⟩
  let nq := sq*nh*nb
  let nk := sk*nh*nb
  have blocks : 0 < (sq+255)/256 := by omega
  have count : (sq+255)/256 * (nh*nb) ≤ 2^31 := by rw [← Nat.mul_assoc]; omega
  have heads : nh*nb ≤ 2^31 := (Nat.le_mul_of_pos_left _ blocks).trans count
  have qbound : nq ≤ 256 * 2^31 := by
    rw [show nq = sq*(nh*nb) by simp [nq,Nat.mul_assoc]]
    calc
      _ ≤ 256*((sq+255)/256)*(nh*nb) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ count
  have kbound : nk ≤ 2^20 * 2^31 := by
    unfold nk
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul hk.2 heads
  -- Above the generic shared and local windows. Every row occupies 256 bytes.
  let q := 2^45
  let k := q + 256*nq
  let v := k + 256*nk
  let o := v + 256*nk
  let l := o + 256*nq
  let a : Alloc := ⟨q,512*nq + 512*nk + 4*nq,fun j => some (data j)⟩
  let x0 : Host := { g,sq,sk,nh,nb,scaleBits := c,q,k,v,o,lse := l,allocs := [a],mapOf := mapOfBits }
  -- Every field of a map fits its width in the litmus encoding.
  have descriptor (i : Nat) : ∃ y < 2 ^ 1024, mapOfBits y = some (x0.view i) := by
    have := Nat.le_mul_of_pos_right nh hb
    have := Nat.le_mul_of_pos_left nb hh
    have := Nat.le_mul_of_pos_right (sq*nh) hb
    have := Nat.le_mul_of_pos_right (sk*nh) hb
    refine tensor_bits ?_ ?_ ?_ ?_ ⟨?_, ?_, ?_⟩ <;> simp only [x0, mapRows, Nat.mul_assoc] <;> (try split_ifs) <;>
      omega
  choose u hu hm using descriptor
  let x : Host := { x0 with unused := u }
  have geometry (p : Nat) : (x.view p).Ok ∧
      extent (x.view p) = 256 * (mapRows sq sk p * nh * nb) := by
    have hr : 0 < mapRows sq sk p := by unfold mapRows; split <;> omega
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    exact dense_layout hr hh hb _ (s := x.strides p) (.inl rfl)
  have left (p : Nat) (hp : p ∈ [5,6,7]) :
      q ≤ (x.view p).base ∧ (x.view p).base + extent (x.view p) ≤ o ∧ (x.view p).base % 16 = 0 := by
    rw [(geometry p).2]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl <;> simp [Host.view,tensor,x,x0,mapRows] <;> omega
  have he : extent (x.view 8) = 256*nq := (geometry 8).2
  have last : l + 4*nq = a.base + a.size := by simp only [a]; omega
  refine ⟨x,rfl,rfl,rfl,rfl,rfl,rfl,?_,a,rfl,fun _ _ => rfl⟩
  refine ⟨hg,hq,hk,hh,hb,hstep,?_,by simp [x,x0],fun p _ => (geometry p).1,?_,fun i _ => ?_,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · intro A ha
    obtain rfl := List.mem_singleton.mp ha
    simp [Front.Apart,a,q,sharedGeneric,localGeneric,PTX.ctaSharedWindow]
    omega
  · intro i hi
    rw [show [5,6,7,8] = [5,6,7] ++ [8] by rfl,List.mem_append,List.mem_singleton] at hi
    rcases hi with hi|rfl
    · exact (left i hi).2.2
    · change o % 16 = 0; omega
  · rw [show (1024:ℕ) = 8 * 128 from rfl, pow_mul] at hu
    exact (congrArg mapOfBits (Nat.mod_eq_of_lt (hu i))).trans (hm i)
  · intro i hi p hp
    obtain ⟨hl,hu,_⟩ := left i hi
    exact ⟨a,by simp [FA4.launch,x,x0],hl.trans hp.span.1,hp.span.2.trans (hu.trans (by omega)),fun _ _ => rfl⟩
  · intro p hp
    have hb : (x.view 8).base = o := rfl
    obtain ⟨hl,hu⟩ := hp.span
    rw [hb] at hl
    rw [hb,he] at hu
    exact ⟨a,by simp [FA4.launch,x,x0],show q ≤ p by omega,by omega⟩
  · intro p hp i hi r hr
    exact Or.inr (hr.span.2.trans ((left i hi).2.1.trans hp.span.1))
  · refine ⟨show l%4 = 0 by omega,fun h hh' b hb' => ⟨a,by simp [FA4.launch,x,x0],?_,?_⟩⟩
    · change q ≤ l + 4 * (sq*h + sq*nh*b)
      omega
    · change l + 4 * (sq*h + sq*nh*b) + 4*sq ≤ a.base + a.size
      change h < nh at hh'
      change b < nb at hb'
      have h₁ := Nat.mul_le_mul_left sq hh'
      have h₂ := Nat.mul_le_mul_left (sq*nh) hb'
      rw [Nat.mul_succ] at h₁ h₂
      unfold nq at last
      omega
  · have hn := (Nat.le_mul_of_pos_right nh hb).trans heads
    exact ⟨hq.2.trans (by decide),lt_of_le_of_lt (Nat.mul_le_mul hq.2.le hn) (by decide)⟩
  · intro i hi j _ pos
    change sq*i + sq ≤ sq*nh*j ∨ sq*nh*j + sq ≤ sq*i
    by_cases hj : j = 0
    · subst j
      right
      rw [Nat.mul_zero,Nat.zero_add]
      exact Nat.le_mul_of_pos_right _ (by omega)
    · left
      rw [← Nat.mul_succ]
      exact (Nat.mul_le_mul_left sq hi).trans (Nat.le_mul_of_pos_right _ (by omega))
  · intro h _ b _ i hi p hp
    right
    refine hp.span.2.trans (le_trans (b := x.lse) ?_ (Nat.le_add_right _ _))
    rw [show [5,6,7,8] = [5,6,7] ++ [8] by rfl,List.mem_append,List.mem_singleton] at hi
    rcases hi with hi|rfl
    · exact (left i hi).2.1.trans (Nat.le_add_right _ _)
    · rw [he]; exact le_rfl

#print axioms host_sizes

private def mixed : Host :=
  let x : Host :=
    { g := 1, sq := 2, sk := 2, nh := 3, nb := 2, scaleBits := 0x3f800000,
      q := 4096, o := 4096+256, k := 4096+6144, v := 4096+6400, lse := 4096+12288,
      strides := fun _ => (1536,512,3072), lseHead := 4, lseBatch := 6,
      allocs := [⟨4096,12352,fun j => if 256 ≤ j ∧ j < 512 then none else some 0x38⟩], mapOf := mapOfBits }
  { x with unused := fun i => if i ∈ [5,6,7,8] then mapBits (x.view i) else 0 }

private theorem gap : ¬(launch mixed).Written mixed.q (extent (mixed.view 5)) := by
  rintro ⟨a,ha,_,_,hw⟩
  simp only [launch,mixed,List.mem_singleton] at ha
  subst a
  have h := hw 256 (by decide)
  simp [mixed] at h

/-- Q and O can occupy alternate rows of one array, even when the
first row of O starts uninitialized. The LSE vectors start at offsets 0,4,8
and 6,10,14. They are disjoint even though neither axis nests inside the other. -/
theorem alternating :
    ∃ x : Host, x.Range ∧ (x.sq,x.nh,x.nb,x.lseHead,x.lseBatch) = (2,3,2,4,6) ∧
      ¬Apart (x.view 8) (x.view 5) ∧ ¬(launch x).Written x.q (extent (x.view 5)) := by
  refine ⟨mixed,?_,rfl,by decide,gap⟩
  constructor
  case descriptors => decide +kernel
  all_goals first | decide | simp [KLaunch.Written, KLaunch.Buffer, Front.Apart,
    launch,mixed,Host.view,Host.Row,elemAddr,mapRows,Host.lseVector,tensor,sharedGeneric,localGeneric]
  all_goals (repeat' first | apply And.intro | intro) <;> omega

#print axioms alternating

private def fill (a : Alloc) : Alloc := { a with init := fun _ => some 0x38 }

private def filled (x : Host) : Host :=
  { x with scaleBits := 0x3f800000, allocs := x.allocs.map fill }

variable {d : KDecoded} {x : Host}

private theorem fill_range (hx : x.Range) : (filled x).Range := by
  have buf {p n} (ha : (launch x).Buffer p n) : (launch (filled x)).Buffer p n := by
    obtain ⟨a,hm,hb,he⟩ := ha
    exact ⟨fill a,List.mem_map_of_mem hm,hb,he⟩
  refine ⟨hx.grid,hx.rows,hx.keys,hx.heads_pos,hx.batches_pos,hx.schedule,?_,?_,
    hx.layout,hx.aligned,hx.descriptors,?_,fun p hp => buf (hx.output p hp),hx.separate,
    ⟨hx.lse.1,fun h hh b hb => buf (hx.lse.2 h hh b hb)⟩,hx.widths,hx.spacing,hx.apart⟩
  · intro a ha
    obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ha
    exact hx.addresses a' ha'
  · rw [filled,List.pairwise_map]
    exact hx.disjoint
  · intro i hi p hp
    obtain ⟨a,hm,hb,he,_⟩ := hx.inputs i hi p hp
    exact ⟨fill a,List.mem_map_of_mem hm,hb,he,fun _ _ => rfl⟩

private theorem constant_byte {ℓ : KLaunch} {a : Nat} {value : Fin 256}
    (data : ∀ A ∈ ℓ.allocs, ∀ j < A.size, A.init j = some value)
    (ha : Holds ℓ d a) : initByte ℓ d a = value.val := by
  cases hl : ℓ.allocLoc 1 a with
  | none => simp [Holds,hl] at ha
  | some l =>
    obtain ⟨k,A,hA,lo,hi,rfl⟩ := allocLoc_byte hl
    have h := data A (List.mem_of_getElem? hA) (a-A.base) (by omega)
    rw [initByte,hl,Option.map_some,KLaunch.init,Loc.init,hA]
    simp [h]

/-- Read a constant fill through the actual map and global allocation.
The dimensions here are the physical dimensions of the host maps. -/
theorem constant_word {ℓ : KLaunch} {q nh nb : Nat} {value : Fin 256}
    (hs : Mapped ℓ d nh nb) (hc : Forward ℓ d q nh nb)
    (maps : ∀ i ∈ [5,6,7,8], mapAt ℓ d i = some (x.view i))
    (data : ∀ A ∈ ℓ.allocs, ∀ j < A.size, A.init j = some value)
    (p : Nat) (hp : p ∈ [5,6,7]) (r : Nat) (hr : r < mapRows x.sq x.sk p)
    (e : Nat) (he : e < 128) (h : Nat) (hh : h < x.nh) (b : Nat) (hb : b < x.nb) :
    word16 ℓ d p [e,r,h,b] = value.val + 256 * value.val := by
  have h₀ := List.mem_append_left [8] hp
  obtain ⟨m,hm,ht⟩ := hc.maps p h₀
  have hv := Option.some.inj ((Option.mem_def.mp hm).symm.trans (maps p h₀))
  have good : (elemAddr m [e,r,h,b]).isSome := by
    simp [elemAddr,hv,Host.view,tensor,hr,he,hh,hb]
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp good
  obtain ⟨lo,hi,read⟩ := input_at hc hp hm ha (hs.reaches hc h₀ hm ht ha)
  rw [read,constant_byte data lo,constant_byte data hi]

set_option maxRecDepth 4096 in
/-- Every geometry in range admits nonzero data with all rows inside the error
domain. The fill is an existence witness, independent of the proof of accuracy. -/
theorem nonzero_inputs (hd : decodeKernelText text = .ok d) (hx : x.Range) :
    ∃ y : Host, y.g = x.g ∧ y.sq = x.sq ∧ y.sk = x.sk ∧ y.nh = x.nh ∧ y.nb = x.nb ∧
      (∀ p, y.view p = x.view p) ∧
      (∀ i h b, lseAt (launch y) i h b = lseAt (launch x) i h b) ∧
      y.Range ∧ Values f16 (launch y) d ∧
      ∀ i < y.sq, ∀ h < y.nh, ∀ b < y.nb,
        let n := seqK (launch y)
        κ f16 0 (launch y) d n i h b = 18225 / 512 ∧ κ f16 0 (launch y) d n i h b ≤ 2^10 ∧
        ∀ e < 128, maxV f16 (launch y) d n e h b = 135 / 256 := by
  let y := filled x
  have hy : y.Range := fill_range hx
  have hs := hy.shape hd
  have data : ∀ A ∈ (launch y).allocs, ∀ j < A.size, A.init j = some 0x38 := by
    intro A hA
    obtain ⟨B,_,rfl⟩ := List.mem_map.mp (show A ∈ x.allocs.map fill from hA)
    exact fun _ _ => rfl
  have word (p) (hp : p ∈ [5,6,7]) (r) (hr : r < mapRows y.sq y.sk p)
      (e) (he : e < 128) (h) (hh : h < y.nh) (b) (hb : b < y.nb) :
      word16 (launch y) d p [e,r,h,b] = 0x3838 := by
    exact constant_word (x:=y) hs.toMapped (hy.contract hd).toForward
      (fun _ => Host.mapAt_launch hd y) data p hp r hr e he h hh b hb
  have val38 : val f16 0x3838 = 135 / 256 := by
    norm_num [val,show f16.ex false 0x3838 = .num false 1080 1 (-11) from rfl,Float.Ex.toRat]
  have v (j) (hj : j < y.sk) (e) (he : e < 128) (h) (hh : h < y.nh) (b) (hb : b < y.nb) :
      input f16 (launch y) d 7 j e h b = 135 / 256 := by
    rw [input,word 7 (by decide) j hj e he h hh b hb,val38]
  have hc : (f32.ex false y.scaleBits).pos = true := by
    change (f32.ex false 0x3f800000).pos = true
    decide
  refine ⟨y,rfl,rfl,rfl,rfl,rfl,fun _ => rfl,fun _ _ _ => rfl,hy,(y.values_iff hd).mpr ⟨hc,?_,?_⟩,?_⟩
  · intro p hp r hr e he h hh b hb
    rw [word p hp r hr e he h hh b hb]; rfl
  · intro j hj e he h hh b hb
    rw [v j hj e he h hh b hb]; norm_num
  intro i hi h hh b hb n
  have budget : κ f16 0 (launch y) d (seqK (launch y)) i h b = 18225 / 512 := by
    obtain ⟨j,hj,eq⟩ := (maxOver_spec hs.keys.1 (fun j => scale (launch y) * size f16 0 (launch y) d i j h b)).1
    rw [κ,eq]
    rw [seqK,hy.seqK_eq] at hj
    have hscale : scale (launch y) = 1 := by rw [scale,y.scale_eq]; exact Float.f32_one
    rw [hscale,one_mul,size_half,Finset.sum_congr (s₂ := Finset.range 128)
      (g := fun _ => (135/256 : ℝ)^2) rfl]
    · norm_num
    · intro e he
      have he' := Finset.mem_range.mp he
      rw [input,input,word 5 (by decide) i hi e he' h hh b hb,word 6 (by decide) j hj e he' h hh b hb,val38]
      norm_num [charge,max_def]

  refine ⟨budget,by rw [budget]; norm_num,?_⟩
  intro e he
  obtain ⟨j,hj,eq⟩ := (maxOver_spec hs.keys.1 (fun j => |input f16 (launch y) d 7 j e h b|)).1
  rw [seqK,hy.seqK_eq] at hj
  rw [maxV,eq,v j hj e he h hh b hb]
  norm_num

#print axioms nonzero_inputs

end Lachesis.FA4.Out
