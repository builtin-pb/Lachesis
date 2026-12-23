import Proofs.Snapshot.Fp8Gemm.Contract
import Proofs.Kit.Copy

/-! # The bytes one strip's copy moves

The output's map has 64-byte box rows, half of what the other maps have. A copy through it reads bytes of its 8 KiB
strip alone, and writes elements of its 128 by 32 box that lie inside the matrix. -/
namespace Lachesis.Gemm.Output
open Front

variable {b m n sh a i j : Nat} {x y z : Int} {g : Option Nat} {ps : List (Option Nat × Nat)}

private theorem same_row (l k : Nat) (hk : k < 8) : (l ^^^ k*16) / 128 = l / 128 := by
  change (l ^^^ k*16) / 2^7 = l / 2^7
  rw [Nat.xor_div_two_pow,Nat.div_eq_of_lt (show k*16 < 2^7 by omega),Nat.xor_zero]

private theorem chosen {p : Prop} {d : Decidable p} {v w : Nat} (h : (if p then some v else none) = some w) :
    p ∧ v = w := by
  by_cases yes : p <;> simp_all

/-- One pair of the copy: a byte of the strip, and the byte of the element it goes to, if there is one. -/
theorem pair (h : (output b m n).bytes [x,y,z] sh = some ps) (al : sh % 128 = 0) (mem : (g,a) ∈ ps) :
    (sh ≤ a ∧ a < sh+8192) ∧ ∀ p, g = some p → ∃ i j e : Nat, i < 32 ∧ j < 128 ∧ e < 2 ∧
      (0 ≤ x+i ∧ x+i < n) ∧ (0 ≤ y+j ∧ y+j < m) ∧ p = b + (x+i).toNat*2 + (y+j).toNat*(2*n) + e := by
  simp only [Tmap.bytes,output,List.head?_cons,Option.bind_eq_bind,Option.bind_some,Option.pure_def] at h
  obtain ⟨_,-,h⟩ := Option.bind_eq_some_iff.mp h
  simp only [List.modifyHead_cons,Nat.cast_one,Int.ediv_one] at h
  obtain ⟨_,-,h⟩ := Option.bind_eq_some_iff.mp h
  rw [← Option.some.inj h] at mem
  obtain ⟨⟨q,i⟩,hq,mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨e,he,eq⟩ := List.mem_map.mp mem
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have he : e < 2 := by simpa using he
  have len : i < 4096 := by
    have := List.snd_lt_of_mem_zipIdx hq
    simp only [List.foldr_cons,List.foldr_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_flatMap,
      List.length_map,List.length_range,List.map_const',List.sum_replicate_nat] at this
    omega
  have shape : ∃ i < 32, ∃ j < 128, q = [i,j,0] := by
    have := (List.mem_zipIdx hq).2.2
    have here := List.fst_mem_of_mem_zipIdx hq
    simp only [List.foldr_cons,List.foldr_nil,List.mem_flatMap,List.mem_singleton,List.mem_map,List.mem_range] at here
    obtain ⟨_,⟨_,⟨_,rfl,k,hk,rfl⟩,j,hj,rfl⟩,i,hi,rfl⟩ := here
    exact ⟨i,by omega,j,by omega,by simp; omega⟩
  constructor
  · have pitch : (output b m n).pitch = 64 := by simp [Tmap.pitch,output]
    have row (k l : Nat) (e : l/128 % (64/16) = k) : (l ^^^ l/128 % (64/16) * 16)/128 = l/128 := by
      subst k; exact same_row _ _ (by omega)
    have := row _ (sh + i / ((32+1-1)/1) * 64 + i % ((32+1-1)/1) * (2+0) + e) rfl
    simp only [output] at pitch
    dsimp only
    rw [pitch]
    omega
  obtain ⟨i,hi,j,hj,rfl⟩ := shape
  intro p hp
  obtain ⟨g,hg,rfl⟩ := Option.map_eq_some_iff.mp hp
  obtain ⟨test,rfl⟩ := chosen hg
  simp only [List.zip_cons_cons,List.zip_nil_right,List.map_cons,List.map_nil,List.all_cons,List.all_nil,Bool.and_true,
    Bool.and_eq_true,decide_eq_true_eq,Nat.mul_one,List.sum_cons,List.sum_nil,Nat.mul_zero,Nat.add_zero] at test ⊢
  exact ⟨i,j,e,hi,hj,he,test.1,test.2.1,by omega⟩

private theorem swizzle {A q r k : Nat} (hq : q < 4) (hr : r < 16) (hk : k < 4) :
    (64*A+16*q+r) ^^^ k*16 = 64*A+16*(q^^^k)+r := by
  have low : ((64*A+16*q+r) ^^^ k*16) % 2^4 = r := by
    rw [Nat.xor_mod_two_pow,show (64*A+16*q+r) % 2^4 = r by omega,show k*16 % 2^4 = 0 by omega,Nat.xor_zero]
  have high : ((64*A+16*q+r) ^^^ k*16) / 2^4 = (4*A+q) ^^^ k := by
    rw [Nat.xor_div_two_pow,show (64*A+16*q+r) / 2^4 = 4*A+q by omega,show k*16 / 2^4 = k by omega]
  have low' : ((4*A+q) ^^^ k) % 2^2 = q ^^^ k := by
    rw [Nat.xor_mod_two_pow,show (4*A+q) % 2^2 = q by omega,show k % 2^2 = k by omega]
  have high' : ((4*A+q) ^^^ k) / 2^2 = A := by
    rw [Nat.xor_div_two_pow,show (4*A+q) / 2^2 = A by omega,show k / 2^2 = 0 by omega,Nat.xor_zero]
  omega

/-- The box's places in order, one row after another. -/
private theorem places (k : Nat) : ((List.range k).flatMap fun j => (List.range 32).map fun i => [i,j,0])[32*j+i]? =
    if i < 32 ∧ j < k then some [i,j,0] else ((List.range k).flatMap fun j => (List.range 32).map fun i => [i,j,0])[32*j+i]? := by
  split
  swap; · rfl
  rename_i both
  have all : ∀ k, ((List.range k).flatMap fun j => (List.range 32).map fun i => [i,j,0]).length = 32*k := by
    intro k; simp [List.length_flatMap,Nat.mul_comm]
  induction k with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ (n := k),List.flatMap_append]
    rcases Nat.lt_or_ge j k with a|a
    · rw [List.getElem?_append_left (by rw [all]; omega)]
      exact ih ⟨both.1,a⟩
    obtain rfl : j = k := by omega
    rw [List.getElem?_append_right (by rw [all]; omega),all]
    simp [both.1]

/-- **An element inside the matrix is shipped**: its byte, from its place in the strip. -/
theorem pair_of (h : (output b m n).bytes [x,y,0] sh = some ps) (al : sh % 512 = 0) {q r : Nat} (hq : q < 4) (hj : j < 128) (hr : r < 16)
    (inx : 0 ≤ x ∧ x+8*q+(r/2 : Nat) < n) (iny : 0 ≤ y ∧ y+j < m) :
    (some (b + (x+8*q+(r/2 : Nat)).toNat*2 + (y+j).toNat*(2*n) + r%2),sh+64*j+16*(q^^^(j/2%4))+r) ∈ ps := by
  simp only [Tmap.bytes,output,List.head?_cons,Option.bind_eq_bind,Option.bind_some,Option.pure_def] at h
  obtain ⟨_,-,h⟩ := Option.bind_eq_some_iff.mp h
  simp only [List.modifyHead_cons,Nat.cast_one,Int.ediv_one] at h
  obtain ⟨_,-,h⟩ := Option.bind_eq_some_iff.mp h
  rw [← Option.some.inj h]
  have pitch : (output b m n).pitch = 64 := by simp [Tmap.pitch,output]
  simp only [output] at pitch
  refine List.mem_flatMap.mpr ⟨([8*q+r/2,j,0],32*j+(8*q+r/2)),?_,List.mem_map.mpr ⟨r%2,List.mem_range.mpr (by omega),?_⟩⟩
  · rw [List.mk_mem_zipIdx_iff_getElem?]
    have := (places (i := 8*q+r/2) (j := j) 128).trans (ite_eq_left ⟨by omega,hj⟩)
    simpa [List.flatMap_map] using this
  have at_ : (32*j+(8*q+r/2)) / 32 = j ∧ (32*j+(8*q+r/2)) % 32 = 8*q+r/2 := by omega
  have start : sh/128*128 = sh := by omega
  refine Prod.ext ?_ ?_
  · have test : 0 ≤ x+((8*q+r/2 : Nat) : Int) ∧ x+((8*q+r/2 : Nat) : Int) < n := by omega
    simp only [List.zip_cons_cons,List.zip_nil_right,List.map_cons,List.map_nil,List.all_cons,List.all_nil,Bool.and_true,
      Nat.mul_one,test,iny,List.sum_cons,List.sum_nil,Nat.mul_zero,Nat.add_zero]
    rw [show x+((8*q+r/2 : Nat) : Int) = x+8*q+(r/2 : Nat) by push_cast; ring]
    simp
    omega
  dsimp only
  rw [pitch,show (32+1-1)/1 = 32 from rfl,at_.1,at_.2,show 64/16 = 4 from rfl,
    show sh+j*64+(8*q+r/2)*2+r%2 = 64*(sh/64+j)+16*q+r by omega,show (64*(sh/64+j)+16*q+r)/128%4 = j/2%4 by omega,
    swizzle hq hr (by omega)]
  omega

/-- Two digits determine a number. -/
theorem digits {m n p q D : Nat} (eq : m*D+p = n*D+q) (hp : p < D) (hq : q < D) : m = n ∧ p = q := by
  rcases Nat.lt_trichotomy m n with lt|rfl|gt
  · have := Nat.mul_le_mul_right D (show m+1 ≤ n from lt); rw [Nat.succ_mul] at this; omega
  · exact ⟨rfl,by omega⟩
  have := Nat.mul_le_mul_right D (show n+1 ≤ m from gt); rw [Nat.succ_mul] at this; omega

private theorem sample {f : Nat → Nat} : (((List.range 2).map fun e => (g.map (·+e),f e)).filterMap (·.1)).Nodup ∧
    ∀ u ∈ ((List.range 2).map fun e => (g.map (·+e),f e)).filterMap (·.1), ∃ w, g = some w ∧ ∃ e < 2, u = w+e := by
  cases g <;> simp [List.range_succ]

/-- **A copy writes each byte once.** -/
theorem pairs_once (h : (output b m n).bytes [x,y,z] sh = some ps) : (ps.filterMap (·.1)).Nodup := by
  simp only [Tmap.bytes,output,List.head?_cons,Option.bind_eq_bind,Option.bind_some,Option.pure_def] at h
  obtain ⟨_,-,h⟩ := Option.bind_eq_some_iff.mp h
  simp only [List.modifyHead_cons,Nat.cast_one,Int.ediv_one] at h
  obtain ⟨_,-,h⟩ := Option.bind_eq_some_iff.mp h
  rw [← Option.some.inj h,List.filterMap_flatMap,List.nodup_flatMap]
  have shape {q : List Nat} {i : Nat} (hq : (q,i) ∈ (List.foldr (fun (a : Axis) qs => qs.flatMap fun q => (List.range ((a.box+a.step-1)/a.step)).map (· :: q))
      [[]] [⟨n,2,32,1⟩,⟨m,2*n,128,1⟩,⟨1,0,1,1⟩]).zipIdx) : ∃ i < 32, ∃ j < 128, q = [i,j,0] := by
    have here := List.fst_mem_of_mem_zipIdx hq
    simp only [List.foldr_cons,List.foldr_nil,List.mem_flatMap,List.mem_singleton,List.mem_map,List.mem_range] at here
    obtain ⟨_,⟨_,⟨_,rfl,k,hk,rfl⟩,j,hj,rfl⟩,i,hi,rfl⟩ := here
    exact ⟨i,by omega,j,by omega,by simp; omega⟩
  constructor
  · exact fun _ _ => sample.1
  have distinct : (List.foldr (fun (a : Axis) qs => qs.flatMap fun q => (List.range ((a.box+a.step-1)/a.step)).map (· :: q))
      [[]] [⟨n,2,32,1⟩,⟨m,2*n,128,1⟩,⟨1,0,1,1⟩]).Nodup := by
    refine List.Nodup.of_map (fun q => 32*q.getD 1 0+q.getD 0 0) ?_
    have : List.map (fun q : List Nat => 32*q.getD 1 0+q.getD 0 0) (List.foldr (fun (a : Nat) qs => qs.flatMap fun q => (List.range a).map (· :: q))
      [[]] [32,128,1]) = List.range 4096 := by decide +kernel
    simp only [List.foldr_cons,List.foldr_nil,Nat.reduceAdd,Nat.reduceSub,Nat.div_one] at this ⊢
    rw [this]; exact List.nodup_range
  have apart := List.pairwise_map.mp ((List.zipIdx_map_fst 0 _).symm.subst (motive := List.Nodup) distinct)
  refine apart.imp_of_mem fun {p p'} hp hp' ne => ?_
  obtain ⟨q,k⟩ := p
  obtain ⟨q',k'⟩ := p'
  obtain ⟨i,hi,j,hj,rfl⟩ := shape hp
  obtain ⟨i',hi',j',hj',rfl⟩ := shape hp'
  intro u hu hu'
  obtain ⟨w,g,e,he,rfl⟩ := sample.2 _ hu
  obtain ⟨w',g',e',he',eq⟩ := sample.2 _ hu'
  obtain ⟨test,rfl⟩ := chosen g
  obtain ⟨test',rfl⟩ := chosen g'
  simp only [List.zip_cons_cons,List.zip_nil_right,List.map_cons,List.map_nil,List.all_cons,List.all_nil,Bool.and_true,
    Bool.and_eq_true,decide_eq_true_eq,Nat.mul_one,List.sum_cons,List.sum_nil,Nat.mul_zero,Nat.add_zero] at test test' eq
  have same := digits (m := (y+j).toNat) (n := (y+j').toNat) (p := (x+i).toNat*2+e) (q := (x+i').toNat*2+e') (D := 2*n)
    (by omega) (by omega) (by omega)
  exact ne (by simp; omega)

end Lachesis.Gemm.Output
