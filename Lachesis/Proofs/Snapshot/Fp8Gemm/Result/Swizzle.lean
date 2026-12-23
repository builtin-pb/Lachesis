import Proofs.Snapshot.Fp8Gemm.Contract
import Proofs.Kit.TensorRows
import Proofs.Kit.Value.Map

/-! # One byte of an input stage

A tile load writes a half tile, 64 lines of 128 bytes of `K`, into 8 KiB of shared memory, each 16-byte atom moved within
its line by the 128-byte swizzle. A multiply reads each line through a descriptor with the same swizzle. So both name a
byte of the stage by its line and its place in the line: the load gives which entry of the matrix it puts there, or that
it puts a zero there, and the multiply gives which entry of its operand it takes there. -/
namespace Lachesis.Gemm.Result
open Front

/-- Where the swizzle puts byte `x` of a stage. -/
def swizzled (x : Nat) : Nat := x ^^^ (16*(x/128%8))

theorem xor_low {a m : Nat} (hm : m < 128) : a ^^^ m = a/128*128 + (a%128 ^^^ m) := by
  have hi : (a ^^^ m)/2^7 = a/2^7 := by rw [Nat.xor_div_two_pow,Nat.div_eq_of_lt hm,Nat.xor_zero]
  have lo : (a ^^^ m)%2^7 = a%2^7 ^^^ m := by rw [Nat.xor_mod_two_pow,Nat.mod_eq_of_lt hm]
  change _ = a/2^7*2^7 + (a%2^7 ^^^ m)
  omega

theorem swizzled_line (x : Nat) : swizzled x/128 = x/128 := by
  change (x ^^^ _)/2^7 = x/2^7
  rw [Nat.xor_div_two_pow,Nat.div_eq_of_lt (by omega : 16*(x/128%8) < 2^7),Nat.xor_zero]

theorem swizzled_twice (x : Nat) : swizzled (swizzled x) = x := by
  rw [show swizzled (swizzled x) = swizzled x ^^^ (16*(swizzled x/128%8)) from rfl,swizzled_line]
  exact Nat.xor_xor_cancel_right x _

theorem swizzled_lt {x : Nat} (h : x < 8192) : swizzled x < 8192 := by have := swizzled_line x; omega

/-- A stage starts at a multiple of 1 KiB, so the swizzle of an address is that of its place in the stage. -/
theorem swizzled_shift {b x : Nat} (al : b%1024 = 0) : (b+x) ^^^ (16*((b+x)/128%8)) = b + swizzled x := by
  unfold swizzled
  rw [xor_low (by omega),xor_low (a := x) (by omega),show (b+x)/128%8 = x/128%8 by omega,show (b+x)%128 = x%128 by omega]
  omega

private theorem places : ((((([[]] : List (List Nat)).flatMap fun q => (List.range ((1+1-1)/1)).map (· :: q)).flatMap fun q =>
    (List.range ((64+1-1)/1)).map (· :: q))).flatMap fun q => (List.range ((128+1-1)/1)).map (· :: q)) =
    (List.range 8192).map fun i => [i%128,i/128,0] := by decide +kernel

/-- **The entry a tile load puts at line `r`, place `c` of its stage**: entry `k + c` of line `m + r` of the matrix, or
nothing past the matrix's edge. -/
theorem tile_byte {base rows K sh k m r c : Nat} {g : Option Nat} {ps : List (Option Nat × Nat)}
    (h : (operand base rows K 64).bytes [(k : Int),(m : Int),0] sh = some ps) (al : sh%1024 = 0) (hr : r < 64) (hc : c < 128)
    (mem : (g,sh + swizzled (128*r+c)) ∈ ps) :
    g = if m+r < rows ∧ k+c < K then some (base + K*(m+r) + (k+c)) else none := by
  simp only [Tmap.bytes,operand,List.head?_cons,Option.bind_eq_bind,Option.bind_some,Option.pure_def] at h
  obtain ⟨_,-,h⟩ := Option.bind_eq_some_iff.mp h
  simp only [List.modifyHead_cons,Nat.cast_one,Int.ediv_one] at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  rw [← Option.some.inj h] at mem
  obtain ⟨⟨q,i⟩,hq,mem⟩ := List.mem_flatMap.mp mem
  have grid : (List.foldr (fun (a : Axis) (qs : List (List Nat)) => qs.flatMap fun q => (List.range ((a.box + a.step - 1) / a.step)).map (· :: q))
      [[]] [⟨K,1,128,1⟩,⟨rows,K,64,1⟩,⟨1,0,1,1⟩]) = (List.range 8192).map fun i => [i%128,i/128,0] := by
    simp only [List.foldr_cons,List.foldr_nil]
    exact places
  rw [grid] at hq
  have at_ := List.mk_mem_zipIdx_iff_getElem?.mp hq
  rw [List.getElem?_map] at at_
  obtain ⟨i',hi,eq⟩ := Option.map_eq_some_iff.mp at_
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hi
  simp only [List.getElem_range] at eq
  rw [List.length_range] at lt
  subst eq
  obtain ⟨e,he,eq⟩ := List.mem_map.mp mem
  obtain rfl : e = 0 := by simpa using he
  obtain ⟨val,place⟩ := Prod.mk.inj eq
  have pitch : (operand base rows K 64).pitch = 128 := by simp [Tmap.pitch,operand]
  unfold operand at pitch
  simp only [pitch,Nat.add_sub_cancel,Nat.div_one,Nat.mul_one,Nat.add_zero] at place val
  have same : i = 128*r+c := by
    rw [show sh + i/128*128 + i%128 = sh+i by omega] at place
    have shift := swizzled_shift (x := i) al
    rw [Nat.mul_comm 16] at shift
    have := congrArg swizzled (Nat.add_left_cancel (shift.symm.trans place))
    rwa [swizzled_twice,swizzled_twice] at this
  subst same
  rw [← val,show (128*r+c)%128 = c by omega,show (128*r+c)/128 = r by omega]
  simp only [List.zip_cons_cons,List.zip_nil_right,List.map_cons,List.map_nil,List.all_cons,List.all_nil,List.sum_cons,List.sum_nil]
  by_cases inside : m+r < rows ∧ k+c < K
  · rw [ite_eq_left inside,ite_eq_left (by simp; omega)]
    simp only [Option.map_some,Option.some.injEq]
    have a : ((k : Int) + (c : Nat)).toNat = k+c := by omega
    have b : ((m : Int) + (r : Nat)).toNat = m+r := by omega
    simp only [Nat.mul_one,Nat.mul_zero,Nat.add_zero,a,b]; ring
  rw [ite_eq_right inside,ite_eq_right (by simp; omega)]
  rfl

end Lachesis.Gemm.Result
