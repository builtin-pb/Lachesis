import Kernels.SparseAttention.MemoryInput

/-! # Fixed bands in the swizzled address

Each 128-byte line retains the stage, strip and gather warp. -/

namespace Lachesis.SparseAttention.Memory.Input
open Front Progress Layout

variable {k : KLaunch} {r p I i j u g c z l y e s b : Nat} {rot : Bool}

theorem bands (hs : s < 3) (hj : j < 64) (he : e < 512) (hy : y < 2)
    (eq : z = kv s j e y) : z < 196608 ∧ z/65536=s ∧ e/64=z/8192%8 ∧ j/16=z/2048%4 ∧
      j/4%4=z/512%4 ∧ z/32768%2=e/256 := by
  subst z
  rw [kv,ite_eq_left he]
  have := sw_line (.inl rfl) (65536*s + 8192*(e/64) + 128*j + 2*(e%64) + y)
  omega

theorem strip (hi : i < (Box.Head.q rot).strips)
    (hit : sm c z ∈ (Box.Head.q rot).bank b ((I+1)%3) i) :
    c = b ∧ ((z < 196608 ∧ rot = false ∧ z/65536 = (I+1)%3 ∧ i = z/8192%8) ∨
      (196608 ≤ z ∧ rot = true ∧ i = z/4096%2)) := by
  obtain ⟨cta,j,hj,e,he,y,hy,h,hm,hq⟩ := bank_byte hi hit
  refine ⟨cta,?_⟩
  cases rot with
  | false =>
    obtain ⟨lo,eq,bit,_⟩ := bands (by omega) hj (hm.mpr rfl) hy h
    exact .inl ⟨lo,rfl,eq,hq.symm.trans bit⟩
  | true =>
    have lo : 512 ≤ e := Nat.le_of_not_gt fun lt => by cases hm.mp lt
    rw [kv,ite_eq_right (by omega)] at h
    have := sw_line (.inr rfl) (196608 + 4096*((e-512)/32) + 64*j + 2*(e%32) + y)
    change i < 2 at hi
    change (e-512)/32 = i at hq
    exact .inr ⟨by omega,rfl,by omega⟩

theorem key_band (hs : s < 3) (hi : i < 18) (hit : sm c z ∈ keys b s i) :
    c = b ∧ ((z < 196608 ∧ 2 ≤ i ∧ z/65536 = s ∧ z/32768%2 = (i-2)/8) ∨
      (196608 ≤ z ∧ i < 2)) := by
  obtain ⟨cta,_,hj,_,he,_,hy,h,hm,hq⟩ := keys_byte hi hit
  refine ⟨cta,?_⟩
  by_cases large : 2 ≤ i
  · obtain ⟨lo,eq,_,_,_,bit⟩ := bands hs hj (hm.mpr large) hy h
    exact .inl ⟨lo,large,eq,bit.trans (hq large)⟩
  · subst z
    exact .inr ⟨(rotary_range hj (by omega) he hy).1,by omega⟩

theorem copy (hi : i < 18) (hit : sm c z ∈ keys b ((I+1)%3) i) :
    Kind k r p I z (8*I+1) (queryTime I i) (queryPos p i) (.tcCp true) := by
  refine .copy hi ?_
  rcases (key_band (by omega) hi hit).2 with ⟨a,b,c,_⟩|h
  · exact .inl ⟨a,b,c⟩
  · exact .inr h

theorem key (hj : j < tiles k r) (hi : i < 18) (hit : sm c z ∈ keys b ((I+j)%3) i) :
    Kind k r p I z (8*(I+j)+3) (scoreTime (I+j) i) (scorePos (I+j) i) (.mma 400 (64,128) true) :=
  .key hj hi (key_band (by omega) hi hit).2

theorem value (hj : j < tiles k r) (hu : u < 2) (hi : i < 4) (hit : sm c z ∈ vals b ((I+j)%3) u i) :
    Kind k r p I z (8*(I+j)+3) (Job.pv k ⟨r,p,I⟩ j) (block 229552 (I+j+1) (2*i+u))
      (.mma (128*u) (64,256) true) := by
  obtain ⟨_,_,hl,_,he,_,hy,h,_⟩ := value_byte hi hu hit
  obtain ⟨lo,eq,_⟩ := bands (by omega) hl he hy h
  exact .value hj hu hi ⟨lo,eq⟩

end Lachesis.SparseAttention.Memory.Input
#print axioms Lachesis.SparseAttention.Memory.Input.bands
