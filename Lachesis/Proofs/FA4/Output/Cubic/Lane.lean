import Proofs.FA4.Output.Soft.Probability
import Proofs.FA4.Output.Statement
import Proofs.Kit.Value.Packed
import Proofs.Kit.Value.Select

/-!
# One lane of the emulated exponential

The argument may be next to an unspecified element. Projection through
each packed operation uses `packed_lane`, so its neighbour imposes no
premise. All three multiply-adds take the same fraction word.
-/

namespace Lachesis.FA4.Out.Softmax

open Lachesis.Float (f32 MaxInput packed_lane)

variable {i u x y p q : Nat}

theorem element_lt (x i : Nat) : element x i < 2^32 :=
  Nat.mod_lt _ (by decide : 0 < 2^32)

theorem element_dup (hi : i < 2) (hx : x < 2^32) : element (dup x) i = x :=
  (bits_cat hi hx hx).trans (ite_self ..)

private theorem mul_add {s : Set Nat} {a : Nat}
    (h : y ∈ (packed .fma).image [s,{x},{dup a}]) (hi : i < 2) (ha : a < 2^32) :
    ∃ z ∈ s, (single .fma).gives [element z i,element x i,a] (element y i) := by
  simp [AluOp.image,List.forall₂_cons_left_iff] at h
  obtain ⟨z,hz,hg⟩ := h
  refine ⟨z,hz,?_⟩
  simpa only [List.map_cons,List.map_nil,element,single,
    show bits (dup a) (32*i) 32 = a from element_dup hi ha] using packed_lane hg hi

/-- Project one lane directly from the expansion's graph image. -/
theorem Expand.lane (h : Expand u p q) (hi : i < 2) :
    ∃ l r e f a b y,
      (pick 2).gives [element u i,0xc2fe0000] l ∧
      (AluOp.flt .add f32 1 .rm false false).gives [l,0x4b400000] r ∧
      (single .sub).gives [r,0x4b400000] e ∧ (single .sub).gives [l,e] f ∧
      (single .fma).gives [0x3d9df09d,f,0x3e6906a4] a ∧
      (single .fma).gives [a,f,0x3f31f519] b ∧
      (single .fma).gives [b,f,0x3f800000] y ∧
      (if i = 0 then p else q) = Graph.shifted AluOp.apply id id r y := by
  obtain ⟨lo,high,r,e,f,y,hl,hh,hr,he,hf,hy,rfl,rfl⟩ := h
  obtain ⟨b,hb,hby⟩ := mul_add hy hi (by decide)
  obtain ⟨a,ha,hab⟩ := mul_add hb hi (by decide)
  obtain ⟨_,ha',ha⟩ := mul_add ha hi (by decide)
  rw [Set.mem_singleton_iff] at ha'
  subst_vars
  rw [element_dup hi (by decide : 0x3d9df09d < 2^32)] at ha
  let l := if i = 0 then lo else high
  have hclip : (pick 2).gives [element u i,0xc2fe0000] l := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact hl
    · exact hh
  have hc : bits (cat 32 high lo) (32*i) 32 = l :=
    bits_cat hi (AluOp.gives_f32_lt hl) (AluOp.gives_f32_lt hh)
  have hdup : bits (dup 0x4b400000) (32*i) 32 = 0x4b400000 := element_dup hi (by decide)
  refine ⟨l,element r i,element e i,element f i,element a i,element b i,element y i,
    hclip,?_,?_,?_,ha,hab,hby,?_⟩
  · simpa only [List.map_cons,List.map_nil,hc,hdup,element] using packed_lane hr hi
  · simpa only [List.map_cons,List.map_nil,hdup,element,single] using packed_lane he hi
  · simpa only [List.map_cons,List.map_nil,hc,element,single] using packed_lane hf hi
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl

set_option maxRecDepth 4096 in
theorem clip_value {l : Nat} (hw : x < 2^32) (hx : (f32.ex false x).fin = true)
    (h : (pick 2).gives [x,0xc2fe0000] l) :
    (f32.ex false l).fin = true ∧ val f32 l = max (val f32 x) (-127) := by
  have ym : MaxInput 0xc2fe0000 := ⟨by decide,.inl rfl⟩
  have xm : MaxInput x := ⟨hw,.inl hx⟩
  obtain ⟨_,hs,hmax⟩ := xm.single.two ym.single l ⟨[x,0xc2fe0000],.cons rfl (.cons rfl .nil),h⟩
  obtain ⟨hl,hle⟩ := hmax x (.inl rfl) hx
  have hv : val f32 0xc2fe0000 = -127 := by
    norm_num [val,Float.Ex.toRat,show f32.ex false 0xc2fe0000 = .num true 16646144 1 (-17) from rfl]
  rw [← hv]
  refine ⟨hl,le_antisymm ?_ (max_le hle (hmax 0xc2fe0000 (.inr rfl) rfl).2)⟩
  rcases hs with h|h
  · rw [Set.mem_singleton_iff.mp h]; exact le_max_left _ _
  · rw [Set.mem_singleton_iff.mp h]; exact le_max_right _ _

theorem horner_zero {f a b : Nat} (hz : f = 0 ∨ f = 0x80000000)
    (ha : (single .fma).gives [0x3d9df09d,f,0x3e6906a4] a)
    (hb : (single .fma).gives [a,f,0x3f31f519] b)
    (hy : (single .fma).gives [b,f,0x3f800000] y) : y = 0x3f800000 := by
  rcases hz with rfl | rfl
  all_goals
    have ea : a = 0x3e6906a4 := Float.scalar rfl ha
    subst a
    have eb : b = 0x3f31f519 := Float.scalar rfl hb
    subst b
    exact Float.scalar rfl hy

/-- Clipping −∞ to −127 gives zero residual and an exponent field of
zero. The mask is exact even for a single lane of the pair. -/
theorem Expand.masked (h : Expand u p q) (hi : i < 2) (hmi : element u i = 0xff800000) :
    (if i = 0 then p else q) = 0 := by
  obtain ⟨l,r,e,f,a,b,y,hl,hr,he,hf,ha,hb,hy,hw⟩ := h.lane hi
  rw [hmi] at hl
  have el : l = 0xc2fe0000 := Float.scalar rfl hl
  subst l
  have er : r = 0x4b3fff81 := Float.scalar rfl hr
  subst r
  have ee : e = 0xc2fe0000 := Float.scalar rfl he
  subst e
  have ef : f = 0 := Float.scalar rfl hf
  rw [hw,horner_zero (.inl ef) ha hb hy]
  rfl

#print axioms Expand.masked

end Lachesis.FA4.Out.Softmax
