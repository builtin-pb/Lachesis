import Kernels.SpeculativeTree.ChunkTrace
import Kernels.SpeculativeTree.LoopFloat
import Kernels.SpeculativeTree.FPAdd

/-! # NaNs cannot reach a sum

The maximum with +0 yields a word between +0 and +∞ inclusive. The
operands of a shuffle add occur in reverse order from the left-to-right
tree. On these inputs the result word is unique in either order. -/

namespace Lachesis.SpeculativeTree.Chunk
open Lachesis.Float
set_option maxRecDepth 4096
variable {a b w : Nat}

theorem sum_word (ha : a ≤ 0x7f800000) (hb : b ≤ 0x7f800000) :
    fp .add a b ≤ 0x7f800000 ∧ fp .add a b = fp .add b a ∧
    ∀ w, add.gives [a,b] w → w = fp .add a b := by
  have he : ∃ e, (f32.ex false a).add .rn (f32.ex false b) = e ∧
      (f32.ex false b).add .rn (f32.ex false a) = e ∧
      ∃ v ≤ 0x7f800000, f32.round .rn false false e = some v := by
    rcases ha.eq_or_lt with rfl | ha <;> rcases hb.eq_or_lt with rfl | hb
    · exact ⟨.inf false,rfl,rfl,0x7f800000,le_rfl,rfl⟩
    · obtain ⟨n,e,h⟩ := unsigned_ex hb
      rw [h]; exact ⟨.inf false,rfl,rfl,0x7f800000,le_rfl,rfl⟩
    · obtain ⟨n,e,h⟩ := unsigned_ex ha
      rw [h]; exact ⟨.inf false,rfl,rfl,0x7f800000,le_rfl,rfl⟩
    obtain ⟨n,e,h⟩ := unsigned_sum_ex ha hb
    obtain ⟨v,hv⟩ := Fmt.round_fin (f:=f32) (.inr rfl) (e:=.num false n 1 e) rfl
    refine ⟨_,h,?_,v,unsigned_round hv,hv⟩
    rw [← h]
    obtain ⟨i,p,hi⟩ := unsigned_ex ha
    obtain ⟨j,q,hj⟩ := unsigned_ex hb
    rw [hi,hj,Ex.add,Ex.add,min_comm q p]
    dsimp only
    rw [add_comm (Ex.over false j _ _)]
  obtain ⟨e,h,h',v,hv,hr⟩ := he
  have r : fp .add a b = v := fp_round (op:=.add) (by
    change f32.round .rn false false ((f32.ex false a).add .rn (f32.ex false b)) = _
    rw [h,hr])
  rw [r]
  refine ⟨hv,?_,fun w hw => f32_scalar hw ?_⟩
  · symm
    apply fp_round
    change f32.round .rn false false ((f32.ex false b).add .rn (f32.ex false a)) = _
    rw [h',hr]
  · change f32.round .rn false false ((f32.ex false a).add .rn (f32.ex false b)) = _
    rw [h,hr]

theorem sum_zero (ha : a ≤ 0x7f800000) : fp .add 0 a = a := by
  rcases ha.eq_or_lt with rfl | h
  · rfl
  exact add_exact (by decide : 0 < 0x7f800000) h h (by rw [show value 0 = 0 from f32_zero,zero_add])

theorem balanced_le {r : Nat → Nat} (h : ∀ z, r z ≤ 0x7f800000) (n i : Nat) :
    balanced r n i ≤ 0x7f800000 := by
  induction n generalizing i with
  | zero => exact h i
  | succ n ih =>
    rw [balanced]
    exact (sum_word (ih i) (ih _)).1

private theorem pick_pos (n : Nat) (e : ℤ) :
    (Ex.num false n 1 e).pick true false (f32.ex false 0) = .num false n 1 e := by
  change (Ex.num false n 1 e).pick true false (.num false 0 1 (-149)) = _
  simp only [Ex.pick,Ex.cmp,Ex.over,Bool.false_eq_true,↓reduceIte,one_mul,mul_one,
    zero_mul,Int.ofNat_zero]
  split <;> first | rfl | simp_all [compare_lt_iff_lt]
  rename_i h
  exact (not_lt.mpr (by positivity) h).elim

private theorem pick_neg (n : Nat) (e : ℤ) :
    (Ex.num true n 1 e).pick true false (f32.ex false 0) = f32.ex false 0 := by
  change (Ex.num true n 1 e).pick true false (.num false 0 1 (-149)) = _
  simp only [Ex.pick,Ex.cmp,Ex.over,Bool.false_eq_true,↓reduceIte,one_mul,mul_one,
    zero_mul,Int.ofNat_zero,neg_one_mul]
  split <;> first | rfl | simp_all [compare_gt_iff_gt]
  rename_i h
  exact (not_lt.mpr (by positivity) h).elim

private theorem pick_word (a : Nat) : ∃ w ≤ 0x7f800000,
    f32.round .rn false false ((f32.ex false a).pick true false (f32.ex false 0)) = some w := by
  cases he : f32.ex false a with
  | nan => exact ⟨0,by decide,rfl⟩
  | inf s =>
    cases s
    · exact ⟨0x7f800000,le_rfl,rfl⟩
    · exact ⟨0,by decide,rfl⟩
  | num s n d e =>
    have hf : (f32.ex false a).fin := by rw [he]; rfl
    obtain ⟨_,_,_,he'⟩ := ex_num hf
    rw [he] at he'
    cases he'
    cases s
    · rw [pick_pos]
      have hr := round_back hf
      rw [he] at hr
      exact ⟨_,unsigned_round hr,hr⟩
    · rw [pick_neg]
      exact ⟨0,by decide,rfl⟩

theorem pick_le (a : Nat) : fp (.pick true false 2) a 0 ≤ 0x7f800000 := by
  obtain ⟨w,hw,hr⟩ := pick_word a
  rw [fp_round (op:=.pick true false 2) (a:=a) (b:=0) hr]
  exact hw

theorem pick_gives (ha : f32.ex false a = f32.ex false b)
    (h : (AluOp.flt (.pick true false 2) f32 1 .rn false false).gives [a,0] w) :
    w = fp (.pick true false 2) b 0 := by
  obtain ⟨_,_,hr⟩ := pick_word b
  rw [fp_round (op:=.pick true false 2) (a:=b) (b:=0) hr]
  apply f32_scalar h
  change f32.round .rn false false ((f32.ex false a).pick true false (f32.ex false 0)) = _
  rw [ha,hr]

theorem pick_id (ha : a ≤ 0x7f800000) : fp (.pick true false 2) a 0 = a := by
  rcases ha.eq_or_lt with rfl | lt
  · rfl
  obtain ⟨n,e,h⟩ := unsigned_ex lt
  apply fp_round
  change f32.round .rn false false ((f32.ex false a).pick true false (f32.ex false 0)) = _
  rw [h,pick_pos,←h,round_back (unsigned_fin lt).1,Nat.mod_eq_of_lt (by omega)]

theorem residual_le (t : Tree) (w : Walk) (v z : Nat) :
    residual t w v z ≤ 0x7f800000 := by
  unfold residual
  split
  · exact pick_le _
  · exact Nat.zero_le _

end Lachesis.SpeculativeTree.Chunk
