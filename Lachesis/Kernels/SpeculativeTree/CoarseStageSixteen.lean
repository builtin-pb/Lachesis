import Kernels.SpeculativeTree.CoarseStageBlocks

/-! # Sixteen chunks at a time, PCs 148–198 -/

namespace Lachesis.SpeculativeTree.CoarseStage
open Front Flow

variable {S : Launches} {n : Nat} {calls : Nat → Batch}
    (H : History S programs n calls) {t : S.Thread} (ht : t.1.val%3 = 2)
    {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
    (ok : Reads (S:=S) (calls (t.1.val/3)) t allow) (lead : t.2.2.val = 0)
    {k j c : Nat} {rs : List (Nat × Record)}

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

-- The same mask as Llama4RoutingNext.and_high.
private theorem high {x : Nat} (hx : x ≤ 512) :
    AluOp.apply (.and 32) [x,4294967280] = x-x%16 := by
  change (x &&& 4294967280) % 2^32 = _
  have e : x &&& 4294967280 = ((x >>> 4) &&& (2^28-1)) <<< 4 := by
    rw [show (4294967280 : Nat) = (2^28-1) <<< 4 by decide]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
    by_cases hi : 4 ≤ i <;> simp [hi]
  rw [e,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  omega

def neg (z : Nat) := (2^32-z)%2^32

theorem negative {z : Nat} (hz : z ≤ 512) : AluOp.apply (.neg 32) [z] = neg z := by
  change ((-(z : Int)) % 2^32).toNat = _
  unfold neg
  omega

theorem advance {a d : Nat} (ha : a ≤ 512) (hd : d ≤ a) :
    AluOp.apply (.add 32) [neg a,d] = neg (a-d) := by
  rw [a_add]
  unfold neg
  omega

theorem more {z : Nat} (hz : z ≤ 512) :
    AluOp.apply (.setp .ne 32 false) [neg z,0] = ind (0 < z) := by
  rw [a_ne]
  unfold neg ind
  split <;> split <;> omega

include H ht in
theorem enter16 (P : T.Walk k k 148 1 (common (calls (t.1.val/3)) t) []) :
    let x := calls (t.1.val/3)
    T.Walk k (k+14) 162 1 (group16 x t 0 0 (neg (x.chunks-x.chunks%16))) [] := by
  let x := calls (t.1.val/3)
  let m := x.chunks
  have h := H.final_text (t:=t) ht
  have hlo : 32 ≤ m := (H.inputs t.1).chunks.1
  have hm : m ≤ 512 := (H.inputs t.1).width.2.2
  have P := P.alu (ns:=[m,0]) (w:=0) h rfl rfl rfl rfl rfl
    (by rw [a_eq]; exact ind_zero (by omega))
  have P := P.alu (ns:=[0]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.branch (w:=0) h rfl rfl rfl
  have P := P.alu (ns:=[m,15]) (w:=m%16) h rfl rfl rfl rfl rfl (a_low (k:=4) rfl (by decide))
  have P := P.alu (ns:=[m,16]) (w:=0) h rfl rfl rfl rfl rfl
    (by rw [a_ltu]; exact ind_zero (by omega))
  have P := P.alu (ns:=[0]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.alu (ns:=[0]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.branch (w:=0) h rfl rfl rfl
  have P := P.alu (ns:=[1036]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.alu (ns:=[1036,32]) (w:=1068) h rfl rfl rfl rfl rfl rfl
  have P := P.alu (ns:=[m,4294967280]) h rfl rfl rfl rfl rfl (high hm)
  have P := P.alu (ns:=[m-m%16]) h rfl rfl rfl rfl rfl (negative (by omega))
  have P := P.alu (ns:=[0]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.alu (ns:=[0]) h rfl rfl rfl rfl rfl (a_mov _)
  exact P.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

include H ht ok lead in
theorem through16 (P : T.Walk k k 148 1 (common (calls (t.1.val/3)) t) [])
    (d : Nat) (hd : d ≤ (calls (t.1.val/3)).chunks / 16) :
    let x := calls (t.1.val/3)
    let r := x.chunks-x.chunks%16-16*d
    ∃ rs, T.Walk k (k+14+37*d) (if 0 < r then 162 else 199) 1
      (group16 x t (16*d) (16*d) (neg r)) rs ∧
      rs.map Prod.snd = (List.range (16*d)).map (fetched x t 0) := by
  let x := calls (t.1.val/3)
  let m := x.chunks
  have h := H.final_text (t:=t) ht
  have hlo : 32 ≤ m := (H.inputs t.1).chunks.1
  have hm : m ≤ 512 := (H.inputs t.1).width.2.2
  change d ≤ m / 16 at hd
  dsimp only
  induction d with
  | zero =>
    rw [Nat.mul_zero,Nat.sub_zero,ite_eq_left (show 0 < m-m%16 by omega)]
    exact ⟨[],enter16 H ht P,rfl⟩
  | succ d ih =>
    let c := 16*d
    let r := m-m%16-c
    have hstep : 16 ≤ r := by unfold r c; omega
    have hr : r ≤ 512 := by unfold r; omega
    have hc : c+16 ≤ m := by unfold c; omega
    obtain ⟨rs,P,prev⟩ := ih (by omega)
    rw [ite_eq_left (show 0 < r by omega)] at P
    obtain ⟨rs',P,vis⟩ := block16 H (t:=t) ht ok lead hc P prev
    have P := P.alu (ns:=[c,16]) (w:=c+16) h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt (by omega))
    have P := P.alu (ns:=[neg r,16]) h rfl rfl rfl rfl rfl (advance hr hstep)
    have P := P.alu (ns:=[1068+4*c,64]) (w:=1068+4*(c+16)) h rfl rfl rfl rfl rfl
      (by rw [a_add]; omega)
    have P := P.alu (ns:=[neg (r-16),0]) h rfl rfl rfl rfl rfl (more (by omega))
    have P := P.branch (w:=ind (0 < r-16)) h rfl rfl rfl
    have Q := P.keep (group16 x t (c+16) (c+16) (neg (r-16)))
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    rw [Nat.mul_succ 16,Nat.mul_succ 37,← Nat.sub_sub,← Nat.add_assoc]
    refine ⟨_,?_,vis⟩
    by_cases hpos : 0 < r-16
    · rw [ind_one hpos,ite_eq_right (by decide : (1:Nat) ≠ 0)] at Q
      rw [ite_eq_left hpos]
      exact Q
    · rw [ind_zero hpos,ite_eq_left rfl] at Q
      rw [ite_eq_right hpos]
      exact Q

end Lachesis.SpeculativeTree.CoarseStage
