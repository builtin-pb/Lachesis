import Kernels.SpeculativeTree.CoarseStageTail

/-! # Final up to three scalar adds, PCs 243–252 -/

namespace Lachesis.SpeculativeTree.CoarseStage
open Front Flow
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
    (H : History S programs n calls) {t : S.Thread} (ht : t.1.val%3 = 2)
    {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
    (ok : Reads (S:=S) (calls (t.1.val/3)) t allow) (lead : t.2.2.val = 0)
    {k j c : Nat} {rs : List (Nat × Record)}

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def totalRegs (x : Batch) (t : S.Thread) : Regs :=
  (116,pref x t.2.1.val x.chunks)::common x t

include H ht ok lead

theorem through1 (hc : c = (calls (t.1.val/3)).chunks - (calls (t.1.val/3)).chunks%4)
    (hn : (calls (t.1.val/3)).chunks%4 ≠ 0)
    (P : T.Walk k j 243 1
      (ready (calls (t.1.val/3)) t c 178 ((calls (t.1.val/3)).chunks%4)) rs)
    (prev : rs.map Prod.snd = (List.range c).map (fetched (calls (t.1.val/3)) t 0))
    (i : Nat) (hi : i ≤ (calls (t.1.val/3)).chunks%4) :
    let x := calls (t.1.val/3)
    let r := x.chunks%4-i
    ∃ rs', T.Walk k (j+4+6*i) (if 0 < r then 247 else 253) 1
      (group1 x t (c+i) (c+i) (neg r)) rs' ∧
      rs'.map Prod.snd = (List.range (c+i)).map (fetched x t 0) := by
  let x := calls (t.1.val/3)
  let m := x.chunks
  have h := H.final_text (t:=t) ht
  have hm : m ≤ 512 := (H.inputs t.1).width.2.2
  change c = m-m%4 at hc
  change m%4 ≠ 0 at hn
  change i ≤ m%4 at hi
  change ∃ rs', T.Walk k (j+4+6*i) (if 0 < m%4-i then 247 else 253) 1
    (group1 x t (c+i) (c+i) (neg (m%4-i))) rs' ∧
    rs'.map Prod.snd = (List.range (c+i)).map (fetched x t 0)
  induction i with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,Nat.sub_zero,ite_eq_left (show 0 < m%4 by omega)]
    have P := P.alu (ns:=[c,2]) h rfl rfl rfl rfl rfl (shift (by omega))
    have P := P.alu (ns:=[1036]) h rfl rfl rfl rfl rfl (a_mov _)
    have P := P.alu (ns:=[1036,4*c]) (w:=1036+4*c) h rfl rfl rfl rfl rfl
      (Nat.mod_eq_of_lt (by omega))
    have P := P.alu (ns:=[m%4]) h rfl rfl rfl rfl rfl (negative (by omega))
    exact ⟨_,P.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,prev⟩
  | succ i ih =>
    obtain ⟨_,P,vis⟩ := ih (by omega)
    rw [ite_eq_left (by omega)] at P
    obtain ⟨rs',P,vis⟩ := block1 H (t:=t) ht ok lead (c:=c+i) (by change c+i+1 ≤ m; omega) P vis
    let r := m%4-i
    have P := P.alu (ns:=[1036+4*(c+i),4]) (w:=1036+4*(c+(i+1))) h rfl rfl rfl rfl rfl
      (by rw [a_add]; omega)
    have P := P.alu (ns:=[neg r,1]) h rfl rfl rfl rfl rfl
      (advance (by unfold r; omega) (by unfold r; omega))
    have P := P.alu (ns:=[neg (r-1),0]) h rfl rfl rfl rfl rfl (more (by unfold r; omega))
    have P := P.branch (w:=ind (0 < r-1)) h rfl rfl rfl
    have Q := P.keep (group1 x t (c+(i+1)) (c+(i+1)) (neg (r-1)))
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    rw [Nat.mul_succ 6,← Nat.sub_sub,← Nat.add_assoc (j+4)]
    refine ⟨rs',?_,vis⟩
    by_cases hpos : 0 < r-1
    · rw [ind_one hpos,ite_eq_right (by decide : (1:Nat) ≠ 0)] at Q
      rw [ite_eq_left hpos]
      exact Q
    · rw [ind_zero hpos,ite_eq_left rfl] at Q
      rw [ite_eq_right hpos]
      exact Q

theorem gather (P : T.Walk k k 148 1 (common (calls (t.1.val/3)) t) []) :
    let x := calls (t.1.val/3)
    ∃ j rs, j ≤ k+1280 ∧ T.Walk k j 253 1 (totalRegs x t) rs ∧
      rs.map Prod.snd = (List.range x.chunks).map (fetched x t 0) := by
  let x := calls (t.1.val/3)
  let m := x.chunks
  have h := H.final_text (t:=t) ht
  have hm : m ≤ 512 := (H.inputs t.1).width.2.2
  obtain ⟨rs,P,vis⟩ := through16 H ht ok lead P (m/16) le_rfl
  rw [show (calls (t.1.val/3)).chunks-(calls (t.1.val/3)).chunks%16-16*(m/16) = 0 by
    change m-m%16-16*(m/16) = 0; omega,ite_eq_right (by decide : ¬ 0 < (0:Nat))] at P
  have P := P.alu (ns:=[m%16,0]) (w:=ind (m%16=0)) h rfl rfl rfl rfl rfl
    (by rw [a_eq,Nat.mod_eq_of_lt (show m%16 < 2^32 by omega),Nat.mod_eq_of_lt (show 0 < 2^32 by decide)])
  have P := P.branch (w:=ind (m%16=0)) h rfl rfl rfl
  have Q := P.keep (ready x t (16*(m/16)) 117 (m%16))
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  change ∃ j rs, j ≤ k+1280 ∧ T.Walk k j 253 1 (totalRegs x t) rs ∧
    rs.map Prod.snd = (List.range m).map (fetched x t 0)
  by_cases h16 : m%16=0
  · rw [ind_one h16,ite_eq_right (by decide : (1:Nat) ≠ 0)] at Q
    rw [show 16*(m/16)=m by omega] at Q vis
    exact ⟨k+14+37*(m/16)+2,rs,by omega,
      Q.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,vis⟩
  rw [ind_zero h16,ite_eq_left rfl] at Q
  obtain ⟨j8,r8,h8,P,vis⟩ := tail8 H ht ok lead (c:=16*(m/16))
    (by change _ = m-m%16; omega) h16 Q vis
  by_cases e8 : m%8=0
  · have eq : (calls (t.1.val/3)).chunks%8 = 0 := e8
    rw [ite_eq_left eq,eq,Nat.sub_zero] at P
    rw [eq,Nat.sub_zero] at vis
    exact ⟨j8,r8,by omega,P.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,vis⟩
  rw [ite_eq_right (show (calls (t.1.val/3)).chunks%8 ≠ 0 from e8)] at P
  obtain ⟨j4,r4,h4,P,vis⟩ := tail4 H ht ok lead rfl e8 P vis
  by_cases e4 : m%4=0
  · have eq : (calls (t.1.val/3)).chunks%4 = 0 := e4
    rw [ite_eq_left eq,eq,Nat.sub_zero] at P
    rw [eq,Nat.sub_zero] at vis
    exact ⟨j4,r4,by omega,P.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,vis⟩
  rw [ite_eq_right (show (calls (t.1.val/3)).chunks%4 ≠ 0 from e4)] at P
  obtain ⟨r1,P,vis⟩ := through1 H ht ok lead rfl e4 P vis (m%4) le_rfl
  have em : (calls (t.1.val/3)).chunks = m := rfl
  rw [em,Nat.sub_self,ite_eq_right (by decide : ¬ 0 < (0:Nat)),show m-m%4+m%4=m by omega] at P
  rw [em,show m-m%4+m%4=m by omega] at vis
  exact ⟨j4+4+6*(m%4),r1,by omega,P.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,vis⟩

end Lachesis.SpeculativeTree.CoarseStage
