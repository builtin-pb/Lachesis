import Kernels.SpeculativeTree.CoarseStageSixteen

/-! # The optional groups of eight and four remaining chunks, PCs 201–242 -/

namespace Lachesis.SpeculativeTree.CoarseStage
open Front Flow

variable {S : Launches} {n : Nat} {calls : Nat → Batch}
    (H : History S programs n calls) {t : S.Thread} (ht : t.1.val%3 = 2)
    {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
    (ok : Reads (S:=S) (calls (t.1.val/3)) t allow) (lead : t.2.2.val = 0)
    {k j c : Nat} {rs : List (Nat × Record)}

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def ready (x : Batch) (t : S.Thread) (c p rem : Nat) : Regs :=
  (116,pref x t.2.1.val c)::(119,c)::(p,rem)::common x t

include H ht ok lead

theorem tail8 (hc : c = (calls (t.1.val/3)).chunks - (calls (t.1.val/3)).chunks%16)
    (hn : (calls (t.1.val/3)).chunks%16 ≠ 0)
    (P : T.Walk k j 201 1
      (ready (calls (t.1.val/3)) t c 117 ((calls (t.1.val/3)).chunks%16)) rs)
    (prev : rs.map Prod.snd = (List.range c).map (fetched (calls (t.1.val/3)) t 0)) :
    let x := calls (t.1.val/3)
    let z := x.chunks-x.chunks%8
    ∃ j' rs', j' ≤ j+25 ∧ T.Walk k j' (if x.chunks%8=0 then 253 else 226) 1
      (ready x t z 157 (x.chunks%8)) rs' ∧
      rs'.map Prod.snd = (List.range z).map (fetched x t 0) := by
  let x := calls (t.1.val/3)
  let m := x.chunks
  have h := H.final_text (t:=t) ht
  have hm : m ≤ 512 := (H.inputs t.1).width.2.2
  change c = m-m%16 at hc
  change m%16 ≠ 0 at hn
  change ∃ j' rs', j' ≤ j+25 ∧ T.Walk k j' (if m%8=0 then 253 else 226) 1
    (ready x t (m-m%8) 157 (m%8)) rs' ∧ rs'.map Prod.snd = (List.range (m-m%8)).map (fetched x t 0)
  have P := P.alu (ns:=[m,7]) (w:=m%8) h rfl rfl rfl rfl rfl (a_low (k:=3) rfl (by decide))
  have P := P.alu (ns:=[m%16,8]) (w:=ind (m%16 < 8)) h rfl rfl rfl rfl rfl
    (by rw [a_ltu,Nat.mod_eq_of_lt (show m%16 < 2^32 by omega),Nat.mod_eq_of_lt (show 8 < 2^32 by decide)])
  have P := P.branch (w:=ind (m%16 < 8)) h rfl rfl rfl
  by_cases less : m%16 < 8
  · rw [ind_one less,ite_eq_right (by decide : (1:Nat) ≠ 0)] at P
    rw [ite_eq_right (by omega),show m-m%8 = c by omega]
    exact ⟨j+3,rs,by omega,P.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,prev⟩
  rw [ind_zero less,ite_eq_left rfl] at P
  have P := P.alu (ns:=[c,2]) h rfl rfl rfl rfl rfl (shift (by omega))
  have P := P.alu (ns:=[1036]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.alu (ns:=[1036,4*c]) (w:=1036+4*c) h rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt (by omega))
  have Q := P.keep (group8 x t c c) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨rs',P,vis⟩ := block8 H (t:=t) ht ok lead (c:=c) (by change c+8 ≤ m; omega) Q prev
  have P := P.alu (ns:=[c,8]) (w:=c+8) h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt (by omega))
  have P := P.alu (ns:=[m%8,0]) (w:=ind (m%8=0)) h rfl rfl rfl rfl rfl
    (by rw [a_eq,Nat.mod_eq_of_lt (show m%8 < 2^32 by omega),Nat.mod_eq_of_lt (show 0 < 2^32 by decide)])
  have P := P.branch (w:=ind (m%8=0)) h rfl rfl rfl
  have Q := P.keep (ready x t (c+8) 157 (m%8)) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  rw [show m-m%8 = c+8 by omega]
  refine ⟨j+25,rs',le_rfl,?_,vis⟩
  by_cases he : m%8=0
  · rw [ind_one he,ite_eq_right (by decide : (1:Nat) ≠ 0)] at Q
    rw [ite_eq_left he]
    exact Q
  · rw [ind_zero he,ite_eq_left rfl] at Q
    rw [ite_eq_right he]
    exact Q

theorem tail4 (hc : c = (calls (t.1.val/3)).chunks - (calls (t.1.val/3)).chunks%8)
    (hn : (calls (t.1.val/3)).chunks%8 ≠ 0)
    (P : T.Walk k j 226 1
      (ready (calls (t.1.val/3)) t c 157 ((calls (t.1.val/3)).chunks%8)) rs)
    (prev : rs.map Prod.snd = (List.range c).map (fetched (calls (t.1.val/3)) t 0)) :
    let x := calls (t.1.val/3)
    let z := x.chunks-x.chunks%4
    ∃ j' rs', j' ≤ j+17 ∧ T.Walk k j' (if x.chunks%4=0 then 253 else 243) 1
      (ready x t z 178 (x.chunks%4)) rs' ∧
      rs'.map Prod.snd = (List.range z).map (fetched x t 0) := by
  let x := calls (t.1.val/3)
  let m := x.chunks
  have h := H.final_text (t:=t) ht
  have hm : m ≤ 512 := (H.inputs t.1).width.2.2
  change c = m-m%8 at hc
  change m%8 ≠ 0 at hn
  change ∃ j' rs', j' ≤ j+17 ∧ T.Walk k j' (if m%4=0 then 253 else 243) 1
    (ready x t (m-m%4) 178 (m%4)) rs' ∧ rs'.map Prod.snd = (List.range (m-m%4)).map (fetched x t 0)
  have P := P.alu (ns:=[m,3]) (w:=m%4) h rfl rfl rfl rfl rfl (a_low (k:=2) rfl (by decide))
  have P := P.alu (ns:=[m%8,4]) (w:=ind (m%8 < 4)) h rfl rfl rfl rfl rfl
    (by rw [a_ltu,Nat.mod_eq_of_lt (show m%8 < 2^32 by omega),Nat.mod_eq_of_lt (show 4 < 2^32 by decide)])
  have P := P.branch (w:=ind (m%8 < 4)) h rfl rfl rfl
  by_cases less : m%8 < 4
  · rw [ind_one less,ite_eq_right (by decide : (1:Nat) ≠ 0)] at P
    rw [ite_eq_right (by omega),show m-m%4 = c by omega]
    exact ⟨j+3,rs,by omega,P.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,prev⟩
  rw [ind_zero less,ite_eq_left rfl] at P
  have P := P.alu (ns:=[c,2]) h rfl rfl rfl rfl rfl (shift (by omega))
  have P := P.alu (ns:=[1036]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.alu (ns:=[1036,4*c]) (w:=1036+4*c) h rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt (by omega))
  have Q := P.keep (group4 x t c c) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨rs',P,vis⟩ := block4 H (t:=t) ht ok lead (c:=c) (by change c+4 ≤ m; omega) Q prev
  have P := P.alu (ns:=[c,4]) (w:=c+4) h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt (by omega))
  have P := P.alu (ns:=[m%4,0]) (w:=ind (m%4=0)) h rfl rfl rfl rfl rfl
    (by rw [a_eq,Nat.mod_eq_of_lt (show m%4 < 2^32 by omega),Nat.mod_eq_of_lt (show 0 < 2^32 by decide)])
  have P := P.branch (w:=ind (m%4=0)) h rfl rfl rfl
  have Q := P.keep (ready x t (c+4) 178 (m%4)) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  rw [show m-m%4 = c+4 by omega]
  refine ⟨j+17,rs',le_rfl,?_,vis⟩
  by_cases he : m%4=0
  · rw [ind_one he,ite_eq_right (by decide : (1:Nat) ≠ 0)] at Q
    rw [ite_eq_left he]
    exact Q
  · rw [ind_zero he,ite_eq_left rfl] at Q
    rw [ite_eq_right he]
    exact Q

end Lachesis.SpeculativeTree.CoarseStage
