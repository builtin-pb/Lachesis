import Kernels.SpeculativeTree.CoarseStageChoice

/-! # Each failed test visits one more maximum, PCs 267–286 -/

namespace Lachesis.SpeculativeTree.CoarseStage
open Front Flow
open Lachesis.Float (f32)
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
    (H : History S programs n calls) {t : S.Thread} (ht : t.1.val%3 = 2)
    {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
    (ok : Reads (S:=S) (calls (t.1.val/3)) t allow) (lead : t.2.2.val = 0)
    {k j c y : Nat} {rs : List (Nat × Record)}

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

include H ht ok lead

theorem miss (hc : c < (calls (t.1.val/3)).chunks)
    (P : T.Walk k j 275 1 (looked (calls (t.1.val/3)) t y c) rs) :
    let x := calls (t.1.val/3)
    T.Walk k (j+12) (if c+1 < x.chunks then 267 else 287) 1 (candidate x t y (c+1) (2^32-1))
      (rs ++ [(j+2,fetched x t 2 c)]) := by
  let x := calls (t.1.val/3)
  let b := t.2.1.val
  let m := x.chunks
  let z := plane x b 2 c
  let v := best x b c
  let present := (AluOp.setp .ne 32 false).apply [z,4294967295]
  let valid := (AluOp.setp .lt 32 true).apply [z,x.vocab]
  let temp := (AluOp.selp).apply [z,v,valid]
  have h := H.final_text (t:=t) ht
  have hm : m ≤ 512 := (H.inputs t.1).width.2.2
  change c < m at hc
  have P := P.alu (ns:=[5132]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.alu (ns:=[5132,4*c]) (w:=5132+4*c) h rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt (by omega))
  have P := fetch H (t:=t) ht ok lead (s:=2) (c:=c) (l:=216) (a:=.disp 215 32 0) P rfl rfl
    (disp32 (p:=5132+4*c) rfl (by omega) (by omega)) (by decide) hc
  have P := P.alu (ns:=[z,4294967295]) (w:=present) h rfl rfl rfl rfl rfl rfl
  have P := P.alu (ns:=[z,x.vocab]) (w:=valid) h rfl rfl rfl rfl rfl rfl
  have P := P.alu (ns:=[z,v,valid]) (w:=temp) h rfl rfl rfl rfl rfl rfl
  have P := P.alu (ns:=[temp,v,present]) (w:=best x b (c+1)) h rfl rfl rfl rfl rfl
    (select_best (H.inputs t.1).chunks.2.2.2 b c)
  have P := P.alu (ns:=[c,1]) (w:=c+1) h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt (by omega))
  have P := P.alu (ns:=[c+1,m]) (w:=ind (c+1 < m)) h rfl rfl rfl rfl rfl (by
    rw [a_ne]
    unfold ind
    split <;> split <;> omega)
  have P := P.alu (ns:=[2^32-1]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.alu (ns:=[pref x b (c+1)]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.branch (w:=ind (c+1 < m)) h rfl rfl rfl
  have Q := P.keep (candidate x t y (c+1) (2^32-1))
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  change T.Walk k (j+12) (if c+1 < m then 267 else 287) 1 _ _
  by_cases he : c+1 < m
  · rw [ind_one he,ite_eq_right (by decide : (1:Nat) ≠ 0)] at Q
    rw [ite_eq_left he]
    exact Q
  · rw [ind_zero he,ite_eq_left rfl] at Q
    rw [ite_eq_right he]
    exact Q

theorem misses (hy : f32.ex false y = f32.ex false (scaled (calls (t.1.val/3)) t.2.1.val))
    (P : T.Walk k k 267 1 (candidate (calls (t.1.val/3)) t y 0 (2^32-1)) [])
    (i : Nat) (hi : i ≤ limit (calls (t.1.val/3)) t.2.1.val) :
    let x := calls (t.1.val/3)
    ∃ rs, T.Walk k (k+20*i) (if i < x.chunks then 267 else 287) 1
       (candidate x t y i (2^32-1)) rs ∧ rs.map Prod.snd = searched x t i := by
  dsimp only
  induction i with
  | zero =>
    rw [ite_eq_left (lt_of_lt_of_le (by decide) (H.inputs t.1).chunks.1)]
    exact ⟨[],P,rfl⟩
  | succ i ih =>
    have hm := lt_of_lt_of_le (show i < limit (calls (t.1.val/3)) t.2.1.val from hi)
      (limit_le _ _)
    obtain ⟨rs,P,vis⟩ := ih (by omega)
    rw [ite_eq_left hm] at P
    have P := choose H ht ok lead hy hm P
    dsimp only at P
    rw [ite_eq_right (before_limit hi)] at P
    have Q := miss H ht ok lead hm P
    rw [Nat.mul_succ,← Nat.add_assoc]
    refine ⟨_,Q,?_⟩
    simp only [List.map_append,List.map_cons,List.map_nil,vis,searched,List.range_succ,
      List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_assoc,List.cons_append,
      List.nil_append]


theorem search (hy : f32.ex false y = f32.ex false (scaled (calls (t.1.val/3)) t.2.1.val))
    (P : T.Walk k k 267 1 (candidate (calls (t.1.val/3)) t y 0 (2^32-1)) []) :
    let x := calls (t.1.val/3)
    let b := t.2.1.val
    ∃ j rs, j ≤ k+10248 ∧ T.Walk k j 287 1
      (candidate x t y (limit x b) ((crossing x b).getD (2^32-1))) rs ∧
      rs.map Prod.snd = searched x t (limit x b) ++ (crossing x b).toList.map (fetched x t 1) := by
  let x := calls (t.1.val/3)
  let b := t.2.1.val
  let z := limit x b
  have hz : z ≤ 512 := (limit_le x b).trans (H.inputs t.1).width.2.2
  obtain ⟨rs,P,vis⟩ := misses H ht ok lead hy P z le_rfl
  change T.Walk k (k+20*z) (if z < x.chunks then 267 else 287) 1
    (candidate x t y z (2^32-1)) rs at P
  change ∃ j rs, j ≤ k+10248 ∧ T.Walk k j 287 1
    (candidate x t y z ((crossing x b).getD (2^32-1))) rs ∧
    rs.map Prod.snd = searched x t z ++ (crossing x b).toList.map (fetched x t 1)
  cases he : crossing x b with
  | none =>
    have heq : z = x.chunks := by unfold z limit; rw [he]; rfl
    rw [ite_eq_right (by omega)] at P
    refine ⟨k+20*z,rs,by omega,P,?_⟩
    rw [vis]
    exact (List.append_nil _).symm
  | some i =>
    have heq : z = i := by unfold z limit; rw [he]; rfl
    have hc : z < x.chunks := heq.symm ▸ crossing_lt he
    have hit : test x b z := heq.symm ▸ List.find?_some he
    rw [ite_eq_left hc] at P
    have Q := choose H ht ok lead hy hc P
    dsimp only at Q
    rw [ite_eq_left hit] at Q
    rw [Option.getD_some,←heq]
    refine ⟨k+20*z+8,_,by omega,
      Q.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,?_⟩
    rw [List.map_append,vis]
    rfl

end Lachesis.SpeculativeTree.CoarseStage
