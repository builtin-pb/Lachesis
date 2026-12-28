import Kernels.FA4SplitContext.CScanLocal
import Kernels.FA4SplitContext.CScanOrigin

/-! # Only the two explicit output stores can write global memory

The argument covers records issued after the first incorrect reply,
including a step taken with filled-in registers after an unset failure.
-/

namespace Lachesis.FA4SplitContext.CScan
open Front Flow Exec

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  (H : History c S p f a) (ht : t.1.val = 2)
  {w i : H.E} {q : S.Thread × Nat} {k : Nat} {y : Ev (Option Nat × Loc)}
  {l : Option Nat × Loc}

include H ht

theorem unit_not_global {b : Access (Option Nat × Loc) H.E .unit}
    (event : H.X.ev w = .unit i b) (issue : H.X.ev i = .own t q k y)
    (writes : H.X.Writes w) (atW : H.X.In w l) (space : H.X.space l = .global) :
    False := by
  obtain ⟨name,_,_,hn,_⟩ := H.graph
  obtain ⟨u,n,d,j,r,b0,_,hr,hb0,hi,hb⟩ := Prog.unit_name hn event
  obtain ⟨_,_,_,hi',_⟩ := Prog.own_name hn issue
  have same : u = t := by cases hi.symm.trans hi'; rfl
  subst u
  obtain ⟨_,run⟩ := H.issued.1 t
  obtain ⟨_,_,_,step,_⟩ := issues_at run hr
  obtain ⟨_,_,_,_,localOnly⟩ := placement H ht step
  simp only [Access.mk.injEq] at hb
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hb0
  simp only [Writes,acc?,event,Option.any_some] at writes
  rw [← Warp.writes_mapR name,hb.2,Warp.writes_mapR] at writes
  rw [In,fp_unit event,hb.1] at atW
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp atW
  rw [H.graph.space] at space
  exact localOnly b0
    (List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩)
    writes u hu space

theorem «global» (event : H.X.ev w = .own t q k y)
    (writes : H.X.Writes w) (atW : H.X.In w l) (space : H.X.space l = .global) :
    ∃ r s z g sem width ptr vs, Next (S.prog.env t) s r z ∧
      (S.prog.env t).code[s.pc]? = some (g,.st sem (.sp .global) width ptr vs) ∧
      ∃ i j : Nat, q = (t,i) ∧ (H.runs t)[i]? = some r ∧ (r.own[k]?).bind (·[j]?) = some y ∧
      ∃ s₀, At (fun _ => True) s₀ 19 0 (loaded c t.2.2.val t.2.1.val) ∧
        Issues (S.prog.env t) s₀ (((H.runs t).drop 21).take (i-21)) s := by
  obtain ⟨i,j,rfl,hx⟩ := H.own event
  obtain ⟨r,hr,he⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨s₀,_,at₀,le,run⟩ := loaded_before H ht event writes
  have tail : ((H.runs t).drop 21)[i-21]? = some r := by
    rw [List.getElem?_drop,Nat.add_sub_of_le le]
    exact hr
  obtain ⟨s,z,pre,step,_⟩ := issues_at run tail
  obtain ⟨g,op,code,off,_⟩ := placement H ht step
  rcases off with ⟨sem,width,ptr,vs,rfl⟩ | quiet
  · exact ⟨r,s,z,g,sem,width,ptr,vs,step,code,i,j,rfl,hr,he,s₀,at₀,pre⟩
  exfalso
  cases y with
  | acc b =>
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp he
    simp only [Writes,acc?,event,Option.any_some,Warp.writes_mapR] at writes
    rw [In,fp_own event] at atW
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp atW
    rw [H.graph.space] at space
    exact quiet b
      (List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩)
      writes u hu space
  | _ => simp [Writes,acc?,event] at writes

end Lachesis.FA4SplitContext.CScan

#print axioms Lachesis.FA4SplitContext.CScan.global
#print axioms Lachesis.FA4SplitContext.CScan.unit_not_global
