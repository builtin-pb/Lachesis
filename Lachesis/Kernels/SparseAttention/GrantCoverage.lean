import Kernels.SparseAttention.GrantBell
import Kernels.SparseAttention.HangTurn
import Kernels.SparseAttention.BankClock

/-! # A partial consumer prefix up to return contains each row's final product wait -/

namespace Lachesis.SparseAttention.Grant
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i m n : Nat} {tree last : Tree} {ps qs : List Point} {x : Point} {z : Job}
    {rs : List Rec} {ts : List (Option Tree.Item)} {r : Rec}

private theorem early (h : Stops x (ps ++ qs)) (none : bells .all qs = []) :
    x ∈ ps := by
  obtain ⟨as,bs,split,ne⟩ := h
  induction ps generalizing as with
  | nil =>
    rw [List.nil_append] at split
    rw [split,bells_append,show x :: bs = [x] ++ bs by rfl,bells_append] at none
    simp [ne] at none
  | cons a ps ih =>
    cases as with
    | nil =>
      obtain ⟨rfl,_⟩ := List.cons.inj split
      exact .head _
    | cons b as =>
      obtain ⟨_,eq⟩ := List.cons.inj split
      exact .tail _ (ih as eq)

private theorem cut (course : Course H t m ps tree)
    (path : (Tree.plan (env k d t)).Path m tree rs ts n last)
    (hit : ∀ (j : Nat) r, rs[j]? = some r → (H.runs t)[i+j]? = some r) :
    ∃ ls ys, ps = ls ++ ys ∧ ops ls = ticks ts ∧
      Named.turn (H.runs t) t.1 .all (i+rs.length) =
        Named.turn (H.runs t) t.1 .all i + (bells .all ls).length := by
  induction path generalizing ps i with
  | nil => exact ⟨[],ps,rfl,rfl,rfl⟩
  | skip h _ _ => cases h
  | @does m q r tg m' q' rs ts n last h _ ih =>
    have step := hit 0 r rfl
    have after : ∀ (j : Nat) r, rs[j]? = some r → (H.runs t)[i+1+j]? = some r := by
      intro j y hj
      rw [show i+1+j = i+(j+1) by omega]
      exact hit (j+1) _ hj
    rw [List.length_cons,show i+(rs.length+1) = i+1+rs.length by omega]
    cases tg with
    | none =>
      obtain ⟨rfl,rfl,rfl⟩ := h
      obtain ⟨ls,ys,e,o,k⟩ := ih course after
      rw [Named.no_turn step (fun _ _ h => by cases h.1)] at k
      exact ⟨ls,ys,e,o,k⟩
    | some u =>
      obtain ⟨a,child,rfl,node,good,rfl,rfl⟩ := h
      obtain rfl := node.2.2.1.symm
      cases course with
      | step pt rule more =>
        obtain ⟨ls,ys,e,o,k⟩ := ih (more _ u step node good) after
        refine ⟨pt.toList ++ ls,ys,by rw [e,List.append_assoc],?_,?_⟩
        · rw [ops_append,o]
          simp only [ticks,List.filterMap_cons,Option.bind_some,node.2.1,rule.tick]
          cases pt with
          | none => rfl
          | some z => cases z with | mk _ kind => cases kind <;> rfl
        · have emitted := rule.effect _ _ _ node.2.2.2 (.inl good.1)
          rw [k,Emission.turn step emitted,bells_append,List.length_append,Nat.add_assoc,Nat.add_zero]

theorem coverage (clock : Bank.Clock H) (hw : wp t = 3) (mem : z ∈ work k H.runs t.1)
    (hr : (H.runs t)[i]? = some r) (past : H.Past t i) (hf : Free r) :
    ∃ l < i, H.AtTick t l (.wait (229464+8*((z.endTile k-1)%3)) ((z.endTile k-1)/3+1)) := by
  obtain ⟨_,script⟩ := H.scripts t
  obtain ⟨_,_,_,_,_,path,_⟩ := script.locate past hr
    (by rintro rfl; exact (Plain.empty (c := t.1)).noFree hf)
  have len := (List.getElem?_eq_some_iff.mp hr).1
  obtain ⟨ls,ys,split,eq,upto⟩ := cut (i := 0) (clock.course t) path (by
    intro j u e
    rw [Nat.zero_add]
    rw [List.getElem?_take] at e
    split at e
    · exact e
    · contradiction)
  rw [Nat.zero_add,List.length_take,min_eq_left len.le,returned (by omega) past hr hf,
    show Named.turn (H.runs t) t.1 .all 0 = 0 by rfl,Nat.zero_add] at upto
  have final := ends hw mem
  have all := bell_count H hw
  rw [split] at final all
  rw [bells_append,List.length_append,upto] at all
  have rest : (bells .all ys).length = 0 := by omega
  have done := early final (by simpa using rest)
  have ht : MbOp.wait (229464+8*((z.endTile k-1)%3)) ((z.endTile k-1)/3+1) ∈ ops ls :=
    List.mem_filterMap.mpr ⟨received k z,done,rfl⟩
  rw [eq] at ht
  obtain ⟨x,hx,he⟩ := List.mem_filterMap.mp ht
  cases x with
  | none => contradiction
  | some u =>
    obtain ⟨l,hl⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨hit,e,_,_,pre,_⟩ := Tree.position path hl
    rw [List.getElem?_take] at hit
    split at hit
    · rename_i low
      rw [List.take_take,min_eq_left low.le] at pre
      exact ⟨l,low,_,_,_,_,_,pre,hit,⟨rfl,rfl,rfl,e⟩,he⟩
    · contradiction

end Lachesis.SparseAttention.Grant
#print axioms Lachesis.SparseAttention.Grant.coverage
