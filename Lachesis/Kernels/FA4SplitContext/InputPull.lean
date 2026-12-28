import Kernels.FA4SplitContext.CorrMarked
import Kernels.FA4SplitContext.CorrDistribution
import Kernels.FA4SplitContext.W15Seen

/-! # The transpose uses seven speculative rows and one guarded row -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Transpose
open Front Flow Prepare Tile Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {x i j m s g d k n o a' : Nat}
  {w e z : H.E} {v : Val} {B : Block c}

variable {r : Record} {act : Entry Location} {Z : Packed}
open Block

private theorem picked (hr : (H.runs t)[i]?=some r) (shape : act.shape m r)
    (mem : act ∈ B.distribution p.ℓ t.2.1.val t.2.2.val s Z)
    {fp : List Location} (ev : H.X.ev e=.own t (t,i) k (.acc ⟨fp,.read .weak .ret v⟩)) :
    ∃ a<8, ∃ b<4, act=readAt t s a b Z := by
  obtain ⟨_,hr',in_⟩ := W15.Check.occurs ev
  cases hr.symm.trans hr'
  have no {g} (load : act ∈ B.emit p.ℓ t.2.2.val s g Z) : False := by
    simp only [Block.emit,List.mem_cons,List.not_mem_nil,or_false] at load
    rcases load with rfl|rfl|rfl|rfl <;>
      simp only [Block.stripe,pairOut] at shape <;> simp [shape] at in_
  have skip {g} (load : act ∈ B.later p.ℓ t.2.2.val s g Z) : False := by
    unfold Block.later at load
    split at load
    · exact no load
    simp at load
  simp only [Block.distribution,List.append_assoc,List.mem_append] at mem
  rcases mem with load|first|bad|bad|bad|bad|bad|bad|bad
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp load
    have bound := List.mem_range.mp ha
    refine ⟨a%7+1,by omega,a/7,by omega,?_⟩
    unfold readAt readPC
    rw [if_neg (by omega),show 7*(a/7)+(a%7+1-1)=a by omega]
  · unfold Block.firstRow at first
    split at first
    · have deferred := (List.mem_append.mp first).resolve_right no
      simp only [Block.deferred,List.mem_cons,List.not_mem_nil,or_false] at deferred
      rcases deferred with rfl|rfl|rfl|rfl
      · exact ⟨0,by decide,3,by decide,rfl⟩
      · exact ⟨0,by decide,2,by decide,rfl⟩
      · exact ⟨0,by decide,1,by decide,rfl⟩
      exact ⟨0,by decide,0,by decide,rfl⟩
    simp at first
  all_goals exact (skip bad).elim

theorem pickup (hr : (H.runs t)[i]?=some r) (shape : act.shape m r)
    (mem : act ∈ B.distribution p.ℓ t.2.1.val t.2.2.val s Z)
    {fp : List Location} (ev : H.X.ev e=.own t (t,i) k (.acc ⟨fp,.read .weak .ret v⟩)) :
    ∃ a<8, ∃ b<4, ∃ d<2, act.pc=readPC s a b ∧ k=0 ∧
      fp=shared t.2.1.val (pull t.2.2.val s a b+8*d) 8 := by
  obtain ⟨a,ha,b,hb,rfl⟩ := picked hr shape mem ev
  obtain ⟨_,_,rfl⟩ := shape
  obtain ⟨_,_,same,raw⟩ := H.own ev
  cases same
  rw [ownAt,hr,Option.bind_some] at raw
  obtain ⟨row,hi,hj⟩ := Option.bind_eq_some_iff.mp raw
  have small := (List.getElem?_eq_some_iff.mp hi).1
  simp only [List.length_cons,List.length_nil] at small
  obtain rfl : k=0 := by omega
  simp only [List.getElem?_cons_zero,Option.some.injEq] at hi
  subst row
  have which := List.mem_of_getElem? hj
  simp only [List.mem_cons,List.not_mem_nil,or_false,Ev.acc.injEq,Access.mk.injEq] at which
  rcases which with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact ⟨_,ha,_,hb,0,by decide,rfl,rfl,rfl⟩
  exact ⟨_,ha,_,hb,1,by decide,rfl,rfl,rfl⟩

end Lachesis.FA4SplitContext.Corr.Fix.Transpose
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Transpose.pickup
