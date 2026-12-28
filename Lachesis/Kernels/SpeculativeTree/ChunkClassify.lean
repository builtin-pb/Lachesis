import Kernels.SpeculativeTree.ChunkPlace
import Kernels.SpeculativeTree.ChunkInstruction
import Kernels.SpeculativeTree.Param

/-! # The partition after mapping launch addresses into the execution

Only allocation bytes move under the host memory map. All the other
bytes retain their issuing launch's index. -/

namespace Lachesis.SpeculativeTree.History
open Front Exec
variable {S : Launches} {n : Nat} {calls : Nat → Batch} (H : History S programs n calls) {e : H.E} {l : Location}

inductive ByteCase (H : History S programs n calls) (e : H.E) : Location → Prop where
  | heap {m b} : ByteCase H e ((none,.heap m b))
  | param {κ : Fin S.launches.length} {p : Var} {b} (hp : p ∈ S.launches[κ].d.params) :
      ByteCase H e (some κ.val,.byte p.name none b)
  | shared {κ : Fin S.launches.length} {c name b}
      (hc : H.X.originCta e = (κ.val,c)) (k : κ.val%3 = 1 ∨ κ.val%3 = 2) :
      ByteCase H e (some κ.val,.byte name (some (c,none)) b)
  | sync {t : S.Thread} (hc : H.X.originCta e = (t.1.val,t.2.1.val)) :
      ByteCase H e (some t.1.val,.bar t.2.1.val 0)
  | meet {κ : Fin S.launches.length} {c w μ m} (hc : H.X.originCta e = (κ.val,c)) :
      ByteCase H e (some κ.val,.meet c w μ m)

theorem shape (ni : ¬H.X.IsInit e) (mem : H.X.IsMemOp e) :
    ∃ t : S.Thread, ∃ i k a, H.X.ev e = .own t (t,i) k (.acc a) ∧ Private.Shape (S := S) t a := by
  cases he : H.X.ev e with
  | init => exact (ni ⟨_,_,he⟩).elim
  | unit f a =>
    obtain ⟨_,_,_,hn,_⟩ := H.graph
    obtain ⟨u,n,d,q,r,x,_,hr,hx,-⟩ := Prog.unit_name hn he
    rw [H.noUnits u n r hr] at hx
    simp at hx
  | own t q k x =>
    obtain ⟨i,j,rfl,hx⟩ := H.own he
    cases x <;> try (simp [IsMemOp,Reads,Writes,acc?,he] at mem; done)
    exact ⟨t,i,k,_,rfl,Private.access H hx⟩

theorem case_of (ni : ¬H.X.IsInit e) (mem : H.X.IsMemOp e) (hit : H.X.In e l) :
    H.ByteCase e l := by
  obtain ⟨t,i,k,a,ev,kind⟩ := H.shape ni mem
  have here : H.X.originCta e = (t.1.val,t.2.1.val) := by
    rw [originCta,ev]
    exact H.graph.own_cta ev
  rw [In,fp_own ev,Ev.fp] at hit
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hit
  rcases kind with ⟨_,look⟩|sync|⟨μ,m,meet⟩
  · obtain ⟨w,al,n,hw,loc⟩ := look u hu
    rw [History.locate] at loc
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp loc
    cases Private.resolve H hw hx with
    | heap =>
      rw [Launches.byte_heap (List.getElem?_eq_getElem t.1.isLt)]
      exact .heap
    | param p =>
      rw [Launches.byte_own (by intros; simp)]
      exact .param (κ := t.1) p
    | shared k =>
      rw [Launches.byte_own (by intros; simp)]
      exact .shared (κ := t.1) here k
  · rw [sync,List.mem_singleton,History.bar] at hu
    subst u
    rw [Launches.byte_own (by intros; simp)]
    exact .sync (t := t) here
  · rw [meet,List.mem_singleton,History.meet] at hu
    subst u
    rw [Launches.byte_own (by intros; simp)]
    exact .meet (κ := t.1) here

theorem own_space (κ : Fin S.launches.length) {v : Loc} (other : ∀ a b, v ≠ .heap a b) :
    H.X.space (some κ.val,v) = S.launches[κ].d.V.spaceOf v := by
  have h := Launches.space_byte κ v
  rw [Launches.byte_word κ other] at h
  rw [H.graph.space]
  exact h

theorem global_byte (ni : ¬H.X.IsInit e) (mem : H.X.IsMemOp e) (hit : H.X.In e l)
    (hg : H.X.space l = .global) : ∃ m b, l = (none,.heap m b) := by
  cases H.case_of ni mem hit with
  | heap => exact ⟨_,_,rfl⟩
  | @param κ _ _ p => rw [H.param_space κ p] at hg; cases hg
  | @shared κ | @meet κ => rw [H.own_space κ (by intros; simp)] at hg; cases hg
  | @sync t => rw [H.own_space t.1 (by intros; simp)] at hg; cases hg

end Lachesis.SpeculativeTree.History
#print axioms Lachesis.SpeculativeTree.History.global_byte
