import Kernels.SparseAttention.BankMeet
import Kernels.SparseAttention.Prologue

/-! # Reserved columns, allocation handle and seed words -/

namespace Lachesis.SparseAttention.Bank
open Front

variable {boot : Prop} {k : KLaunch} {runs : Thread k → List Rec} {t : Thread k} {q : Tree} {pc c : Nat}

private theorem atHandle {l : Loc} {wr : Bool} (hl : l ∈ handle c) : Safe l wr True := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  rw [List.mem_range] at hj
  intro a p he
  unfold sm at he
  cases he
  unfold Cell Slot Mask Soft.PeerByte
  exact ⟨by omega,by omega,.inr (.inr (.inl ⟨trivial,by omega⟩))⟩

private theorem Stages.one {fp : List Loc} {op : Op Empty .thread} (h : Clean fp) :
    Stages boot [[.acc ⟨fp,op⟩]] := by
  intro st hs a ha l hl
  obtain rfl := List.mem_singleton.mp hs
  cases List.mem_singleton.mp ha
  exact (h _ hl).weaken

namespace Checks

private theorem alloc (more : Checks True runs t q) : Checks True runs t (Tree.alloc t pc q) := by
  refine bare rfl ?_ (fun _ _ => more)
  rintro m u v _ ⟨rfl,_⟩
  refine .idle (Stages.meet ?_)
  unfold Tree.allocTail
  refine Stages.append ?_ (by simp [Stages,Safe,sm])
  split
  · refine Stages.append (s := [_]) (by simp [Stages,Safe,sm]) ?_
    refine Stages.append (s := [_]) (Stages.one Clean.rect) ?_
    refine Stages.append (s := [_]) ?_ (by simp [Stages,Safe,sm])
    intro st hs a ha l hl
    obtain rfl := List.mem_singleton.mp hs
    cases List.mem_singleton.mp ha
    exact atHandle hl
  · simp [Stages]

private theorem pair {fp gp : List Loc} {a b : Op Empty .thread} (h : Clean fp) (g : Clean gp) :
    Stages boot [[.acc ⟨fp,a⟩,.acc ⟨gp,b⟩]] := by
  intro st hs x hx l hl
  obtain rfl := List.mem_singleton.mp hs
  rcases List.mem_cons.mp hx with he|he
  · cases he
    exact (h _ hl).weaken
  · cases List.mem_singleton.mp he
    exact (g _ hl).weaken

theorem dealloc (more : Checks boot runs t q) : Checks boot runs t (Tree.dealloc t pc q) := by
  refine meeting ?_ (fun _ _ => more)
  intro u v
  split
  · exact pair (by simp [Clean,Safe,sm]) (Clean.rect (c := t.1) (i := 0) (m := 128) (n := 512))
  · simp [Stages]

private theorem reserve (more : Checks True runs t q) : Checks True runs t (Tree.reserve t q) := by
  refine alloc (barWarp (read ?_ (fun _ _ => meeting ?_ (fun _ _ => more))))
  · intro fp h l hl
    obtain rfl := List.mem_singleton.mp h
    exact atHandle hl
  · intro u v
    split <;> simp [Stages,Safe,sm]

private theorem publish {ws : List (Nat × MbCount)} (ok : ∀ w ∈ ws, Word w.1)
    (more : Checks boot runs t q) : Checks boot runs t (Tree.publish t pc ws q) := by
  apply elect
  split
  · induction ws with
    | nil => exact fence more
    | cons w ws ih =>
      exact record (fun _ => .fresh (w := w) (ok w (.head _)))
        (ih (fun _ h => ok _ (.tail _ h)))
  · exact more

theorem prologue (more : Checks True runs t q) : Checks True runs t (Tree.prologue t q) := by
  refine shfl (shfl ?_)
  unfold Tree.prepare
  split
  · exact reserve (bar more)
  split
  · exact publish (by unfold Word; decide) (bar more)
  split
  · exact publish (by unfold Word; decide) (bar more)
  · exact bar more

end Checks
end Lachesis.SparseAttention.Bank
#print axioms Lachesis.SparseAttention.Bank.Checks.prologue
