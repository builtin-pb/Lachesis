import Kernels.SparseAttention.SharedOStart
import Kernels.SparseAttention.SharedORow
import Kernels.SparseAttention.SharedOThrough

/-! # Lifting the local turn proof to any partially executed instruction -/

namespace Lachesis.SparseAttention.Memory.Panel
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {x y j i r p I : Nat} {q : Tree} {R : Rec}

namespace Checks

private theorem response (more : Checks H t (rowEnd x y) q) :
    Checks H t (rowEnd x y) (Tree.response t.1 p t.2 j q) := by
  refine wait rfl (read ?_ (fun _ _ => arrive rfl rfl (.inr (by decide)) more))
  intro l h c z peer hit
  obtain rfl := List.mem_singleton.mp h
  obtain ⟨u,_,eq⟩ := List.mem_map.mp hit
  have := (Loc.byte.inj eq).2.2
  unfold Soft.PeerByte at peer
  omega

private theorem stop : Checks H t (rowEnd x y) (Tree.softExit t) := by
  have bye : Checks H t (base x y) Tree.exit :=
    record (by simp) (by intro; constructor <;> simp [Chunk,Bulk,Quiet,Named.Mark,Bell])
      (by simp [Accesses,Spot]) (fun _ => trivial) .done
  refine drain ?_
  split
  · exact meeting (by intro u v b st; split <;> simp <;> rintro rfl <;> simp [Named.arrival]) fun _ _ => bye
  · exact bye

private theorem rows {xs : List Nat} (hw : wp t < 4) (jobs : Jobs k r xs)
    (here : ∀ {w q L}, Visit k r p I xs w q L → AtRow H t w q L) :
    Checks H t (rowEnd (2*I) (I+5*p)) (Tree.softRows t r p I xs) := by
  induction jobs generalizing p I with
  | stop _ _ =>
    rw [Tree.softRows]
    exact row hw (here .here) (response stop)
  | next _ ans _ _ ih =>
    rw [Tree.softRows]
    refine row hw (here .here) (response ?_)
    rw [ans]
    exact ih (fun v => here (.later ans v))

theorem program (H : History k d) (hw : wp t < 4) :
    Checks H t (rowEnd 0 0) (Tree.program t (tasks k H.runs t.1)) := by
  refine prologue ?_
  rw [Tree.dispatch,ite_eq_left hw]
  exact param (rows (p := 0) (I := 0) hw (H.setup.tasks_jobs H.issued.2.2 _) (fun v => v))

end Checks

theorem here (clock : Bank.Clock H) (hw : wp t < 4)
    (past : H.Past t i) (hr : (H.runs t)[i]? = some R) (nonempty : R ≠ ⟨[],[]⟩) :
    ∃ s c tick, Holds H t i c s ∧ Prior H t i c ∧ Report H t s tick R := by
  obtain ⟨_,script⟩ := H.scripts t
  obtain ⟨_,_,_,_,x,path,node⟩ := script.locate past hr nonempty
  obtain rfl := node.2.2.1.symm
  obtain ⟨s,c,h,pr,rep⟩ := through clock (Checks.program H hw) path hr node
  exact ⟨s,c,_,h,pr,rep⟩

theorem reset (clock : Bank.Clock H) (hw : wp t < 4)
    (tick : H.AtTick t i (.arrive 229560 p t.2)) :
    Closed (H.runs t) i ∧ Sent (H.runs t) i .drained := by
  obtain ⟨_,_,_,_,_,path,hr,node,op⟩ := tick
  obtain ⟨s,c,h,_,rep⟩ := through clock (Checks.program H hw) path hr node
  obtain ⟨clear,drained⟩ := rep.reset p op
  exact ⟨h.close clear,drained ▸ h.sent⟩

end Lachesis.SparseAttention.Memory.Panel
#print axioms Lachesis.SparseAttention.Memory.Panel.here
