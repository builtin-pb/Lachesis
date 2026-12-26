import Kernels.TopkMask.Decision
import Kernels.TopkMask.Tape
import Kernels.TopkMask.RadixReset

/-! # Decomposing the last meeting and reset

The leader's reply and the value actually read from the shared flag
are independent until the execution's memory orders connect them. -/

namespace Lachesis.TopkMask.Reset
open Front

variable {S : Launches}

def bins (t : S.Thread) : Actions :=
  if t.2.2.val < 256 then
    (List.range 3).map fun j =>
      (778+j, Action.writes .weak [stateWord t (4 * t.2.2.val + 1024*j)] [0])
  else []

def released (t : S.Thread) : Actions :=
  if t.2.2.val = 0 then
    [(785, ⟨[[.fence (.thread .acqRel .gpu)]], []⟩),
     (787, Action.writes (.strong .release .gpu) [stateWord t 3080] [0])]
  else []

def wrote (t : S.Thread) (phase : Nat) (ticket : Told × Pick) : Actions :=
  if t.2.2.val = 0 then
    let old := (ticket.1.own 0).loaded 4 (ticket.2.num 0)
    [(761, ⟨[[.fence (.thread .acqRel .gpu)]], []⟩),
     (763, Action.add (stateWord t 3080) 1 (ticket.1.own 0) true),
     (767, Action.writes .weak [flag t] [resetFlag old (3*(phase+1))]),
     (768, ⟨[[.fence (.thread .acquire .gpu)]], []⟩)]
  else []

def clears (reply : Told × Pick) : Prop :=
  AluOp.apply (.setp .eq 32 true) [(reply.1.own 0).loaded 4 (reply.2.num 0),0] = 0

instance (reply : Told × Pick) : Decidable (clears reply) := by
  unfold clears
  infer_instance

def ending (t : S.Thread) (m : Nat) (reply : Told × Pick) (last : Told) : Actions :=
  [(770,Action.reads [flag t] reply.1)] ++
  (if clears reply then bins t ++ Bar.item t Site.cleared (m+2) last ++ released t else []) ++
  [(788,⟨[[.exit]], []⟩)]

def Finish (t : S.Thread) (phase m : Nat) (xs : Actions) : Prop :=
  ∃ v ticket w reply last, xs = Bar.item t Site.last m v ++ wrote t phase ticket ++
    Bar.item t Site.flag (m+1) w ++ ending t m reply last

private theorem released_eq (t : S.Thread) (m : Nat) (o : Replies) :
    release t m o = released t ++ [(788,⟨[[.exit]], []⟩)] := by
  dsimp only [release,released]
  split <;> rfl

private theorem clear_cut (t : S.Thread) (m : Nat) (o : Replies) :
    Cut (clear t m o) (bins t ++ Bar.item t Site.cleared m (o 0).1 ++ released t ++
      [(788,⟨[[.exit]], []⟩)]) := by
  have step := Bar.cut t Site.cleared m (release t) o
  rw [released_eq] at step
  have eq : clear t m o = bins t ++ Bar.sync (S.prog.env t) Site.cleared (release t) m o := by
    dsimp only [clear,bins]
    split <;> rfl
  rw [eq]
  simpa only [List.append_assoc] using Cut.front (bins t) step

private theorem check_cut (t : S.Thread) (m : Nat) (o : Replies) :
    Cut (check t (m+1) o) (Bar.item t Site.flag (m+1) (o 0).1 ++ ending t m (o 1) (o 2).1) := by
  refine (Bar.cut t Site.flag (m+1) _ o).trans (Cut.front _ ?_)
  let next := fun i => o (i+1+1)
  change Cut ([(770, Action.reads [flag t] (o 1).1)] ++
    (if clears (o 1) then clear t else leave) (m+2) next) _
  rw [ending, List.append_assoc]
  refine Cut.front _ ?_
  split
  · exact clear_cut t (m+2) next
  · exact Cut.refl _

private theorem wrote_eq (t : S.Thread) (phase m : Nat) (o : Replies) :
    ∃ s, (if t.2.2.val = 0 then announce t (3*(phase+1)) else check t) m o =
      wrote t phase (o 0) ++ check t m s := by
  rw [wrote]
  split
  · refine ⟨fun i => o (i+1),?_⟩
    have wrap (v : Nat) : Action.writes .weak [flag t] [v % 2^32] =
        Action.writes .weak [flag t] [v] := by
      simp [Action.writes]
    simp only [announce, Script.put, Script.ask, resetFlag, wrap]
    rfl
  · exact ⟨o,rfl⟩

theorem finish_cut (t : S.Thread) (phase m : Nat) (o : Replies) :
    ∃ xs, Finish t phase m xs ∧ Cut (finish t phase m o) xs := by
  let s := fun i => o (i+1)
  obtain ⟨w, hw⟩ := wrote_eq t phase (m+1) s
  refine ⟨_,⟨(o 0).1,s 0,(w 0).1,w 1,(w 2).1,rfl⟩,(Bar.cut t Site.last m _ o).trans ?_⟩
  rw [show (if t.2.2.val = 0 then announce t (3*(phase+1)) else check t)
    (m+1) (fun i => o (i+1)) = _ from hw]
  simpa only [List.append_assoc] using Cut.front (Bar.item t Site.last m (o 0).1)
    (Cut.front (wrote t phase (s 0)) (check_cut t m w))

end Lachesis.TopkMask.Reset
#print axioms Lachesis.TopkMask.Reset.finish_cut
