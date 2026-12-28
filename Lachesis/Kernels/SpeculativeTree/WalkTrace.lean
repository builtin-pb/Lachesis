import Kernels.SpeculativeTree.EntryPath
import Kernels.SpeculativeTree.Loop
import Kernels.SpeculativeTree.Publish
import Kernels.SpeculativeTree.PathFacts
import Kernels.SpeculativeTree.ChunkTrace
import Kernels.AllReduce.Push.Trigger

/-! # The entire walk, from the stream prologue through explicit exit -/
namespace Lachesis.SpeculativeTree
open Front Lachesis.Flow

def walkWrites (x : Batch) (b : Nat) : List (Tensor × Nat × Nat) :=
  let w := Chunk.path x b
  [(Tensor.path,b*x.depth,x.row b 0)] ++ loopWrites x b 0 0 w ++
    published x b w.stop w.accepted.length

namespace History
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {t : S.Thread} {x : Batch} {k b : Nat}

inductive WalkEvent (x : Batch) (t : S.Thread) : Record → Prop
  | start : WalkEvent x t startWait
  | arg (p : Var) (v : Nat) : WalkEvent x t (argumentRead (S:=S) t.1 p 0 p.size (.num v))
  | input {r} (h : InputRead (S:=S) x t r) : WalkEvent x t r
  | store {a i v} (hb : request t < x.size) (hw : (a,i,v) ∈ walkWrites x (request t)) :
      WalkEvent x t (wordWrite (S:=S) x t a i v)
  | trigger (f) : WalkEvent x t ⟨[[.launchDependents f]],[]⟩
  | exit : WalkEvent x t ⟨[[.exit]],[]⟩

private theorem event_arg {j p l : Nat} {r}
    (h : (k,r) ∈ argEvents (S:=S) t.1 p j l) : WalkEvent x t r := by
  obtain ⟨_,_,e⟩ := List.mem_map.mp h
  cases e
  exact .arg _ _

private theorem event_open {r} (h : (k,r) ∈ walkEvents t) : WalkEvent x t r := by
  rcases List.mem_append.mp h with h|h
  · rcases List.mem_append.mp h with h|h
    · rcases List.mem_append.mp h with h|h
      · split at h
        · cases h
        cases List.mem_singleton.mp h; exact .start
      · exact event_arg h
    · exact event_arg h
  · exact event_arg h

variable (H : History S programs n calls)
  {T : Track (S.prog.env t) (Follows (S:=S) t.1 (Initial (S:=S) (calls (t.1.val/3)) t))}

include H in
private theorem path_end (ht : t.1.val%3 = 0)
    (hb : request t < (calls (t.1.val/3)).size)
    (p : T.Walk k k 22 0 (walkBranch t (calls (t.1.val/3))) []) :
    let x := calls (t.1.val/3)
    let b := request t
    let w := Chunk.path x b
    ∃ l rs, l ≤ k + 30 + 2^22 ∧ T.Walk k l 110 0 (afterLoop x b w.stop w.accepted.length) rs ∧
      Effects (S:=S) x t rs ([(Tensor.path,b*x.depth,x.row b 0)] ++ loopWrites x b 0 0 w) := by
  let x := calls (t.1.val/3)
  obtain ⟨j,rs,hj,q,e⟩ := H.walk_path ht hb p
  by_cases small : x.depth < 2
  · rw [ite_eq_left small,ite_eq_left small] at q
    have zero : x.depth-1 = 0 := by omega
    dsimp only
    simp only [Chunk.path,show (calls (t.1.val/3)).depth - 1 = 0 from zero,walk]
    exact ⟨j,rs,by omega,q,e⟩
  rw [ite_eq_right small,ite_eq_right small] at q
  obtain ⟨l,ss,hl,w,ef⟩ := H.loops ht hb (show 1 < x.depth by omega) q.resume
  exact ⟨l,_,by omega,q.join w,e.append ef⟩

include H in
theorem events (ht : t.1.val%3 = 0) (start : T.state 0 = (S.prog.env t).start) :
    let x := calls (t.1.val/3)
    ∃ l rs, l ≤ 2^23 ∧ T.Walk 0 l (S.prog.env t).code.length 0 [] rs ∧
      (∃ i, (i,⟨[[.exit]],[]⟩) ∈ rs) ∧ (∀ i r, (i,r) ∈ rs → WalkEvent x t r) ∧
      (request t < x.size → ∀ a i v, (a,i,v) ∈ walkWrites x (request t) →
        ∃ j, (j,wordWrite (S:=S) x t a i v) ∈ rs) := by
  let x := calls (t.1.val/3)
  let b := request t
  have h := H.walk_text (t:=t) ht
  have entry : entryStep t ≤ 2 := by unfold entryStep; split <;> decide
  have p := H.walk_branch (T:=T) start (fun p v => H.initial_arg (t:=t) p 0 p.size v) ht
  by_cases hb : b < x.size
  · rw [ite_eq_left hb] at p
    obtain ⟨l,rs,hl,q,e⟩ := H.path_end ht hb p.resume
    have hx := H.inputs t.1
    have facts : PathFacts 0 x.nodes x.vocab (x.depth-1) (Chunk.path x b) :=
      pathFacts (hx.trees b hb) hx.sizes.2.2.1
    have len : (Chunk.path x b).accepted.length < x.depth := by
      have := facts.cap; have : 0 < x.depth := hx.depth.1; omega
    obtain ⟨out,s,g⟩ := H.publish ht hb facts.stop (fun p v => H.initial_arg (t:=t) p 0 p.size v) len q.resume
    have combined : Effects (S:=S) x t (rs ++ out) (walkWrites x b) := e.append g
    obtain ⟨f,w⟩ := ((p.join q).join s).trigger h rfl rfl
    have w := w.exit h rfl rfl
    refine ⟨_,_,by omega,w,⟨_,List.mem_append_right _ (List.mem_singleton_self _)⟩,?_,?_⟩
    · intro i r hm
      simp only [List.mem_append,AllReduce.trigger,List.mem_singleton] at hm
      rcases hm with (((a|d)|(c|d))|eq)|eq
      · exact event_open a
      · rcases combined.1 _ _ (List.mem_append_left _ d) with d|⟨a,j,v,mem,rfl⟩
        · exact .input d
        · exact .store hb mem
      · exact event_arg c
      · rcases combined.1 _ _ (List.mem_append_right _ d) with d|⟨a,j,v,mem,rfl⟩
        · exact .input d
        · exact .store hb mem
      · cases eq; exact .trigger _
      · cases eq; exact .exit
    · intro _ a i v hv
      obtain ⟨j,hj⟩ := combined.2 _ _ _ hv
      exact ⟨j,by simp only [List.mem_append] at hj ⊢; tauto⟩
  rw [ite_eq_right hb] at p
  have w := p.exit h rfl rfl
  refine ⟨_,_,by omega,w,⟨_,List.mem_append_right _ (List.mem_singleton_self _)⟩,?_,fun hn => (hb hn).elim⟩
  intro i r hm
  rcases List.mem_append.mp hm with h|h
  · exact event_open h
  · cases List.mem_singleton.mp h; exact .exit

end History
end Lachesis.SpeculativeTree
#print axioms Lachesis.SpeculativeTree.History.events
