import Kernels.SpeculativeTree.LoopCore
import Kernels.SpeculativeTree.EntryWalk
import Kernels.AllReduce.Push.Trigger

/-! # Walk stores before the data replies are justified

A malformed reply could even send an intermediate load outside its
allocation. Its continuation still assigns a number to the destination
register. Follow that continuation with the number unconstrained. -/

namespace Lachesis.SpeculativeTree
open Front Flow
variable {S : Launches}

inductive Confined (x : Batch) (t : S.Thread) : Record → Prop
  | read (l v) : Confined x t ⟨[[.acc ⟨l,.read .weak .ret v⟩]],[]⟩
  | write {a : Tensor} {i : Nat} (ha : a ∈ [Tensor.path,.predict,.draft,.metadata,.count])
      (hi : i < x.length a) (v : Nat) : Confined x t (wordWrite (S:=S) x t a i v)
  | start : Confined x t startWait
  | trigger (f) : Confined x t ⟨[[.launchDependents f]],[]⟩
  | exit : Confined x t ⟨[[.exit]],[]⟩
  | fail : Confined x t ⟨[[.fail]],[]⟩

def Confinement (x : Batch) (t : S.Thread) (rs : List (Nat × Record)) :=
  ∀ k r, (k,r) ∈ rs → Confined (S:=S) x t r

namespace Confinement
variable {t : S.Thread} {x : Batch} {rs ss : List (Nat × Record)}
theorem append (h : Confinement (S:=S) x t rs) (g : Confinement (S:=S) x t ss) :
    Confinement (S:=S) x t (rs ++ ss) := by
  intro k r hr
  exact (List.mem_append.mp hr).elim (h _ _) (g _ _)

theorem one {r : Record} (h : Confined (S:=S) x t r) (k : Nat) :
    Confinement (S:=S) x t [(k,r)] := by
  intro j v hv
  cases List.mem_singleton.mp hv
  exact h

theorem args (a l j : Nat) : Confinement (S:=S) x t (argEvents (S:=S) t.1 a j l) := by
  intro k r hr
  obtain ⟨i,_,eq⟩ := List.mem_map.mp hr
  cases eq
  exact .read _ _

theorem entry : Confinement (S:=S) x t (History.walkEvents t) := by
  refine ((append ?_ (args _ _ _)).append (args _ _ _)).append (args _ _ _)
  split
  · simp [Confinement]
  exact one .start 0
end Confinement

namespace History
variable {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  {T : Track (S.prog.env t) (Follows (S:=S) t.1 (fun _ => True))}
  {x : Batch} {k j pc w dst src y : Nat} {b : Regs} {rs : List (Nat × Record)}

inductive Arbitrary : Record → Prop
  | read (l v) : Arbitrary ⟨[[.acc ⟨l,.read .weak .ret v⟩]],[]⟩
  | fail : Arbitrary ⟨[[.fail]],[]⟩

set_option maxHeartbeats 1000000 in
theorem arbitrary {line : Nat → Flow.Line} {N : Nat} (P : T.Walk k j pc 0 b rs)
    (h : OfText (S.prog.env t) line N 0) (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.ld .weak (.sp .global) w [dst] (.disp src 64 0)))
    (ha : b.lookup src = some y) :
    ∃ v r, T.Walk k (j+1) (pc+1) 0 ((dst,v)::b) (rs ++ [(j,r)]) ∧ Arbitrary r := by
  have hl := P.here.fetch h hp hc
  let z := ofInt 64 ((y:Int)+0)
  have hs : (T.state j).val (S.prog.env t) (.disp src 64 0) = some z :=
    P.here.kn.opd h (show opd 0 b (.disp src 64 0) = some z by rw [opd,ha]; rfl)
  cases hm : (S.prog.env t).bytes (.sp .global) w w z with
  | some l =>
    have step (u : Told) (c : Pick) :
        Instr.step (S.prog.env t) (T.state j) u c
          (.ld .weak (.sp .global) w [dst] (.disp src 64 0)) =
        some ((⟨[[.acc ⟨l,.read .weak .ret (u.own 0)⟩]],[]⟩ : Record),
          ((T.state j).set dst ((u.own 0).loaded w (c.num 0))).adv) := by
      simp only [Instr.step,loadStep,hs,List.length_cons,List.length_nil,Nat.zero_add,Env.elems_one,hm,
        Option.bind_eq_bind,Option.bind_some,Option.map_some]
      rfl
    obtain ⟨u,c,hs⟩ := T.took hl ⟨.all,.all,_,_,step _ _⟩
    obtain ⟨hr,hz⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans (step u c)))
    exact ⟨_,_,⟨P.path.act (P.live h hp) hr, by rw [hz]; exact (P.here.set _ _).next⟩,.read _ _⟩
  | none =>
    have bad {f : Reg → Option Nat} (hf : f src = some y) (r s) :
        ¬ Valid (S.prog.env t) { T.state j with regs := f } r s := by
      intro hv
      unfold Valid at hv
      simp only [hl] at hv
      obtain ⟨u,c,hv⟩ := hv
      have val : ({ T.state j with regs := f } : State).val (S.prog.env t) (.disp src 64 0) = some z := by
        simp [TState.val,hf,z]
      change Instr.step (S.prog.env t) { T.state j with regs := f } u c
        (.ld .weak (.sp .global) w [dst] (.disp src 64 0)) = some (r,s) at hv
      simp only [Instr.step,loadStep,val,List.length_cons,List.length_nil,Nat.zero_add,Env.elems_one,hm,
        Option.bind_eq_bind,Option.bind_some,Option.map_none,Option.bind_none] at hv
      contradiction
    have bound := P.here.kn ha
    have failed := (T.next j (P.live h hp)).resolve_left (bad bound _ _)
    generalize he : T.recd j = r, hz : T.state (j+1) = u at failed
    cases failed with
    | error c hline =>
      cases hl.symm.trans hline
      refine ⟨c.num 0,_,⟨P.path.act (P.live h hp) he,?_⟩,.fail⟩
      have eq : (T.state j).past (S.prog.env t)
          (.ld .weak (.sp .global) w [dst] (.disp src 64 0)) c =
          ((T.state j).set dst (c.num 0)).adv := by
        simp [TState.past,TState.adv,TState.set,Instr.holds,Instr.dsts]
        funext i
        by_cases e : i = dst <;> simp [e]
      rw [hz, eq]
      exact (P.here.set _ _).next
    | unset line _ fill does _ => exact (bad (fill _ _ bound) _ _ does).elim

theorem arbitraryRead (P : T.Walk k j pc 0 b rs)
    (h : OfText (S.prog.env t) walkText.line 134 0) (hp : Nat.blt pc 134 = true)
    (hc : walkText.line pc = (none,.ld .weak (.sp .global) w [dst] (.disp src 64 0)))
    (ha : b.lookup src = some y) :
    ∃ v r, T.Walk k (j+1) (pc+1) 0 ((dst,v)::b) (rs ++ [(j,r)]) ∧ Confined (S:=S) x t r := by
  obtain ⟨v,r,q,g⟩ := arbitrary P h hp hc ha
  refine ⟨v,r,q,?_⟩
  cases g
  · exact .read _ _
  · exact .fail

end History
end Lachesis.SpeculativeTree
