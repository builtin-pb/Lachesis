import Kernels.FA4Backward.Main.HandleTailChoice
import Kernels.FA4Backward.Main.HandleTailFree

/-! # Every suffix record, including prefixes of a stalled execution

Continue the walk with its adjusted state and the *actual* issue list.
If the walk stops at a disputed collective, retain its earlier slot.
That alternative will be excluded by strong induction on warp slots.
-/

namespace Lachesis.Backward.Main.Handle.Tail
open Front Setup Script Warp Lachesis.Flow
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {f : S.Thread → List Act} {finish : S.Thread → List Record → Prop}
  {s z : State} {r : Record} {g acts : List Act} {pre rs : List Record}
  {i n : Nat}

structure Found (f : S.Thread → List Act) (t : S.Thread) (g : List Act) (r : Record) : Prop where
  belongs : Quiet t r ∨ (∃ a ∈ g, ∃ m, shape t a m r) ∨ Avoid r
  aligned : ∀ ⦃m o ins⦄, MeetR r ((S.prog.env t).meet full m) o ins → Aligned f t m r

def Blocked (f : S.Thread → List Act) (H : History S) (t : S.Thread) (i : Nat) :=
  ∃ j < i, ∃ q k o ins, (H.runs t)[j]? = some q ∧
    MeetR q ((S.prog.env t).meet full k) o ins ∧ ¬ Slots.Form H t k (Aligned f)

private theorem scan (P : Paths D f finish) (ok : H.Sound) (h : Active D t)
    (absent : Act.handle ∉ g) (sub : ∀ a ∈ acts, a ∈ g)
    (path : Range s) (walk : Going f finish t (correct s) acts)
    (run : Issues (S.prog.env t) s rs z) (eq : H.runs t = pre ++ rs)
    (hr : rs[i]? = some r) (pe : H.Present t (pre.length+i)) :
    Found f t g r ∨ Blocked f H t (pre.length+i) := by
  induction rs generalizing pre s i acts with
  | nil => simp at hr
  | cons q rs ih =>
    obtain ⟨y,step,tail⟩ := run
    by_cases pc : s.pc = 1609
    · obtain ⟨safe,atEnd,role⟩ := free_next h path pc step
      apply Or.inl
      cases i with
      | zero =>
        cases hr
        exact ⟨.inr (.inr safe),fun _ _ _ hm => last h pc walk step hm⟩
      | succ i =>
        have hit : rs[i]? = some r := hr
        obtain ⟨skip,no⟩ := afterFree h atEnd role tail (List.mem_of_getElem? hit)
        exact ⟨.inr (.inr skip),fun _ _ _ hm => (no _ _ _ hm).elim⟩
    obtain ⟨real,mirror⟩ := path.valid h pc walk step
    cases i with
    | zero =>
      cases hr
      apply Or.inl
      rcases walk.step mirror with ⟨quiet,_⟩|⟨a,rest,same,hs,_⟩
      · exact ⟨.inl quiet,fun _ _ _ hm => (quiet.noMeet hm).elim⟩
      exact ⟨.inr (.inl ⟨a,sub _ (by rw [same]; exact (List.mem_cons.mpr (.inl rfl))),_,hs.1⟩),
        fun _ _ _ hm => aligned hs hm⟩
    | succ i =>
      have lt : pre.length < pre.length+i.succ := by omega
      have covered := pe.before lt
      have here : (H.runs t)[pre.length]? = some q := by
        rw [eq,List.getElem?_append_right le_rfl,Nat.sub_self]
        rfl
      have further : H.runs t = pre ++ [q] ++ rs := by rw [eq,List.append_assoc]; rfl
      have count : pre.length+i.succ = (pre ++ [q]).length+i := by
        simp only [List.length_append,List.length_singleton]; omega
      have resumeAt {rest : List Act} (sub' : ∀ a ∈ rest, a ∈ g)
          (pass : q.fails = false) (next : Going f finish t (correct y) rest) :
          Found f t g r ∨ Blocked f H t (pre.length+i.succ) := by
        rw [count] at pe ⊢
        exact ih sub' (path.next h pc real pass) next tail further (i:=i) hr pe
      rcases walk.step mirror with ⟨quiet,cont⟩|⟨a,rest,rfl,hs,cont⟩
      · exact resumeAt sub quiet.passes (cont (Fields.heard H D here (fun e => covered e)))
      by_cases reply : answer t a q
      · exact resumeAt (fun a ha => sub a (List.mem_cons_of_mem _ ha))
          (cont reply).1 (cont reply).2
      have ne : a ≠ .handle := by
        intro ha
        subst a
        exact absent (sub _ (List.mem_cons.mpr (.inl rfl)))
      obtain ⟨⟨o,ins,meet⟩,no⟩ := bad P ok h real pc hs reply here covered ne
      exact .inr ⟨_,lt,q,_,o,ins,here,meet,no⟩

theorem later (P : Paths D f finish) (ok : H.Sound) (h : Active D t)
    (seq : f t = front D t ++ .handle :: g) (absent : Act.handle ∉ g)
    (lt : n < i) (c : Cut D H t n) (hc : H.Covered t n)
    (hr : (H.runs t)[i]? = some r) (pe : H.Present t i) :
    Found f t g r ∨ Blocked f H t i := by
  obtain ⟨s,z,pc,role,set,walk,run⟩ := resume P h c hc seq
  have path : Range s := ⟨by omega,by omega,role,set,fun hp => by omega⟩
  have len := (List.getElem?_eq_some_iff.mp hr).1
  let pre := (H.runs t).take (n+1)
  let rs := (H.runs t).drop (n+1)
  have size : pre.length = n+1 := by simp [pre,Nat.min_eq_left (by omega : n+1 ≤ (H.runs t).length)]
  have hit : rs[i-(n+1)]? = some r := by
    unfold rs
    rwa [List.getElem?_drop,show n+1+(i-(n+1))=i by omega]
  have same : i = pre.length + (i-(n+1)) := by omega
  have eq : H.runs t = pre ++ rs := (List.take_append_drop _ _).symm
  rw [same] at pe ⊢
  exact scan P ok h absent (fun _ ha => ha) path walk run eq hit pe

end Lachesis.Backward.Main.Handle.Tail
#print axioms Lachesis.Backward.Main.Handle.Tail.later
