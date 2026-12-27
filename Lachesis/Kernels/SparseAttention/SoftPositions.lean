import Kernels.SparseAttention.SoftTraceSite

/-! # Locating the actions of a trace in its run

The trace omits silent steps, so an action's ordinal in a trace is
generally different from the index of its record. The same increasing
map serves all actions in a thread, including empty arithmetic records. -/

namespace Lachesis.SparseAttention
open Front

namespace Tree
variable {e : Env Nat Loc} {q q' : Tree} {m n i : Nat}
  {rs : List Rec} {ts : List (Option Tree.Item)} {xs ys : List Tree.Item}
  {pos : Nat → Nat}

/-- Record indices for a segment of a thread's trace. -/
structure Positions (rs : List Rec) (xs : List Tree.Item) (pos : Nat → Nat) : Prop where
  mono : StrictMono pos
  hit : ∀ ⦃i : Nat⦄ ⦃x : Tree.Item⦄, xs[i]? = some x → rs[pos i]? = some x.recd
  gap : ∀ i, i+1 < xs.length → ∀ j, pos i < j → j < pos (i+1) → rs[j]? = some ⟨[],[]⟩

private theorem positionsAux (p : (plan e).Path m q rs ts n q') :
    ∃ pos, Positions rs (ts.filterMap id) pos ∧
      (∀ i x, (ts.filterMap id)[i]? = some x → ts[pos i]? = some (some x)) ∧
      (∀ j < pos 0, rs[j]? = some ⟨[],[]⟩) := by
  induction p with
  | nil =>
    exact ⟨id,⟨strictMono_id,by simp,by simp⟩,by simp,by simp⟩
  | skip h _ _ => exact False.elim h
  | @does m q r tag u v rs ts n q' h _ ih =>
    obtain ⟨pos,⟨mono,hit,gap⟩,tagAt,initial⟩ := ih
    cases tag with
    | none =>
      obtain ⟨rfl,_,_⟩ := h
      refine ⟨fun i => pos i + 1,⟨fun _ _ lt => Nat.succ_lt_succ (mono lt),fun _ _ hx => hit hx,?_⟩,
        fun i y hy => tagAt i y hy,?_⟩
      · rintro i bound (_|j) lo hi
        · omega
        · exact gap i bound j (by omega) (by omega)
      · rintro (_|j) lt
        · rfl
        · exact initial j (Nat.lt_of_succ_lt_succ lt)
    | some x =>
      obtain ⟨a,next,_,⟨_,_,rfl,_⟩,_⟩ := h
      let f : Nat → Nat := fun i => Nat.casesOn i 0 (fun j => pos j+1)
      refine ⟨f,⟨?_,?_,?_⟩,?_,by simp [f]⟩
      · rintro (_|i) (_|j) lt
        · omega
        · exact Nat.succ_pos _
        · omega
        · exact Nat.succ_lt_succ (mono (Nat.lt_of_succ_lt_succ lt))
      · rintro (_|i) y he
        · have eq : x = y := Option.some.inj he
          subst y
          rfl
        · exact hit he
      · rintro (_|i) bound (_|j) lo hi
        · omega
        · exact initial j (Nat.lt_of_succ_lt_succ hi)
        · omega
        · change i+1+1 < (x :: ts.filterMap id).length at bound
          exact gap i (Nat.lt_of_succ_lt_succ bound) j (Nat.lt_of_succ_lt_succ lo)
            (Nat.lt_of_succ_lt_succ hi)
      · rintro (_|i) y he
        · have eq : x = y := Option.some.inj he
          subst y
          rfl
        · exact tagAt i y he

theorem positions (p : (plan e).Path m q rs ts n q') :
    ∃ pos, Positions rs (ts.filterMap id) pos ∧
      ∀ i x, (ts.filterMap id)[i]? = some x → ts[pos i]? = some (some x) := by
  obtain ⟨pos,h,atPos,_⟩ := positionsAux p
  exact ⟨pos,h,atPos⟩

theorem Positions.left (h : Positions rs (xs ++ ys) pos) : Positions rs xs pos :=
  ⟨h.mono, fun _ _ he => h.hit (by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).1,he]),
   fun i hi => h.gap i (by rw [List.length_append]; omega)⟩

theorem Positions.right (h : Positions rs (xs ++ ys) pos) :
    Positions rs ys (fun i => pos (xs.length+i)) :=
  ⟨fun _ _ lt => h.mono (Nat.add_lt_add_left lt _), fun i x he =>
    h.hit (i := xs.length+i) (by
      rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,he]),
   fun i hi => h.gap (xs.length+i) (by rw [List.length_append]; omega)⟩

theorem Positions.here (h : Positions rs xs pos) :
    ∀ x, xs[i]? = some x → ∃ j : Nat, rs[j]? = some x.recd :=
  fun _ hx => ⟨pos i,h.hit hx⟩

def Stamped (mark : Nat → MbOp → Prop) (xs : List Item) (pos : Nat → Nat) :=
  ∀ i x, xs[i]? = some x → ∀ op, x.act.tick = some op → mark (pos i) op

structure Tracked (rs : List Rec) (mark : Nat → MbOp → Prop)
    (xs : List Item) (pos : Nat → Nat) : Prop where
  placed : Positions rs xs pos
  stamp : Stamped mark xs pos

variable {mark : Nat → MbOp → Prop}

theorem Tracked.left (h : Tracked rs mark (xs ++ ys) pos) : Tracked rs mark xs pos :=
  ⟨h.placed.left,fun i x he => h.stamp i x (by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).1,he])⟩

theorem Tracked.right (h : Tracked rs mark (xs ++ ys) pos) :
    Tracked rs mark ys (fun i => pos (xs.length+i)) :=
  ⟨h.placed.right,fun i x he => h.stamp (xs.length+i) x (by
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,he])⟩

end Tree

theorem Soft.Site.record {rs : List Rec} {xs : List Tree.Item} {pos : Nat → Nat}
    {i m : Nat} {a : Action} {next : Told → Pick → Tree} {P : Tree.Item → Prop}
    (site : Soft.Site xs i m (.ask a next) P) (atRun : Tree.Positions rs xs pos) :
    ∃ x, xs[i]? = some x ∧ rs[pos i]? = some x.recd ∧ Soft.Observed m a x ∧ P x := by
  obtain ⟨x,hx,he⟩ := site
  exact ⟨x,hx,atRun.hit hx,he⟩

end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.Tree.positions
