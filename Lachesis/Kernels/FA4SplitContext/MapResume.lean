import Kernels.FA4SplitContext.MapItinerary

/-! # A prefix with no wrong replies retains the plan for its next instruction -/
namespace Lachesis.FA4SplitContext.Prepare
open Front Flow
variable {L : Type} {env : Env Reg L} {n : Nat} {s z : State}
  {es : List (Entry L)} {rs : List (StepOut L)}

private theorem resume : ∀ {n : Nat} {s : State} {rs : List (StepOut L)} {es : List (Entry L)},
    Sim env (fun _ _ => True) (script env) n s es → Run env s rs z →
    ∃ pre post ts m todo, rs = pre ++ post ∧ pre.length ≤ n ∧
      (script env).Path s.meets es pre ts m todo ∧
      ((post = [] ∧ ∃ n', Sim env (fun _ _ => True) (script env) n' z todo) ∨
        pre.length < n ∧ ∃ r post' tg, post = r :: post' ∧ (script env).stops m todo r tg) := by
  intro n
  induction n with
  | zero => intro s rs es h; exact h.elim
  | succ n ih =>
    intro s rs es h hr
    cases rs with
    | nil =>
      obtain rfl : z = s := hr
      exact ⟨[],[],[],_,es,rfl,Nat.zero_le _,.nil,.inl ⟨rfl,_,h⟩⟩
    | cons r rs =>
      obtain ⟨y,hv,rest⟩ := hr
      rcases h with ⟨_,hn⟩ | ⟨_,hs,_⟩ | ⟨_,h⟩
      · exact (hn _ _ hv).elim
      · exact False.elim hs
      rcases h r y hv trivial with ⟨tg,q,hd,h⟩|⟨tg,hs⟩
      · obtain ⟨pre,post,ts,m,q',h1,h2,p,h3⟩ := ih h rest
        exact ⟨r::pre,post,tg::ts,m,q',by rw [h1];rfl,Nat.succ_le_succ h2,.does hd p,
          h3.imp_right (.imp_left Nat.succ_lt_succ)⟩
      exact ⟨[],r::rs,[],_,es,rfl,Nat.zero_le _,.nil,.inr ⟨Nat.succ_pos _,r,rs,tg,rfl,hs⟩⟩

theorem next_entry (sim : Sim env (fun _ _ => True) (script env) n s es)
    (run : Run env s rs z) (live : ¬Exited env z)
    (ok : ∀ P : Segment env s es rs z n, P.post = []) :
    ∃ P : Segment env s es rs z n, P.post = [] ∧ (∃ r y, Valid env z r y) ∧
      ∀ r y, Valid env z r y → r ≠ ⟨[],[]⟩ →
        ∃ x, es[P.done.length]? = some x ∧ x.shape z.meets r := by
  obtain ⟨pre,post,tags,m,todo,rfl,lim,path,last⟩ := resume sim run
  obtain ⟨done,eq,rfl,⟨A⟩⟩ := along path
  rcases last with ⟨rfl,n',rest⟩|⟨lt,r,rs,tg,rfl,stop⟩
  · cases n' with
    | zero => exact rest.elim
    | succ =>
      rcases rest with ⟨end_,_⟩|⟨_,skip,_⟩|⟨can,after⟩
      · exact (live end_.2).elim
      · exact False.elim skip
      refine ⟨⟨pre,[],done,todo,rfl,eq,lim,A,.inl ⟨rfl,by simpa using run,.inl can⟩⟩,
        rfl,can,?_⟩
      intro r y step ne
      change ∃ x, es[done.length]? = some x ∧ _
      rw [eq,List.getElem?_append_right (le_refl _),Nat.sub_self]
      rcases after r y step trivial with ⟨_|x,tail,h,_⟩ | ⟨tg,stop⟩
      · exact (ne h.2.1).elim
      · obtain ⟨rfl,shape,_⟩ := h
        exact ⟨_,rfl,shape⟩
      obtain ⟨_,_,rfl,_,shape,_⟩ := stop
      exact ⟨_,rfl,shape⟩
  obtain ⟨x,xs,qt,_,shape,bad⟩ := stop
  have no := ok ⟨pre,r::rs,done,todo,rfl,eq,lim,A,.inr ⟨lt,x,xs,r,rs,qt,rfl,shape,bad⟩⟩
  cases no

end Lachesis.FA4SplitContext.Prepare
#print axioms Lachesis.FA4SplitContext.Prepare.next_entry
