import Kernels.FA4SplitContext.PreparePlan
import Proofs.Kit.Ordinary

/-! # Reading the decoded simulation against an arbitrary issued prefix

'Along' names the record of each action. Register-only steps fill the
gaps. A cut either reaches the end of the issued records, or exposes
the first unexpected reply with its complete instruction record. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow

variable {L : Type} {env : Env Reg L} {m n : Nat}
  {es xs : List (Entry L)} {rs : List (StepOut L)} {x : Entry L} {r : StepOut L}

def meetings (es : List (Entry L)) := (es.map Entry.meets).sum

structure Along (m : Nat) (es : List (Entry L)) (rs : List (StepOut L)) where
  pos : Nat → Nat
  strict : StrictMono pos
  visit : ∀ {j x}, es[j]? = some x →
    ∃ r, rs[pos j]? = some r ∧ x.shape (m + meetings (es.take j)) r ∧ x.reply r
  cover : ∀ {i r}, rs[i]? = some r → r ≠ ⟨[],[]⟩ →
    ∃ j x, es[j]? = some x ∧ pos j = i

def Along.nil (m : Nat) : Along (L:=L) m [] [] :=
  ⟨id,strictMono_id,by simp,by simp⟩

def Along.quiet (A : Along m es rs) : Along m es (⟨[],[]⟩ :: rs) where
  pos j := A.pos j + 1
  strict := fun _ _ h => Nat.succ_lt_succ (A.strict h)
  visit := by
    intro j x hx
    obtain ⟨r,hr,he⟩ := A.visit hx
    exact ⟨r,by simpa using hr,he⟩
  cover := by
    rintro (_|i) r hr hn
    · exact (hn (Option.some.inj hr).symm).elim
    obtain ⟨j,x,hx,eq⟩ := A.cover (i:=i) (r:=r) (by simpa using hr) hn
    exact ⟨j,x,hx,congrArg Nat.succ eq⟩

def Along.emit (A : Along (m+x.meets) es rs) (hs : x.shape m r) (ha : x.reply r) :
    Along m (x::es) (r::rs) where
  pos j := Nat.casesOn j 0 (fun k => A.pos k + 1)
  strict := by
    apply strictMono_nat_of_lt_succ
    rintro (_|j)
    · exact Nat.succ_pos _
    exact Nat.succ_lt_succ (A.strict (Nat.lt_succ_self j))
  visit := by
    rintro (_|j) y hy
    · cases Option.some.inj hy
      exact ⟨r,rfl,hs,ha⟩
    obtain ⟨z,hz,he,hr⟩ := A.visit (j:=j) (x:=y) (by simpa using hy)
    refine ⟨z,?_,?_,hr⟩
    · exact hz
    simpa [meetings,Nat.add_assoc] using he
  cover := by
    rintro (_|i) y hy hn
    · exact ⟨0,x,rfl,rfl⟩
    obtain ⟨j,z,hz,eq⟩ := A.cover (i:=i) (r:=y) (by simpa using hy) hn
    exact ⟨j+1,z,by simpa using hz,congrArg Nat.succ eq⟩

theorem along {tags : List (Option (Entry L))}
    (h : (script env).Path m es rs tags n xs) :
    ∃ ys, es = ys ++ xs ∧ n = m + meetings ys ∧ Nonempty (Along m ys rs) := by
  induction h with
  | nil => exact ⟨[],rfl,rfl,⟨.nil _⟩⟩
  | skip h _ _ => exact False.elim h
  | @does m es r tg m' ys rs tags n xs h _ ih =>
    obtain ⟨zs,rfl,eq,⟨A⟩⟩ := ih
    cases tg with
    | none =>
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact ⟨zs,rfl,eq,⟨A.quiet⟩⟩
    | some x =>
      obtain ⟨rfl,shape,ok,rfl⟩ := h
      exact ⟨x::zs,rfl,by simpa [meetings,Nat.add_assoc] using eq,⟨A.emit shape ok⟩⟩

structure Segment (e : Env Reg L) (s : State) (es : List (Entry L)) (steps : List (StepOut L))
    (z : State) (n : Nat) where
  pre : List (StepOut L)
  post : List (StepOut L)
  done : List (Entry L)
  todo : List (Entry L)
  steps_eq : steps = pre ++ post
  script_eq : es = done ++ todo
  limit : pre.length ≤ n
  along : Along s.meets done pre
  last : (post = [] ∧ Run e s pre z ∧ ((∃ r y, Valid e z r y) ∨ todo = [] ∧ Exited e z)) ∨
    pre.length < n ∧ ∃ x xs r rs, todo = x::xs ∧ post = r::rs ∧
      x.shape (s.meets + meetings done) r ∧ ¬x.reply r

theorem segment {s z : State}
    (h : Sim env (fun _ _ => True) (script env) n s es)
    (hi : Issues env s rs z) : Nonempty (Segment env s es rs z n) := by
  obtain ⟨p,tail,u,rfl,run,stop⟩ : ∃ p tail u, rs = p ++ tail ∧ Run env s p u ∧
      ((tail = [] ∧ u = z) ∨ Prog.NoStep env u) := by
    clear h
    induction rs generalizing s with
    | nil => exact ⟨[],[],s,rfl,rfl,.inl ⟨rfl,Eq.symm hi⟩⟩
    | cons r rs ih =>
      obtain ⟨w,hv|hf,h⟩ := hi
      · obtain ⟨pre,post,u,rfl,hh,he⟩ := ih h
        exact ⟨r::pre,post,u,rfl,⟨w,hv,hh⟩,he⟩
      exact ⟨[],r::rs,s,rfl,rfl,.inr hf.noStep⟩
  obtain ⟨pre,post,tags,m,todo,rfl,lim,path,last⟩ := h.follow (runP_of (fun _ _ => trivial) run)
  obtain ⟨done,eq,rfl,⟨A⟩⟩ := along path
  refine ⟨⟨pre,post++tail,done,todo,List.append_assoc ..,eq,lim,A,?_⟩⟩
  rcases last with ⟨rfl,more⟩ | ⟨lt,r,rest,tg,rfl,hs⟩
  · rcases stop with ⟨rfl,rfl⟩ | stuck
    · exact .inl ⟨rfl,by simpa using run,more⟩
    rcases more with ⟨r,y,hv⟩ | hx
    · exact (stuck.2 r y hv).elim
    exact (stuck.1 hx.2).elim
  · obtain ⟨x,xs,qt,_,shape,bad⟩ := hs
    exact .inr ⟨lt,x,xs,r,rest++tail,qt,rfl,shape,bad⟩

end Lachesis.FA4SplitContext.Prepare
