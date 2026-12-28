import Kernels.FA4Backward.Closed

/-! # Checking warp slots after a walk

Do each instruction once against the local sequence of actions. Its
subsequence of collective instructions can be checked against the
warp's common sequence separately. On a disputed reply the current
slot still has to match, although there is no later obligation. -/

namespace Lachesis.Backward.Script
open Front Setup Lachesis.Flow

variable {S : Launches} {A B : Type} {t : S.Thread} {p : Script A}
  {n : Nat} {s : State} {f : List A} {log : List Record}
  {tag : A → Option B} {group : List B}

def indexed (p : Script A) (tag : A → Option B) (group : List B) : Script A :=
  { p with shape := fun a m r => p.shape a m r ∧ ∀ b, tag a = some b → group[m]? = some b }

private theorem head {a : A} {m : Nat}
    (key : ∀ a, p.meetings a = (tag a).toList.length)
    (rest : (a::f).filterMap tag = group.drop m) :
    (∀ b, tag a = some b → group[m]? = some b) ∧
    f.filterMap tag = group.drop (m+p.meetings a) := by
  cases eq : tag a with
  | none =>
    rw [key,eq]
    exact ⟨by simp,by simpa [eq] using rest⟩
  | some b =>
    have atM := congrArg (fun xs : List B => xs[0]?) rest
    have step := congrArg (List.drop 1) rest
    rw [key,eq]
    refine ⟨?_,?_⟩
    · rintro _ e
      cases e
      simpa [eq,List.getElem?_drop,eq_comm] using atM
    simpa [eq,List.drop_drop] using step

theorem reindex (key : ∀ a, p.meetings a = (tag a).toList.length)
    (walk : Sim (S.prog.env t) (fun _ _ => True) (p.plan t) n s (f,log))
    (rest : f.filterMap tag = group.drop s.meets) :
    Sim (S.prog.env t) (fun _ _ => True) ((p.indexed tag group).plan t) n s (f,log) := by
  induction n generalizing s f log with
  | zero => exact walk.elim
  | succ n ih =>
    rcases walk with done | ⟨_,skip,_⟩ | ⟨can,action⟩
    · exact .inl done
    · cases skip
    refine .inr (.inr ⟨can,?_⟩)
    intro r z hv ok
    rcases action r z hv ok with ⟨tg,⟨as,rs⟩,did,next⟩ | ⟨tg,halt⟩
    · apply Or.inl
      cases tg with
      | none =>
        obtain ⟨quiet,heard,mt,q⟩ := did
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj q
        exact ⟨none,_,⟨quiet,heard,mt,rfl⟩,ih next (by rwa [mt])⟩
      | some a =>
        obtain ⟨eq,logEq,mt,shape,reply,pass⟩ := did
        change f = a::as at eq
        subst f
        obtain ⟨here,after⟩ := head key rest
        refine ⟨some a,(as,rs),⟨rfl,logEq,mt,⟨shape,here⟩,reply,pass⟩,ih next ?_⟩
        rwa [mt]
    apply Or.inr
    cases tg with
    | none => exact ⟨none,halt⟩
    | some a =>
      obtain ⟨⟨bs,eq⟩,shape,no⟩ := halt
      change f = a::bs at eq
      subst f
      exact ⟨some a,⟨bs,rfl⟩,⟨shape,(head key rest).1⟩,no⟩

end Lachesis.Backward.Script
#print axioms Lachesis.Backward.Script.reindex
