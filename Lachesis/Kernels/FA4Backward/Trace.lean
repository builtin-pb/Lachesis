import Kernels.FA4Backward.Entry

/-! # Recovering a thread's list of actions, even from Issues

A walk predicts actions up to the first wrong answer, which may be in an
unfinished warp meeting. Each accepted action leaves its actual record at
the head of the evidence for the numerical calculation. Arithmetic with
no record and parameter fetches consume no action. In particular there is
no need for a second walk through the arithmetic on completed runs. -/

namespace Lachesis.Backward
open Flow Front

/-- The count of meetings before the record identifies the warp instance.
The shape includes what the thread offered. The reply may depend on the
other lanes, or on a load the role uses for control. -/
structure Script (A : Type) where
  shape : A → Nat → Record → Prop
  reply : A → Nat → Record → Prop
  meetings : A → Nat
  finish : List Record → Prop

namespace Script

variable {S : Launches} {A : Type} {t : S.Thread} {a : A}
variable {m n : Nat} {s z : State} {r : Record} {rs bs : List Record} {f : List A}

def Quiet (t : S.Thread) (r : Record) : Prop := r = ⟨[],[]⟩ ∨ Fields.Fetch t r

theorem Quiet.passes (h : Quiet t r) : r.fails = false := by
  rcases h with rfl | ⟨_,st,hs,hx⟩
  · rfl
  simp only [StepOut.fails, hs, List.any_cons, List.any_nil, Bool.or_false]
  refine List.any_eq_false.2 fun x hm => ?_
  obtain ⟨_,_,_,_,_,rfl⟩ := hx x hm
  simp [Fields.read]

variable (p : Script A) (t : S.Thread)

def plan : Plan Place (List A × List Record) (Option A) where
  idle := none
  does m q r tag m' q' := match tag with
    | none => Quiet t r ∧ Fields.Heard t r ∧ m' = m ∧ q' = q
    | some a => q.1 = a :: q'.1 ∧ q'.2 = r :: q.2 ∧ m' = m + p.meetings a ∧
      p.shape a m r ∧ p.reply a m r ∧ r.fails = false
  idles _ _ := ⟨.inl rfl, (fun _ _ _ _ _ _ h => by cases h),rfl,rfl⟩
  stops m q r tag := match tag with
    | none => Fields.Fetch t r ∧ ¬Fields.Heard t r
    | some a => (∃ f, q.1 = a :: f) ∧ p.shape a m r ∧ ¬p.reply a m r
  ends q s := Exited (S.prog.env t) s ∧ q.1 = [] ∧ p.finish q.2

theorem accepts : Fields.Accepts t (p.plan t) :=
  ⟨fun _ _ _ h hr => ⟨.inr h,hr,rfl,rfl⟩, fun _ _ _ h hr => ⟨h,hr⟩⟩

/-- At an interruption only the first unaccounted record is constrained.
It takes no further step on the strength of an unproved control answer. -/
inductive End (z : State) : Nat → List A → List Record → List Record → Prop
  | more {m : Nat} {f : List A} {bs : List Record} (hv : ∃ r y, Valid (S.prog.env t) z r y) : End z m f bs []
  | exited {m : Nat} {bs : List Record} (hx : Exited (S.prog.env t) z) (hf : p.finish bs) : End z m [] bs []
  | field {m : Nat} {f : List A} {bs : List Record} {r : Record} {rs : List Record} (h : Fields.Fetch t r) (hn : ¬Fields.Heard t r) : End z m f bs (r :: rs)
  | wrong {m : Nat} {a : A} {f : List A} {bs : List Record} {r : Record} {rs : List Record} (h : p.shape a m r) (hn : ¬p.reply a m r) : End z m (a :: f) bs (r :: rs)

/-- The log is in reverse order, the predicted actions in forward order. -/
inductive Reads : Nat → List A → List Record → List Record →
    Nat → List A → List Record → Prop
  | nil {m : Nat} {f : List A} {bs : List Record} : Reads m f bs [] m f bs
  | quiet {k m : Nat} {f g : List A} {cs bs : List Record} {r : Record} {rs : List Record} (h : Quiet t r) (heard : Fields.Heard t r)
      (tail : Reads m f bs rs k g cs) : Reads m f bs (r :: rs) k g cs
  | act {k m : Nat} {a : A} {f g : List A} {cs bs : List Record} {r : Record} {rs : List Record} (h : p.shape a m r) (reply : p.reply a m r) (ok : r.fails = false)
      (tail : Reads (m+p.meetings a) f (r :: bs) rs k g cs) :
      Reads m (a :: f) bs (r :: rs) k g cs

variable {p t}

private theorem issued {e : Env Nat Place}
    (hv : ∃ r z, Valid e s r z) (h : Next e s r z) : Valid e s r z := by
  obtain ⟨r',z',go⟩ := hv
  rcases h with h|h
  · exact h
  cases h with
  | error _ _ no | unset _ no => exact (no r' z' go).elim

private theorem last {e : Env Nat Place}
    (h : Exited e s) (h' : Next e s r z) : False := by
  rcases h' with h'|h'
  · exact Flow.Exited.stuck h r z h'
  cases h' with
  | error _ line | unset line => rw [show e.code[s.pc]? = none from h] at line; cases line

theorem follow
    (sim : Flow.Sim (S.prog.env t) (fun _ _ => True) (p.plan t) n s (f,bs))
    (run : Issues (S.prog.env t) s rs z) :
    ∃ pre post k g cs, rs = pre ++ post ∧ pre.length < n ∧
      p.Reads t s.meets f bs pre k g cs ∧ p.End t z k g cs post := by
  induction n generalizing s rs f bs with
  | zero => exact sim.elim
  | succ n ih =>
    rcases sim with ⟨⟨hx,hf,hb⟩,_⟩ | ⟨_,hs,_⟩ | ⟨hv,step⟩
    · change f = [] at hf; subst f
      cases rs with
      | nil => obtain rfl : z = s := run; exact ⟨[],[],_,_,_,rfl,Nat.succ_pos _,.nil,.exited hx hb⟩
      | cons r rs => obtain ⟨_,h,_⟩ := run; exact (last hx h).elim
    · exact False.elim hs
    cases rs with
    | nil => obtain rfl : z = s := run; exact ⟨[],[],_,_,_,rfl,Nat.succ_pos _,.nil,.more hv⟩
    | cons r rs =>
      obtain ⟨y,h,tail⟩ := run
      rcases step r y (issued hv h) trivial with ⟨tag,⟨f',bs'⟩,did,go⟩ | ⟨tag,stop⟩
      · obtain ⟨pre,post,k,g,cs,eq,lt,rd,fin⟩ := ih go tail
        refine ⟨r::pre,post,k,g,cs,by rw [eq]; rfl,Nat.succ_lt_succ lt,?_,fin⟩
        cases tag with
        | none =>
          obtain ⟨h₁,h₂,hm,he⟩ := did
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
          rw [hm] at rd
          exact .quiet h₁ h₂ rd
        | some a =>
          obtain ⟨hf,hb,hm,h₁,h₂,ha⟩ := did
          change f = a :: f' at hf
          change bs' = r :: bs at hb
          rw [hm,hb] at rd
          rw [hf]; exact .act h₁ h₂ ha rd
      refine ⟨[],r::rs,_,_,_,rfl,Nat.succ_pos _,.nil,?_⟩
      cases tag with
      | none => exact .field stop.1 stop.2
      | some a =>
        obtain ⟨⟨u,hu⟩,h₁,h₂⟩ := stop
        change f = a :: u at hu
        rw [hu]; exact .wrong h₁ h₂

end Script
end Lachesis.Backward

#print axioms Lachesis.Backward.Script.follow
