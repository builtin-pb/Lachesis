import Proofs.Snapshot.Shared.Project.Law
import Proofs.Kit.Barriers.Continue.Writes

/-! # What a step of a known instruction leaves in the thread

A step gives every destination a value, and moves neither the cluster barrier's count nor the usable cache policies
unless that is what the instruction is for. -/
namespace Lachesis.Project.Defined
open Flow Warp

variable {L : Type} {e : Env Nat L} {s z : State} {r : StepOut L} {i : Instr Nat} {d : Nat}

/-- The operands an instruction reads; none for one this module does not know. -/
def uses : Instr Nat → Option (List (Src Nat))
  | .alu _ _ xs => some xs
  | .unpack _ _ a | .ld _ _ _ _ a | .policy a | .prefetchMap a | .clcQuery _ a .. | .tcLd .s32x32b false _ a .. => some [a]
  | .st _ _ _ a xs => some (a::xs)
  | .mbInit a n | .bar a n .sync | .bar a n .arrive | .mapa _ a n | .tryCancel a n _ | .alloc a n | .dealloc a n => some [a,n]
  | .arrive _ _ _ a n k => some [a,n,k]
  | .waitLoop _ _ _ a _ q [] _ _ hint => some (a::q::hint.toList)
  | .shfl .idx _ _ a (.imm 0) (.imm 31) (.imm m) => if m = full then some [a] else none
  | .elect _ _ m | .barWarp m => some [m]
  | .cpBulk _ _ d s (.tile [cs]) mb cm _ => some (d::s::(cs ++ mb.toList ++ cm.toList))
  | .commit a cm => some (a::cm.toList)
  | .mma _ d _ a _ b i ms none en => some (d::a::b::i::en::ms)
  | .bra _ | .fence _ | .groupCommit _ | .asyncWait _ | .exit | .cluArrive _ | .cluWait | .relinquish | .tcWait _ => some []
  | _ => none

theorem fold_some {A : Type} {f g : A → Nat} {xs : List A} {s : State} (has : (s.regs d).isSome ∨ d ∈ xs.map f) :
    ((xs.foldl (fun t x => t.set (f x) (g x)) s).regs d).isSome := by
  induction xs generalizing s with
  | nil => simpa using has
  | cons a xs ih =>
    apply ih
    by_cases eq : d = f a
    · left; simp [TState.set,eq]
    simpa [TState.set,eq] using has

private theorem queried {x ok : Nat} {fld : Option (Nat × Nat)}
    (h : (match fld with
      | none => (some (x.testBit ok).toNat).bind fun v => some ((⟨[],[]⟩ : StepOut L),(s.set d v).adv)
      | some (pos,len) => (guard (x.testBit ok = true) : Option Unit).bind fun _ => (some (bits x pos len)).bind fun v =>
          some ((⟨[],[]⟩ : StepOut L),(s.set d v).adv)) = some (r,z)) : ∃ n, z = (s.set d n).adv := by
  rcases fld with _|⟨_,_⟩
  · exact ⟨_,(Prod.mk.inj (Option.some.inj h)).2.symm⟩
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨_,(Prod.mk.inj (Option.some.inj h)).2.symm⟩

set_option maxHeartbeats 2000000 in
theorem written [DecidableEq L] (known : (uses i).isSome) (run : Took e s i r z) (ok : z.fault = false) (hit : d ∈ Instr.dsts i) :
    (z.regs d).isSome := by
  obtain ⟨c,h⟩ := run
  revert known
  fun_cases uses i <;> intro known <;> (try cases known; done) <;> simp only [Instr.dsts,List.not_mem_nil,List.map_nil,List.mem_cons,or_false] at hit
  case case2 =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨x,_,_,rfl⟩ := h
    exact fold_some (xs := _ ) (f := Prod.fst) (.inr (by simpa [List.zipIdx_map_fst] using hit))
  case case3 =>
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,_,_,_,guard,_,rfl⟩ := h
    refine fold_some (A := Nat × Val × Nat) (f := Prod.fst) (g := fun x => x.2.2) (.inr ?_)
    rw [List.map_fst_zip (by have := ((Option.guard_eq_some' _).mp guard).1; omega)]
    exact hit
  all_goals
    simp only [Instr.step,iter,runBody,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq] at h
  all_goals cases_type* And Exists
  all_goals try subst_vars
  case case6 fld _ _ _ step =>
    obtain ⟨n,rfl⟩ := queried step
    simp [TState.set,TState.adv]
  case case7 cells got _ guard step =>
    rcases tcIssue_cases step with ⟨_,_,rfl⟩|⟨_,_,rfl⟩
    · refine fold_some (f := Prod.fst) (g := Prod.snd) (.inr ?_)
      rw [List.map_fst_zip (by simp [tcPack,((Option.guard_eq_some' _).mp guard).1,Front.tcCells_length got])]
      exact hit
    cases ok
  all_goals try simp [TState.set,TState.adv]
  all_goals
    obtain ⟨_,_,eq,reg⟩ := meetStep_unfaulted ‹_› ok
    rw [reg]
    first
      | obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp eq
      | cases eq
    rcases hit with rfl|rfl <;> simp only [TState.set,ite_true,Option.isSome_some] <;> split <;> rfl

/-- The count of the cluster barrier's halves an instruction passes. -/
def halves : Instr Nat → Nat
  | .cluArrive _ | .cluWait => 1
  | _ => 0

private theorem fold_same {A : Type} {f g : A → Nat} (xs : List A) (s : State) :
    (xs.foldl (fun t x => t.set (f x) (g x)) s).policies = s.policies ∧
      (xs.foldl (fun t x => t.set (f x) (g x)) s).clu = s.clu := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih => exact ih _

private theorem met {x : Nat} {ord ok : Bool} {mt : Meet} {rest : List (List (Ev L))} {t : Option State}
    (h : meetStep e s i x ord mt rest t ok = some (r,z))
    (same : ∀ u ∈ t, u.policies = s.policies ∧ u.clu = s.clu + halves i) :
    z.policies = s.policies ∧ (z.fault = false → z.clu = s.clu + halves i) := by
  simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  split at h
  · cases t with
    | none => cases h; exact ⟨rfl,fun bad => by cases bad⟩
    | some u => cases h; exact ⟨(same u rfl).1,fun _ => (same u rfl).2⟩
  cases h
  exact ⟨rfl,fun bad => by cases bad⟩

private theorem allocator {x : Nat} {mt : Meet} {rest : Unit → Option (List (List (Ev L)))} {after : List (List (Ev L))}
    (h : tcStep e s i x mt rest after = some (r,z)) (none' : halves i = 0) :
    z.policies = s.policies ∧ (z.fault = false → z.clu = s.clu + halves i) := by
  unfold tcStep at h
  dsimp only at h
  split at h <;> obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h <;>
    exact met h (fun u hu => by cases hu; exact ⟨rfl,by rw [none']; rfl⟩)

set_option maxHeartbeats 2000000 in
theorem counted (known : (uses i).isSome) (run : Took e s i r z) :
    z.policies = s.policies ∧ (z.fault = false → z.clu = s.clu + halves i) := by
  obtain ⟨c,h⟩ := run
  revert known
  fun_cases uses i <;> intro known <;> (try cases known; done)
  all_goals
    simp only [Instr.step,loadStep,iter,runBody,tcIssue,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  all_goals try cases_type* And Exists
  all_goals try subst_vars
  case case2 => exact ⟨(fold_same _ s).1,fun _ => (fold_same _ s).2⟩
  case case3 => exact ⟨(fold_same (A := Nat × Val × Nat) (f := Prod.fst) (g := fun x => x.2.2) _ s).1,
    fun _ => (fold_same (A := Nat × Val × Nat) (f := Prod.fst) (g := fun x => x.2.2) _ s).2⟩
  case case6 step => obtain ⟨n,rfl⟩ := queried step; exact ⟨rfl,fun _ => rfl⟩
  case case7 step => exact met step (fun u hu => by cases hu; exact fold_same _ s)
  all_goals first
    | exact ⟨rfl,fun _ => rfl⟩
    | exact allocator ‹_› rfl
    | exact met ‹_› (fun u hu => by cases hu; exact ⟨rfl,rfl⟩)
    | exact met ‹_› (fun u hu => by obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hu; exact ⟨rfl,rfl⟩)

end Lachesis.Project.Defined
