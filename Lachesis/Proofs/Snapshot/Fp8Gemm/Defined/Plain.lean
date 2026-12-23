import Proofs.Snapshot.Fp8Gemm.Defined.Writes

/-! # Instructions that step whenever their operands have values -/
namespace Lachesis.Project.Defined
open Flow Warp

variable {L : Type} {e : Env Nat L} {s : State} {i : Instr Nat} {xs : List (Src Nat)}

def plain : Instr Nat → Bool
  | .alu o _ xs => xs.length == o.arity && o.supports AluOp.bounded
  | .barWarp (.imm m) => m == full
  | .unpack .. | .bra _ | .fence _ | .groupCommit _ | .asyncWait _ | .exit | .clcQuery _ _ _ none | .shfl .. | .tcWait _ => true
  | _ => false

private theorem single {A B : Type} {f : A → Option B} {a : A} {bs : List B} (h : [a].mapM f = some bs) : ∃ b, f a = some b := by
  cases eq : f a with
  | none => simp [eq] at h
  | some b => exact ⟨b,rfl⟩

private theorem imm {n : Nat} : s.val e (.imm n) = some n := rfl

theorem plain.can (ok : plain i) (known : uses i = some xs) (args : (xs.mapM (s.val e)).isSome) : Can e s i := by
  obtain ⟨vs,args⟩ := Option.isSome_iff_exists.mp args
  revert known
  fun_cases uses i <;> intro known <;> (try cases known; done) <;> (try cases ok; done) <;> cases known
  case case1 o d =>
    simp only [plain,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨n,hn⟩ := o.exists_result ok.2 vs
    exact ⟨n,_,_,by simp only [Instr.step,args,Option.bind_eq_bind,Option.bind_some,Option.pure_def,guard,ok.1,hn,and_self,ite_true]; rfl⟩
  case case2 => obtain ⟨n,hn⟩ := single args; exact ⟨(),_,_,by simp only [Instr.step,hn,Option.bind_eq_bind,Option.bind_some]; rfl⟩
  case case6 fld _ =>
    obtain ⟨n,hn⟩ := single args
    cases fld with
    | none => exact ⟨(),_,_,by simp only [Instr.step,hn,Option.bind_eq_bind,Option.bind_some]; rfl⟩
    | some _ => cases ok
  case case18 =>
    obtain ⟨n,hn⟩ := single args
    refine ⟨(fun _ => none,.num 0,.num 0),?_⟩
    simp only [Instr.step,hn,imm,Option.bind_eq_bind,Option.bind_some,meetStep,Instr.mask]
    exact ⟨_,_,rfl⟩
  case case21 m _ =>
    cases m <;> try cases ok
    obtain rfl := beq_iff_eq.mp ok
    exact ⟨(fun _ => none,.num 0,.num 0),_,_,rfl⟩
  case case33 => exact ⟨(fun _ => none,.num 0,.num 0),_,_,rfl⟩
  all_goals exact ⟨(),_,_,rfl⟩

/-- A half of the cluster barrier, in its turn. -/
theorem half (turn : i = .cluWait ∧ s.clu % 2 = 1 ∨ (∃ o, i = .cluArrive o) ∧ s.clu % 2 = 0) : Can e s i := by
  rcases turn with ⟨rfl,odd⟩|⟨⟨o,rfl⟩,even⟩
  · refine ⟨((fun _ => none,.num 0,.num 0),.num 0),?_⟩
    simp only [Instr.step,guard,odd,ite_true,Option.bind_eq_bind,Option.pure_def,Option.bind_some,meetStep,Instr.mask,TState.val]
    exact ⟨_,_,rfl⟩
  refine ⟨((fun _ => none,.num 0,.num 0),.num 0),?_⟩
  simp only [Instr.step,guard,even,ite_true,Option.bind_eq_bind,Option.pure_def,Option.bind_some,meetStep,Instr.mask,TState.val]
  exact ⟨_,_,rfl⟩

end Lachesis.Project.Defined
