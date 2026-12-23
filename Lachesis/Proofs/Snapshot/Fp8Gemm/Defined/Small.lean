import Proofs.Snapshot.Fp8Gemm.Defined.Stage

/-! # The loader's position along `K` stays a multiple of the box

Two registers hold it, and three lines write them. -/
namespace Lachesis.Gemm.Defined
open Front Project Flow

/-- The lines that write these registers. -/
def writers : List Flow.Line := [(none,.alu .mov 369 [.imm 0]),(none,.alu (.add 32) 369 [.reg 369,.imm 128]),
  (none,.alu (.shl 32) 428 [.reg 367,.imm 7])]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem writersOnly : program.body.all (fun l =>
    ([369,428].all fun d => !(Instr.dsts l.2).contains d) || writers.contains l) = true := by by_reduction

theorem unset : program.sregs[369]? = none ∧ program.sregs[428]? = none := by
  exact ⟨by by_reduction,by by_reduction⟩

section
variable {L : Type} {e : Env Nat L} {s z : State} {r : StepOut L} {d : Nat}

theorem moved {x : Src Nat} (run : Took e s (.alu .mov d [x]) r z) : ∃ n, s.val e x = some n ∧ z.regs d = some n := by
  obtain ⟨n,run⟩ := run
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq,
    List.mapM_cons,List.mapM_nil,Option.guard_eq_some'] at run
  obtain ⟨_,⟨y,hy,_,rfl,rfl⟩,_,⟨_,made⟩,_,rfl⟩ := run
  have : n = y := by simpa [AluOp.gives,AluOp.unspec,AluOp.apply] using made
  exact ⟨y,hy,by simp [TState.set,TState.adv,this]⟩

theorem stepped {w a m : Nat} (run : Took e s (.alu (.add w) d [.reg a,.imm m]) r z) :
    ∃ n, s.regs a = some n ∧ z.regs d = some ((n+m)%2^w) := by
  obtain ⟨n,run⟩ := run
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq,
    List.mapM_cons,List.mapM_nil,Option.guard_eq_some',TState.val] at run
  obtain ⟨_,⟨y,hy,_,⟨_,rfl,_,rfl,rfl⟩,rfl⟩,_,⟨_,made⟩,_,rfl⟩ := run
  have : n = (y+m)%2^w := by simpa [AluOp.gives,AluOp.unspec,AluOp.apply] using made
  exact ⟨y,hy,by simp [TState.set,TState.adv,this]⟩

theorem doubled {w a m : Nat} (le : m % 2^32 ≤ w) (run : Took e s (.alu (.shl w) d [.reg a,.imm m]) r z) :
    ∃ n, z.regs d = some (n*2^(m%2^32)%2^w) := by
  obtain ⟨n,run⟩ := run
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq,
    List.mapM_cons,List.mapM_nil,Option.guard_eq_some',TState.val] at run
  obtain ⟨_,⟨y,hy,_,⟨_,rfl,_,rfl,rfl⟩,rfl⟩,_,⟨_,made⟩,_,rfl⟩ := run
  have : n = (y <<< Nat.min (m%2^32) w)%2^w := by simpa [AluOp.gives,AluOp.unspec,AluOp.apply] using made
  exact ⟨y,by simp only [TState.set,TState.adv,this,ite_true,show Nat.min (m%2^32) w = m%2^32 from Nat.min_eq_left le,Nat.shiftLeft_eq]⟩

end

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {h : Host ℓ program a b c} (v : View h runs G) {t : Thread ℓ} {k : Nat}

theorem facts (live : k ≤ (runs t).length) (good : ∀ j < k, Ready ((ℓ.prog program).env t) ((v.run t).st j)) :
    ∀ d ∈ [369,428], ∀ n, ((v.run t).st k).regs d = some n → n%128 = 0 := by
  induction k with
  | zero =>
    intro d mem n hd
    rw [v.start] at hd
    change (program.sregs[d]?).map _ = some n at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · rw [unset.1] at hd; cases hd
    rw [unset.2] at hd; cases hd
  | succ k ih =>
    have before := ih (by omega) (fun j lt => good j (by omega))
    intro d listed n hd
    have valid := (good k (Nat.lt_succ_self k)).valid ((v.run t).step (List.getElem?_eq_getElem (by omega : k < (runs t).length)))
    obtain ⟨start,g,i,site,known⟩ := Warp.stepFacts valid
    cases bad : ((v.run t).st (k+1)).fault with
    | true => rw [Warp.fault_state valid bad] at hd; exact before d listed n hd
    | false =>
    obtain ⟨keep,off,on⟩ := effect valid bad site
    by_cases mine : d ∈ Instr.dsts i
    swap
    · rw [keep d mine] at hd
      exact before d listed n hd
    have line := List.all_eq_true.mp writersOnly _ (List.mem_of_getElem? site)
    have mem : (g,i) ∈ writers := by
      have : ([369,428].all fun d => !(Instr.dsts i).contains d) = false := by
        rw [List.all_eq_false]
        exact ⟨d,listed,by simpa using mine⟩
      rw [this,Bool.false_or] at line
      simpa using line
    simp only [writers,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
    rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> obtain rfl := List.mem_singleton.mp mine
    · obtain ⟨n',hn,eq⟩ := moved (on rfl)
      rw [eq] at hd; cases hd; cases hn; rfl
    · obtain ⟨n',hn,eq⟩ := stepped (on rfl)
      rw [eq] at hd; obtain rfl := Option.some.inj hd
      have := before 369 listed _ hn
      omega
    obtain ⟨n',eq⟩ := doubled (by decide) (on rfl)
    rw [eq] at hd; obtain rfl := Option.some.inj hd
    rw [show 7 % 2^32 = 7 from rfl]; omega

end Lachesis.Gemm.Defined
