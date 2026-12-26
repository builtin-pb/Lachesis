import Kernels.GemmFp4.Owned

namespace Lachesis.GemmFp4
open Front Static Warp Flow
set_option maxRecDepth 1800
set_option maxHeartbeats 400000

variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc}
  {env : Env Reg Loc} {i : Instr Nat} {p : Spot}
local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

variable {owner pc : Nat}

private theorem store {a : Nat} {xs : List (Src Nat)} {ls : List (List Loc)}
    (at_ : env.elems (.sp .shared) 4 xs.length a = some ls)
    (soft : ∀ fp ∈ ls, ∀ l ∈ fp, Direct pc owner true l)
    (run : Took env s (.st .weak (.sp .shared) 4 (.imm a) xs) r z) : Owned pc owner r := by
  obtain ⟨told,pick,step⟩ := run
  simp only [Instr.step,TState.val,at_,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.bind_some,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,rfl,_⟩ := step
  intro st hs b hb
  cases List.mem_singleton.mp hs
  obtain ⟨⟨l,c⟩,m,eq⟩ := List.mem_map.mp hb
  cases eq
  exact .data (soft _ (List.of_mem_zip m).1) rfl

theorem keep_owned (h : Contract ℓ text.program) (line : pc ∈ Stage.rows) {i j : Nat} (hi : i < 4) (hj : j < 4) {xs : List Nat} (four : xs.length = 4) {x : Nat → Nat}
    (run : Took Eₜ s (keep (rank t) t.2.val i j xs x) r z) : Owned pc t.1.val r := by
  have tid := t.2.isLt; have := h.threads
  have small : j ^^^ (t.2.val / 2 % 4) < 4 := Nat.xor_lt_two_pow (n := 2) hj (Nat.mod_lt _ (by decide))
  have at_ := h.elems (t := t) (w := 4) (m := xs.length) (o := stagedAt i + 64 * t.2.val + 16 * (j ^^^ (t.2.val / 2 % 4))) .own (by omega)
    (by unfold stagedAt; omega) (by rw [four]) (by rw [four]; unfold stagedAt; omega)
  unfold keep at run
  refine store (by rw [List.length_map]; exact at_) (fun fp m => ?_) run
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp m
  intro l mem
  obtain ⟨j,hj,rfl⟩ := mem_bytes.mp mem
  exact .inr ⟨_,rfl,.inr ⟨by unfold stagedAt;omega,rfl,line⟩⟩

theorem init_owned {u o n a : Nat} (hi : o + 8 ≤ 104)
    (at_ : env.mbar (.sp .shared) a = some (bytes u o 8))
    (run : Took env s (.mbInit (.imm a) (.imm n)) r z) : Owned pc owner r := by
  obtain ⟨told,pick,step⟩ := run
  simp only [Instr.step,TState.val,at_,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.bind_some,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,rfl,_⟩ := step
  simp [Owned]
  exact .word hi (.inr ⟨_,rfl⟩)

theorem wait_owned {u o a : Nat} (hi : o + 8 ≤ 104)
    (at_ : env.mbar (.sp .shared) a = some (bytes u o 8))
    {q : Rd} {sc : Scope} {d b : Nat} (run : Took env s (wait q sc d a b) r z) :
    Owned pc owner r := by
  obtain ⟨told,pick,step⟩ := run
  simp only [wait,Instr.step,TState.val,at_,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.bind_some,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  cases_type* And Exists
  subst_vars
  simp [Owned]
  exact ⟨.word hi (.inl rfl),.word hi (.inl rfl)⟩

end Lachesis.GemmFp4
