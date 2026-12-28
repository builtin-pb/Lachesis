import Kernels.GemmFp4.Seat
import Kernels.GemmFp4.Exchange
import Proofs.Kit.Cut
import Proofs.Kit.LemSync

/-! # Every load of the base follows a wait for 160 arrivals -/
namespace Lachesis.GemmFp4
open Front Warp Exec
open Flow (State Took)
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000

variable {ℓ : KLaunch} {t : Thread ℓ} {env : Env Reg Loc} {s z : State} {r : StepOut Loc}
  {issued : Thread ℓ → List (StepOut Loc)} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}

/-- The step into a load of the base, or into the first warp's release fence before it, is from the meeting or from between the two. -/
private theorem step_before (code : env.code = text.program.body)
    (v : Valid env s r z) (good : r.fails = false) (pc : z.pc = 367 ∨ 648 ≤ z.pc ∧ z.pc ≤ 650) :
    (s.pc = 648 ∨ s.pc = 649) ∨ (s.pc = 366 ∨ s.pc = 647) ∧ Took env s (.bar (.imm 2) (.imm 160) .sync) r z := by
  have jumps : (text.program.body.zipIdx.all fun (gi,p) => match gi.2 with
    | .bra q => q != 367 && q != 648 && q != 649 && (q != 650 || p == 648)
    | .brx .. => false
    | _ => true) = true := by by_reduction
  obtain ⟨g,i,site,facts⟩ := stepFacts v
  have next : z.pc = s.pc + 1 ∨ s.pc = 648 := by
    have safe := List.all_eq_true.mp jumps ((g,i),s.pc) (List.mk_mem_zipIdx_iff_getElem?.mpr (code ▸ site))
    dsimp only at safe
    have out := facts.pc good
    unfold nextPc at out
    split at out <;> try contradiction
    · have := Option.some.inj out
      simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at safe
      omega
    · have := Option.some.inj out
      have len : env.code.length = 892 := by rw [code]; decide +kernel
      omega
    · have := Option.some.inj out; omega
  refine or_iff_not_imp_left.mpr fun no => ⟨by omega,?_⟩
  have at_ : env.code[s.pc]? = some (none,.bar (.imm 2) (.imm 160) .sync) := by
    rw [code]
    rcases (show s.pc = 366 ∨ s.pc = 647 by omega) with e|e <;> rw [e] <;> by_reduction
  rw [Valid,at_] at v
  exact (post_of_step v).resolve_right (by rintro ⟨no,_⟩; cases no) |>.2

/-- A lane at a load of the base has passed the meeting. -/
theorem preceding {rs : List (StepOut Loc)} (x : Flow.Tape ((ℓ.prog text.program).env t) rs) :
    ∀ n ≤ rs.length, (∀ j < n, ∀ r, rs[j]? = some r → r.fails = false) → (x.st n).pc = 367 ∨ 648 ≤ (x.st n).pc ∧ (x.st n).pc ≤ 650 →
    ∃ j < n, ∃ r, rs[j]? = some r ∧ ((x.st j).pc = 366 ∨ (x.st j).pc = 647) ∧
      Took ((ℓ.prog text.program).env t) (x.st j) (.bar (.imm 2) (.imm 160) .sync) r (x.st (j+1))
  | 0, _, _, pc => by
    rw [show (x.st 0).pc = 0 by rw [x.start]; rfl] at pc; omega
  | n+1, le, quiet, pc => by
    have read := List.getElem?_eq_getElem (show n < rs.length by omega)
    rcases step_before rfl (x.step read) (quiet n (by omega) _ read) pc with e | ⟨e,took⟩
    · obtain ⟨j,lt,rest⟩ := preceding x n (by omega) (fun j lt => quiet j (by omega)) (by omega)
      exact ⟨j,by omega,rest⟩
    · exact ⟨n,by omega,_,read,e,took⟩

private theorem barrier_records
    (v : Took env s (.bar (.imm 2) (.imm 160) .sync) r z) (ok : r.fails = false) :
    ∃ u v, r.own[2]? = some [.acc ⟨[env.bar 2], .rmw (.strong (.relaxed,.release) .cta)
      (.bar (160,none) 0 160 (weight env)) none u⟩] ∧
      r.own[3]? = some [.acc ⟨[env.bar 2], .read (.strong .acquire .cta) (.wait (.past u.phase)) v⟩] := by
  obtain ⟨told,pick,step⟩ := v
  have cnt : env.barCount 160 true = some 160 := by simp [Env.barCount]
  simp only [Instr.step,TState.val,show s.barId env (.imm 2) = some 2 by rfl,
    show 160 % 2^32 = 160 by rfl,show (BarForm.sync (R := Nat) != .arrive) = true by rfl,
    cnt,Option.bind_eq_bind,Option.bind_some,Option.pure_def] at step
  rcases meetStep_cases step with ⟨_,rfl,_⟩|⟨_,rfl,_⟩
  · exact ⟨_,_,rfl,rfl⟩
  · simp [StepOut.fails] at ok

theorem gate_wait {stop : Thread ℓ → Nat} (hx : Window ℓ text.program issued X stop)
    {i : Nat} (le : i ≤ stop t) (run : Run ((ℓ.prog text.program).env t) ((ℓ.prog text.program).env t).start
      ((issued t).take i) s) (quiet : ∀ r ∈ (issued t).take i, r.fails = false)
    (site : s.pc = 367 ∨ s.pc = 650) :
    ∃ j < i, ∃ a b v, X.Writes a ∧ ¬X.IsInit a ∧ X.In a (.bar t.1 2) ∧
      X.ev b = .own t (t,j) 3 (.acc ⟨[.bar t.1 2], .read (.strong .acquire .cta)
        (.wait (.past (X.rv a).phase)) v⟩) := by
  obtain ⟨x,last⟩ := Flow.of_run run
  obtain ⟨j,small,r,read,_,took⟩ := preceding x _ le_rfl (fun _ _ r hit => quiet r (List.mem_of_getElem? hit)) (by rw [last]; omega)
  obtain ⟨u,v,a,b⟩ := barrier_records took (quiet r (List.mem_of_getElem? read))
  have lt : j < i := by rw [List.length_take] at small; omega
  rw [List.getElem?_take_of_lt lt] at read
  have own₁ : ownAt issued t j 2 0 = some (.acc ⟨[.bar t.1 2], .rmw (.strong (.relaxed,.release) .cta)
      (.bar (160,none) 0 160 (weight ((ℓ.prog text.program).env t))) none u⟩) := by
    rw [ownAt,read,Option.bind_some,a]; rfl
  have own₂ : ownAt issued t j 3 0 = some (.acc ⟨[.bar t.1 2], .read (.strong .acquire .cta)
      (.wait (.past u.phase)) v⟩) := by rw [ownAt,read,Option.bind_some,b]; rfl
  obtain ⟨p,ep⟩ := hx.done (lt.trans_le le) own₁
  obtain ⟨q,eq⟩ := hx.done (lt.trans_le le) own₂
  refine ⟨j,lt,p,q,v,by rw [Writes,acc?,ep]; rfl,by simp [IsInit,ep],?_,?_⟩
  · simp [In,fp,ep,Ev.fp]
  · have rv : X.rv p = u := by simp [Exec.rv,acc?,ep,Op.mapR,Op.rv?]
    rwa [rv]

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.gate_wait
