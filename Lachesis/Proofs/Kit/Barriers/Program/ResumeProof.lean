import Proofs.Kit.Barriers.Program.Resume
import Proofs.Kit.Barriers.Program.Transfer

/-!
# Register and control transfer through a missing step

`Past` can change a register only if some step of this line writes it.
An enabled instruction whose operands suffice for the ordinary evaluator
has a step, so it cannot be the source of such a change. An unknown guard
can itself cause failure and requires forgetting every possible write.
-/

namespace Lachesis.Flow.Barriers

open Front Prog

variable {L : Type} {e : Env Nat L} {ρ : Valuation} {b : Bank} {s s' : State}
  {inp : Inputs} {i : Instr Nat} {g : Guard Nat} {u : Uses}
  {ℓ : KLaunch} {d : KDecoded} {t : Fin ℓ.nctas × Fin ℓ.nthreads}

theorem past_regs [DecidableEq L] (line : e.code[s.pc]? = some (g,i)) (past : Past e s s') :
    ∀ k ∉ Warp.writesOf i, s'.regs k = s.regs k := by
  intro k hk
  rcases past.2.2.1 k with eq | ⟨a,r,z,pc,hv,ne⟩
  · exact eq
  apply False.elim
  apply ne
  cases hf : z.fault with
  | true => rw [Warp.fault_state hv hf]
  | false =>
    obtain ⟨_,_,_,site,F⟩ := Warp.stepFacts hv
    rw [pc,line] at site
    cases site
    exact (F.regs hf k hk).symm

private theorem silent_plain {w p q : Nat} {b' : Bank}
    (hs : silent id w p b i = some (q,b')) : i.mask = none := by
  cases i <;> first | rfl | contradiction

private theorem resume_core (mapped : ∀ n, n < PTX.ctaSharedWindow → e.mapa n 0 = some n)
    (hw : inp.window = e.window) (h : Holds ρ b s)
    (pres : ∀ k ∉ Warp.writesOf i, s'.regs k = s.regs k)
    (taken : i.mask = none → Can e s i → ∃ r, Took e s i r s') :
    Holds ρ (resumeBank inp b s.pc i) s' := by
  unfold resumeBank
  dsimp only
  split_ifs with keep
  · exact Queries.ignores h pres
  unfold revise
  cases hs : silent id inp.window s.pc b i with
  | some pair =>
    obtain ⟨q,b'⟩ := pair
    rw [hw] at hs
    have ok := silent_ok (e := e) (reduce := id) (fun _ => rfl) h hs
    obtain ⟨r,ht⟩ := taken (silent_plain hs) ok.1
    exact (ok.2 r _ ht).2.2.2
  | none =>
    simp only
    split
    · rename_i dst a
      have good : (constant inp b a).any (fun n => decide (n < PTX.ctaSharedWindow)) = true := by
        simpa using keep
      simp only [Option.any_eq_true,decide_eq_true_eq] at good
      obtain ⟨n,hx,lo⟩ := good
      have step : Instr.step e s (.mapa dst a (.imm 0)) () =
          some (⟨[],[]⟩,(s.set dst n).adv) := by
        simp [Instr.step,constant_eq hw h hx,show s.val e (.imm 0) = some 0 from rfl,
          mapped n lo]
      obtain ⟨r,⟨⟩,hit⟩ := taken rfl ⟨(),_,_,step⟩
      obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj (hit.symm.trans step))
      rw [hx]
      exact (h.set (fits_term.mpr rfl) dst).adv
    · exact (keep rfl).elim
    · exact (keep rfl).elim
    · intro k v hv
      obtain ⟨hm,hit⟩ := erased _ hv
      rw [pres k hm]
      exact h hit

private theorem resume_map (shape : ℓ.cluster = (1,1,1)) (t : Fin ℓ.nctas × Fin ℓ.nthreads)
    (n : Nat) (lo : n < PTX.ctaSharedWindow) : ((ℓ.prog d).env t).mapa n 0 = some n := by
  change (ℓ.env d t.1 t.2).mapa n 0 = some n
  rw [KLaunch.mapa_one shape]
  simp [mapaOf,Nat.div_eq_of_lt lo,Nat.mod_eq_of_lt lo]

theorem resume_took {r : StepOut Loc} (shape : ℓ.cluster = (1,1,1))
    (hw : inp.window = ((ℓ.prog d).env t).window) (h : Holds ρ b s)
    (ht : Took ((ℓ.prog d).env t) s i r s') (live : s'.fault = false) :
    Holds ρ (resumeBank inp b s.pc i) s' := by
  obtain ⟨c,hc⟩ := ht
  exact resume_core (resume_map shape t) hw h ((Warp.instr_facts (g := none) rfl hc).regs live)
    (fun _ _ => ⟨r,c,hc⟩)

private theorem past_dest [DecidableEq L] (line : e.code[s.pc]? = some (g,i))
    (supports : uses i = some u) (past : Past e s s')
    (blocked : branch b g = some true → i.mask = none → Can e s i → False) :
    s'.pc = dest e.code.length s.pc i ∨ branch b g ≠ some true ∧ s'.pc = s.pc+1 ∨
      i.mask.isSome ∧ s'.pc = s.pc := by
  have fall (eq : s'.pc = s.pc+1) :
      s'.pc = dest e.code.length s.pc i ∨ branch b g ≠ some true ∧ s'.pc = s.pc+1 := by
    by_cases on : branch b g = some true
    · left
      cases i <;> first | exact eq | exact (blocked on rfl ⟨(),_,_,rfl⟩).elim
    exact .inr ⟨on,eq⟩
  rw [← or_assoc]
  rcases past.2.1 with eq | ⟨a,r,z,pc,hv,eq⟩
  · exact .inl (fall eq)
  have ha : e.code[a.pc]? = some (g,i) := by rw [pc,line]
  cases hf : z.fault with
  | true =>
    obtain ⟨_,_,_,_,site,mask,_⟩ := Warp.step_fault hv hf
    rw [ha] at site
    cases site
    exact .inr ⟨mask,eq.trans ((congrArg TState.pc (Warp.fault_state hv hf)).trans pc)⟩
  | false =>
    obtain ⟨_,_,_,site,F⟩ := Warp.stepFacts hv
    rw [ha] at site
    cases site
    unfold Valid at hv
    rw [ha] at hv
    rcases post_of_step hv with ⟨on,_⟩ | ⟨_,_,rfl⟩
    · exact .inl (.inl (by rw [eq,dest_of_next supports on (F.pc hf),pc]))
    exact .inl (fall (eq.trans (congrArg (· + 1) pc)))

theorem resume_past (shape : ℓ.cluster = (1,1,1))
    (hw : inp.window = ((ℓ.prog d).env t).window) (h : Holds ρ b s)
    (line : ((ℓ.prog d).env t).code[s.pc]? = some (g,i)) (supports : uses i = some u)
    (no : NoStep ((ℓ.prog d).env t) s) (past : Past ((ℓ.prog d).env t) s s')
    (fault : s.fault = true → i.mask.isSome ∧ g.eval ((ℓ.prog d).env t) s = some true) :
    branch b g ≠ some false ∧
    (s'.pc = dest ((ℓ.prog d).env t).code.length s.pc i ∨
      branch b g ≠ some true ∧ s'.pc = s.pc+1 ∨ i.mask.isSome ∧ s'.pc = s.pc) ∧
    Holds ρ (if branch b g == some true then resumeBank inp b s.pc i else Queries.forget b i) s' := by
  have blocked (on : branch b g = some true) (mask : i.mask = none)
      (can : Can ((ℓ.prog d).env t) s i) : False := by
    cases clean : s.fault with
    | true =>
      have bad := (fault clean).1
      rw [mask] at bad
      contradiction
    | false =>
      obtain ⟨r,z,hv⟩ := can.valid line (h.branch _ on) clean
      exact no.2 r z hv
  refine ⟨?_,past_dest line supports past blocked,?_⟩
  · intro off
    have guard := h.branch ((ℓ.prog d).env t) off
    cases clean : s.fault with
    | false => exact no.2 _ _ (skip line guard clean).1
    | true => cases guard.symm.trans (fault clean).2
  · have pres := past_regs line past
    split
    · rename_i enabled
      exact resume_core (resume_map shape t) hw h pres fun mask can =>
        (blocked (beq_iff_eq.mp enabled) mask can).elim
    exact Queries.ignores h pres

end Lachesis.Flow.Barriers
