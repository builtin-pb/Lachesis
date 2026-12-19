import Proofs.FA4.Invariance.Execution
import Proofs.FA4.Output.Realize

/-!
# Realizing particular choices in independent instructions

At each program counter and list of source words, choose an allowed
approximation whenever one exists.
-/

namespace Lachesis.FA4.Out.Witness

open Lachesis.Front Lachesis.Exist

variable {ℓ : KLaunch} {d : KDecoded} {φ : Nat → List Nat → Nat}
  {c t : Nat} {s z : TState Reg} {r : StepOut Loc} {M : Mem Loc}

theorem possible (d : KDecoded) : ∃ φ, Legal d φ := by
  have choose (pc : Nat) (vs : List Nat) :
      ∃ n, ∀ g op ftz dst srcs, d.body[pc]? = some (g,.approx op ftz dst srcs) →
        ∀ y, Float.Holds op ftz vs y → Float.Holds op ftz vs n := by
    by_cases has : ∃ g op ftz dst srcs y, d.body[pc]? = some (g,.approx op ftz dst srcs) ∧
        Float.Holds op ftz vs y
    · obtain ⟨_,_,_,_,_,y,h,hy⟩ := has
      refine ⟨y,fun _ _ _ _ _ h' _ _ => ?_⟩
      cases h.symm.trans h'
      exact hy
    exact ⟨0,fun _ _ _ _ _ h y hy => (has ⟨_,_,_,_,_,y,h,hy⟩).elim⟩
  choose φ h using choose
  exact ⟨φ,h⟩

theorem dependent {e : Env Reg Loc}
    (dep : ∀ g i, e.code[s.pc]? = some (g,i) → independent i = false) :
    ApproxStep φ e s z := by
  intro _ _ _ _ _ h
  cases dep _ _ h

private theorem approx {g op ftz dst srcs} (hφ : Legal d φ)
    (line : (ℓ.env d c t).code[s.pc]? = some (g,.approx op ftz dst srcs))
    (on_ : g.eval (ℓ.env d c t) s = some true)
    (valid : Valid (ℓ.env d c t) s r z) :
    ∃ q, Single.Accepted d.V.spaceOf M 0 s (Instr.step (ℓ.env d c t) s (.approx op ftz dst srcs) q) ∧
      ∀ r' z', Instr.step (ℓ.env d c t) s (.approx op ftz dst srcs) q = some (r',z') →
        ApproxStep φ (ℓ.env d c t) s z' := by
  obtain ⟨ch,h⟩ := Flow.took line on_ valid.fault valid
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨vs,hvs,_,ha,_,hy,_⟩ := h
  unfold Float.stepApprox at hy
  split at hy
  · rename_i he
    have law : Float.Holds op ftz vs (φ s.pc vs) :=
      hφ _ _ _ _ _ _ _ line _ (he.symm ▸ ch.2)
    let q : Float.ApproxChoice op ftz := ⟨(vs,φ s.pc vs),law⟩
    have step : Instr.step (ℓ.env d c t) s (.approx op ftz dst srcs) q =
        some (⟨[],[]⟩,(s.set dst (φ s.pc vs)).adv) := by
      simp only [Instr.step,hvs,ha,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
      simp [Float.stepApprox,q]
    refine ⟨q,by rw [step]; exact ⟨trivial,rfl,rfl,by simp,by simp⟩,?_⟩
    intro r' z' hz _ _ _ _ _ l _ _ vals
    cases step.symm.trans hz
    cases line.symm.trans l
    cases hvs.symm.trans vals
    simp [TState.adv]
  · contradiction

theorem replay (M : Mem Loc) (hφ : Legal d φ)
    {g i} (line : (ℓ.env d c t).code[s.pc]? = some (g,i))
    (off : g.eval (ℓ.env d c t) s = some false ∨ independent i)
    (h : Valid (ℓ.env d c t) s r z)
    (nomap : ∀ u ∈ r.unit, ∀ x ∈ u, ∀ b ok, x.op.operand? ≠ some (.map b ok)) :
    ∃ r' z', Valid (ℓ.env d c t) s r' z' ∧ Serial d.V.spaceOf M r' ∧
      z'.meets = s.meets ∧ z'.clu = s.clu ∧
      (∀ l o y, Ev.meet l o y ∉ r'.own.flatten) ∧
      (∀ n, Ev.issue (.tryCancel n) ∈ r'.own.flatten → n = 0) ∧
      ApproxStep φ (ℓ.env d c t) s z' := by
  by_cases ap : (∃ op ftz dst srcs, i = .approx op ftz dst srcs) ∧
      g.eval (ℓ.env d c t) s = some true
  · obtain ⟨⟨_,_,_,_,rfl⟩,on_⟩ := ap
    obtain ⟨q,hq,sel⟩ := approx (M := M) hφ line on_ h
    obtain ⟨r',z',he,hv,hs,hc,hz,hmeet,hcancel⟩ :=
      Single.accepted line h.fault on_ hq
    exact ⟨r',z',hv,hs,hc,hz,hmeet,hcancel,sel _ _ he⟩
  obtain ⟨r',z',hv,hs,hc,hz,hwr,hcan⟩ := Single.replay d.V.spaceOf M 0 line off h nomap
  refine ⟨r',z',hv,hs,hc,hz,hwr,hcan,fun _ _ _ _ _ l on_ => ?_⟩
  cases line.symm.trans l
  exact (ap ⟨⟨_,_,_,_,rfl⟩,on_⟩).elim

end Lachesis.FA4.Out.Witness
