import Proofs.Snapshot.Fp8Gemm.Bound.Runs
import Proofs.Snapshot.Fp8Gemm.CLC.Retry
import Proofs.Snapshot.Fp8Gemm.Fitness

/-! # What safety of the kernel is made of

Each part below is about one location, one event or one proposed stall. Boundedness and the retry rule are proved for
every launch already, and a complete run exists once the program is safe. -/
namespace Lachesis.Gemm
open Front Project Flow

variable {ℓ : KLaunch} {a b c : Nat}

/-- One location is free of races, and no access reads leftover contents from it. -/
structure Settled {I : Ids} [I.One] {E : Type} (G : Exec I E) (l : I.Loc) : Prop where
  race : ¬G.RaceAt l
  fed : ∀ {w r}, G.rf w l r → G.obj r = false → G.wv w ≠ .leftover

/-- The obligations on the runs, stopped anywhere, of one launch. -/
structure Sound (ℓ : KLaunch) : Prop where
  settled : ∀ {runs}, (ℓ.prog program).Runs runs → ∀ {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E},
    (ℓ.prog program).Executes runs G → G.Admitted → ∀ l, Settled G l
  windows : ∀ {runs}, (ℓ.prog program).Runs runs → ∀ {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E},
    (ℓ.prog program).Executes runs G → G.Admitted → ¬G.UnwaitedPhase
  valid : ∀ {runs}, (ℓ.prog program).Runs runs → ∀ {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E},
    (ℓ.prog program).Executes runs G → G.Admitted → ¬G.Invalid
  ends : ∀ {runs}, (ℓ.prog program).Runs runs → (ℓ.prog program).Complete runs →
    ∀ {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E},
    (ℓ.prog program).Executes runs G → G.Admitted → ¬G.OutsideLifetime ∧ ¬G.Leak
  defined : ¬(ℓ.prog program).Undefined
  moves : ¬(ℓ.prog program).Hangs

set_option maxRecDepth 64000 in
theorem coherent : program.body.all (fun l => !(l.2 matches .ldNc ..)) = true := by by_reduction

/-- No load is non-coherent. -/
theorem plain {runs} (hr : (ℓ.prog program).Runs runs) {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
    (hx : (ℓ.prog program).Executes runs G) {e : E} : ¬G.IsNc e := by
  refine hx.coherent hr (fun t g k ds x mem => ?_) e
  have := List.all_eq_true.mp coherent _ mem
  simp at this

/-- The claim, from the obligations of every launch the host makes. -/
theorem claim (sound : ∀ {ℓ a b c}, Host ℓ program a b c → Sound ℓ) : KernelClaim text Contract := by
  rw [claim_iff_safe]
  rintro ℓ ⟨a,b,c,h⟩
  have s := sound h
  have right {runs} (hr : (ℓ.prog program).Runs runs) {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
      (hx : (ℓ.prog program).Executes runs G) (ad : G.Admitted) : ¬G.Wrong := by
    rintro (⟨l,race⟩|⟨r,data,w,l,rf,left⟩|bad|bad|⟨r,w,nc,wr,real,_⟩|bad)
    · exact (s.settled hr hx ad l).race race
    · exact (s.settled hr hx ad l).fed rf data left
    · exact s.windows hr hx ad bad
    · exact s.valid hr hx ad bad
    · exact plain hr hx nc
    exact CLC.safe_requests h hr hx ad bad
  exact ⟨s.defined,⟨Bound.budget ℓ,fun runs hr E G hx ad => ⟨Bound.bounded h hr hx ad,right hr hx ad,
    fun done bad => bad.elim (right hr hx ad) fun last =>
      last.elim (s.ends hr done hx ad).1 (s.ends hr done hx ad).2⟩⟩,s.moves⟩

end Lachesis.Gemm
