import Kernels.MegaMoeEightGpus.WriterEvents

/-!
# A rank tells the others that its tokens are there

The way that `red.release.sys` and `ld.acquire.sys` make from rank to rank (`Run.signal`), and what a peer sees of the writer's stores at its end (`Run.peer_read`, `Run.peer_copy`). -/

namespace Lachesis.MegaMoeEightGpus
open Front Exec

namespace Run
variable {S : Launches} {C : Calls} {X : Run S C} {n m j r : Nat} {a b c s w f g u v : X.E} {t t' t₁ t₂ : Threads S}

/-- An access that is no `ld.global.nc` is generic. -/
theorem generic_own {q k} {x : Access Loc Empty .thread} (h : X.H.ev u = .own t q k (.acc x)) (hx : ∀ z, x.op ≠ .nc z) : X.H.proxy u = .generic := by
  obtain ⟨fp, op⟩ := x
  cases op <;> first | exact (hx _ rfl).elim | simp [proxy, h]

omit X in
theorem _root_.Lachesis.MegaMoeEightGpus.op_same {E : Type} (f : Empty → E) (o : Op Empty .thread) : (o.mapR f).acq = o.acq ∧ (o.mapR f).rel = o.rel ∧ (o.mapR f).scope? = o.scope? ∧ (o.mapR f).readOp = o.readOp ∧ (o.mapR f).query = o.query := by
  cases o with
  | read s u v => cases s <;> (try rename_i a _; cases a) <;> rcases u with _ | c | c <;> (try cases c) <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | rmw s u b v => cases s <;> (try rename_i a _; obtain ⟨a, a'⟩ := a; cases a <;> cases a') <;> rcases b with _ | _ <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | write s n => cases s <;> (try rename_i a _; cases a) <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | nc | fresh => exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- What an access of a thread's is, read off its record. -/
theorem read_off {q k} {x : Access Loc Empty .thread} (h : X.H.ev u = .own t q k (.acc x)) : X.H.acc? u = some ⟨.thread, x.op.mapR Empty.elim⟩ ∧ X.H.acq u = x.op.acq ∧ X.H.rel u = x.op.rel ∧ X.H.scope? u = x.op.scope? ∧ ¬X.H.IsRestrictedFence u := by
  have ac : X.H.acc? u = some ⟨.thread, x.op.mapR Empty.elim⟩ := by simp only [acc?, h]
  obtain ⟨h1, h2, h3, -⟩ := op_same (E := X.E) Empty.elim x.op
  refine ⟨ac, ?_, ?_, ?_, ?_⟩
  · simp only [Exec.acq, h, ac, Option.any_some, h1]
  · simp only [Exec.rel, h, ac, Option.any_some, h2]
  · simp only [Exec.scope?, h, ac, Option.bind_some, h3]
  · rintro ⟨_, _, _, _, h'⟩; rw [h] at h'; cases h'

theorem not_same {q k q' k' x y} (hu : X.H.ev u = .own t q k x) (hv : X.H.ev v = .own t' q' k' y) (ne : t ≠ t') : X.H.thOf u ≠ X.H.thOf v := by
  simpa [Exec.thOf, hu, hv] using ne

/-- **One hop of a word that all ranks count in**: a read of it, a `red`'s too, takes it from a write; both are at `.sys`, of the same bytes, whatever the addresses. -/
theorem hop {q k q' k'} {x y : Access Loc Empty .thread} (hu : X.H.ev u = .own t q k (.acc x)) (hv : X.H.ev v = .own t' q' k' (.acc y)) (su : x.op.scope? = some .sys) (sv : y.op.scope? = some .sys)
    (fp : X.H.SameFp u v) (ad : X.H.address u = X.H.address v ∨ t ≠ t') (rf : X.H.ReadsFrom u v) : X.H.Hop u v := by
  obtain ⟨-, -, -, h1, -⟩ := read_off hu
  obtain ⟨-, -, -, h2, -⟩ := read_off hv
  exact hop_sys rf fp (generic_own hu fun z e => by rw [e] at su; cases su) (generic_own hv fun z e => by rw [e] at sv; cases sv) (h1.trans su) (h2.trans sv) (ad.imp_right (not_same hu hv))

/-- **From a release at `.sys` to the acquire at `.sys` that reads it**, or that reads it through the `red`s of others. -/
theorem signal {q k q' k'} {x y : Access Loc Empty .thread} (hu : X.H.ev u = .own t q k (.acc x)) (hv : X.H.ev v = .own t' q' k' (.acc y)) (su : x.op.scope? = some .sys) (sv : y.op.scope? = some .sys) (ru : x.op.rel = true) (av : y.op.acq = true)
    (rv : y.op.readOp = true) (qv : y.op.query = false) (fp : X.H.SameFp u v) (ne : t ≠ t') (o : Relation.TransGen X.H.Hop u v) : X.H.BaseEdge u v := by
  obtain ⟨-, -, r1, h1, f1⟩ := read_off hu
  obtain ⟨ac, a2, -, h2, f2⟩ := read_off hv
  obtain ⟨-, -, -, o1, o2⟩ := op_same (E := X.E) Empty.elim y.op
  exact sync_sys o fp (r1.trans ru) (a2.trans av) ⟨_, ac, o1.trans rv, fun h => by rw [show (y.op.mapR _).query = _ from o2, qv] at h; cases h⟩
    (generic_own hu fun z e => by rw [e] at su; cases su) (generic_own hv fun z e => by rw [e] at sv; cases sv) (h1.trans su) (h2.trans sv) (.inr (not_same hu hv ne)) (fun e => not_same hu hv ne (congrArg _ e)) f1 f2

end Run
end Lachesis.MegaMoeEightGpus
