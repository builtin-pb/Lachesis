import Proofs.Snapshot.Fp8Gemm.View

/-!
# One choice of record boundaries for every worker role

Keep the loop header and the journal in the same coordinate system.
For an unreached role the indices can be arbitrary after the cut.
Statements about roles up to an actual record never depend on that
extension. A single role can have several loops within a visit.
-/
namespace Lachesis.Gemm.View

open Front Project Flow Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} (v : View h runs G) (t : Thread ℓ)
  {i j k : Nat} {d : Client}

def assigned (d : Client) : Prop := job (ℓ.clusters.rank t.1) (t.2.val/32) = .work d

section
variable {t} {u : Fin ℓ.nctas} {x : Actor}

/-- The lanes of a warp have one role. -/
theorem assigned.mate {y : Thread ℓ} (role : assigned t d) (cta : y.1.val = t.1.val) (warp : y.2.val/32 = t.2.val/32) :
    assigned y d := by
  unfold assigned at role ⊢; rw [cta,warp]; exact role

theorem assigned.reader (role : assigned (place h u x) d) : x ∈ readers :=
  reader_iff.mpr (by rw [assigned,place_job] at role; rw [role]; nofun)

theorem assigned.mma_warp (role : assigned t .mma) : t.2.val/32 = 0 := by
  unfold assigned job at role; split_ifs at role <;> simp_all

theorem assigned.loader_warp (role : assigned t .loader) : t.2.val/32 = 2 := by
  unfold assigned job at role; split_ifs at role <;> simp_all

theorem _root_.Lachesis.Gemm.loader_role (r : Fin 4) (l : Fin 32) : assigned (place h u (loader r l)) .loader := place_job h u _
end

structure Entries (head : Nat → Nat) : Prop where
  base : v.entry t ≤ head 0
  grows : StrictMono head
  forRole : ∀ d : Client, assigned t d → v.entry t ≤ (runs t).length →
    ∃ site, Session d (v.run t) (v.entry t) (v.book t).last head site ∧
      v.book t = history d (v.run t) (v.book t).last site

theorem positions : ∃ start, Entries v t start := by
  by_cases active : (∃ d, assigned t d) ∧ v.entry t ≤ (runs t).length
  · obtain ⟨⟨d,hd⟩,le⟩ := active
    obtain ⟨head,site,s,z⟩ := (v.log t).work d hd le
    refine ⟨head,s.setup.le,s.visits.grows,?_⟩
    intro d' hd' _
    cases Eq.trans (Eq.symm hd) hd'
    exact ⟨_,s,z⟩
  exact ⟨fun j => v.entry t+j,le_rfl,fun i j h => Nat.add_lt_add_left h _,
    fun d hd le => (active ⟨⟨d,hd⟩,le⟩).elim⟩

noncomputable def head := (v.positions t).choose

theorem grows : StrictMono (v.head t) := (v.positions t).choose_spec.grows

theorem lower (i) : v.entry t ≤ v.head t i :=
  (v.positions t).choose_spec.base.trans ((v.grows t).monotone (Nat.zero_le _))

theorem turns (role : assigned t d) (le : v.entry t ≤ (runs t).length) :
    ∃ site, Session d (v.run t) (v.entry t) (v.book t).last (v.head t) site ∧
      v.book t = history d (v.run t) (v.book t).last site :=
  (v.positions t).choose_spec.forRole d role le

theorem header (role : assigned t d)
    (hi : i ≤ (v.book t).last) (live : v.head t i ≤ (runs t).length) :
    Entry (Reader.sites d).header (Reader.cursor (Reader.sites d) i) ((v.run t).st (v.head t i)) := by
  obtain ⟨_,sess,_⟩ := v.turns t role ((v.lower t i).trans live)
  exact (sess.visits.run i hi).active live

theorem answer_span (role : assigned t d)
    (hi : i ≤ (v.book t).last) (le : v.entry t ≤ (runs t).length) :
    v.head t i + 5 ≤ (v.book t).wake i ∧ (v.book t).ack i < v.head t (i+1) := by
  obtain ⟨_,s,eq⟩ := v.turns t role le
  obtain ⟨a,b⟩ := s.span hi
  rw [eq]
  simp only [history,Journal.worker,Journal.ack,Journal.release]
  omega

theorem segment (role : assigned t d) (pos : v.entry t ≤ k) (live : k ≤ (runs t).length)
    (lo : (Reader.sites d).header ≤ ((v.run t).st k).pc)
    (hi : ((v.run t).st k).pc ≤ (Reader.sites d).branch) :
    ∃ i ≤ (v.book t).last, v.head t i ≤ k ∧ k < v.head t (i+1) := by
  obtain ⟨_,s,_⟩ := v.turns t role (pos.trans live)
  apply s.visits.locate
  · exact le_of_not_gt fun lt => lo.not_gt (s.setup.inside pos lt live).2
  by_contra! past
  have stop := s.visits.exit (past.trans live)
  have behind : (Reader.sites d).branch < ((v.run t).st (v.head t ((v.book t).last+1))).pc := by omega
  exact hi.not_gt ((v.run t).past_head (Reader.separated d).2.1 behind past live)

theorem boundary (role : assigned t d)
    (hi : i ≤ (v.book t).last) (le : v.entry t ≤ (runs t).length) :
    ∃ q, v.head t (i+1) = q+1 ∧
    (q ≤ (runs t).length → ((v.run t).st q).pc = (Reader.sites d).branch) ∧
    v.head t i ≤ q ∧
    ∀ k, v.head t i ≤ k → k < q → k ≤ (runs t).length →
      ((v.run t).st k).pc < (Reader.sites d).branch := by
  obtain ⟨site,s,_⟩ := v.turns t role le
  have turn := s.visits.run _ hi
  obtain ⟨q,eq,last⟩ := turn.later
  have a := turn.prior.le
  have b := last.le
  refine ⟨q,eq,last.endAt,by omega,?_⟩
  intro k lo lt live
  have gap := last.ordered
  by_cases pre : k < site i
  · have := (turn.prior.inside lo pre live).2
    omega
  by_cases read : k < site i+23
  · rw [turn.whereAt _ (by omega) read live]
    omega
  exact (last.inside (by omega) lt live).2

end Lachesis.Gemm.View
