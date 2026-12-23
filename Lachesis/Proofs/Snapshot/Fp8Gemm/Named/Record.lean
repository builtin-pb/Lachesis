import Proofs.Snapshot.Shared.Project.Counter
import Proofs.Snapshot.Shared.Project.Access

/-! # Only a barrier instruction touches a CTA barrier's word

Paired launches included. A successful `bar.sync` or `bar.arrive` appends its arrival, and for the former its wait, to
the warp's rendezvous. A failed meeting emits only its offer. -/
namespace Lachesis.Project.Named
open Front Warp Exec

variable {ℓ : KLaunch} {d : KDecoded} {t : Fin ℓ.nctas × Fin ℓ.nthreads} {c : Nat} {b : BarId}

/-- A barrier's record: the offer alone where the meeting's checks fail, else the rendezvous, the arrival and, for a
`.sync`, the wait. -/
theorem shape {e : Env Reg Loc} {s s' : TState Reg} {r : StepOut Loc} {a n : Src Reg} {f : BarForm Reg}
    (plain : f = .sync ∨ f = .arrive) {z : Choice (.bar a n f)}
    (step : Instr.step e s (.bar a n f) z = some (r,s')) :
    ∃ mt id m k u v, s.barId e a = some id ∧ s.val e n = some m ∧
      e.barCount (m%2^32) (f != .arrive) = some k ∧
      (r = ⟨[[meetEv e s id.val mt.1]],[]⟩ ∧ s'.fault = true ∨
        r = ⟨syncEvs e s id.val false mt ++
          barEvs (e.bar id) (m%2^32,none) 0 k (weight e) (f != .arrive) u v,[]⟩ ∧ s'.pc = s.pc+1) := by
  obtain ⟨mt,u,v⟩ := z
  rcases plain with rfl|rfl
  all_goals
    simp only [Instr.step,meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at step
    obtain ⟨id,hid,k,hk,c,hc,⟨_,_,_⟩,eq,_,_,_,_,_,_,h⟩ := step
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    refine ⟨mt,id,k,c,u,v,hid,hk,hc,?_⟩
    split at h <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    · exact .inr ⟨rfl,rfl⟩
    exact .inl ⟨rfl,rfl⟩

/-- An access to a barrier's word is an arrival's or a wait's of a whole barrier record of its CTA. -/
theorem record {s s' : TState Reg} {r : StepOut Loc} (forms : ∀ (p : Nat) g a n (f : BarForm Reg),
      d.body[p]? = some (g,.bar a n f) → f = .sync ∨ f = .arrive) (hv : Valid ((ℓ.prog d).env t) s r s') {w : Bool} (hit : Touch r (.bar c b) w) :
    t.1.val = c ∧ ∃ g a n f mt m k u v, d.body[s.pc]? = some (g,.bar a n f) ∧
      s.barId ((ℓ.prog d).env t) a = some b ∧ s.val ((ℓ.prog d).env t) n = some m ∧
      ((ℓ.prog d).env t).barCount (m%2^32) (f != .arrive) = some k ∧
      r = ⟨syncEvs ((ℓ.prog d).env t) s b.val false mt ++
        barEvs (.bar c b) (m%2^32,none) 0 k (weight ((ℓ.prog d).env t)) (f != .arrive) u v,[]⟩ ∧ s'.pc = s.pc+1 := by
  rcases onlyKind true (l := .bar c b) rfl hv with ⟨own,unit⟩|⟨g,i,z,site,step,is⟩
  · rcases hit with ⟨hs,ha,m,_⟩|⟨hu,ha,m,_⟩
    · obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hs
      obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp ha
      exact (own (k := k) (j := j) (by rw [hk]; exact hj) m).elim
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hu
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp ha
    exact (unit (i := k) (j := j) (by rw [hk]; exact hj) m).elim
  cases i <;> try contradiction
  rename_i a n f
  obtain ⟨mt,id,m,k,u,v,hid,hm,hk,⟨rfl,_⟩|⟨rfl,next⟩⟩ := shape (forms _ _ _ _ _ site) step
  · rcases hit with ⟨hs,ha,_,_⟩|⟨hu,_⟩
    · simp only [List.mem_singleton] at hs
      subst hs
      simp [meetEv] at ha
    cases hu
  have same : t.1.val = c ∧ id = b := by
    rcases hit with ⟨hs,ha,mem,_⟩|⟨hu,_⟩
    swap; · cases hu
    simp only [syncEvs,barEvs,List.cons_append,List.nil_append,List.mem_cons] at hs
    rcases hs with rfl|rfl|rfl|hs
    · simp [meetEv] at ha; subst ha; simp [env_meet] at mem
    · simp at ha; subst ha; simp [env_meet] at mem
    · simp at ha; subst ha; simpa [env_bar,eq_comm] using mem
    split at hs
    · simp only [List.mem_singleton] at hs; subst hs
      simp at ha; subst ha; simpa [env_bar,eq_comm] using mem
    cases hs
  obtain ⟨rfl,rfl⟩ := same
  exact ⟨rfl,g,a,n,f,mt,m,k,u,v,site,hid,hm,hk,rfl,next⟩

end Lachesis.Project.Named
