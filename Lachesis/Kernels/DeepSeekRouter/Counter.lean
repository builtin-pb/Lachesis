import Kernels.MoeDispatch.Done.Index
import Proofs.Kit.StepFacts

/-! # A zeroed word and its unit increments

The first increment reads the CTA's ordinary zero, even in a prefix.
The first cluster rendezvous then entitles each reader to the full count. -/

namespace Lachesis.Router
open Exec Classical
variable {I : Ids} {E : Type} {X : Exec I E} {ls : List I.Loc} {A : Finset E}

structure Counter (X : Exec I E) (ls : List I.Loc) (A : Finset E) (z : E) : Prop where
  four : ls.length = 4
  eight : ∀ l ∈ ls, (X.space l).bits = 8
  reset : X.Writes z ∧ ¬ X.IsInit z ∧ X.fp z = ls ∧ X.wv z = .num 0
  writes : ∀ w l, X.Writes w → ¬ X.IsInit w → l ∈ ls → X.In w l → w = z ∨ w ∈ A
  op : ∀ a ∈ A, X.Reads a ∧ X.Writes a ∧ X.fp a = ls ∧ ¬ X.IsInit a
  after : ∀ a ∈ A, z ≠ a ∧ X.Cause z a
  atom : ∀ a ∈ A, ∀ b ∈ A, X.AtomicWith a b
  step : ∀ a ∈ A, ∀ v, X.rv a = .num v → X.wv a = .num ((v+1)%2^32)

namespace Counter
variable {z : E} (c : Counter X ls A z) (h : X.Admitted)
include c h

theorem counted : X.CountedOver ls A := by
  refine ⟨by intro e; have := c.four; simp [e] at this,?_,c.op,c.atom,⟨8,c.eight⟩⟩
  intro w l hw hl hit
  by_cases init : X.IsInit w
  · left
    intro a ha
    obtain ⟨_,wa,fp,ni⟩ := c.op a ha
    exact h.wf.co_init _ _ init wa ⟨_,hit,by rwa [In,fp]⟩ (fun he => ni (he ▸ init))
  rcases c.writes w l hw init hl hit with rfl|m
  · left
    intro a ha
    obtain ⟨_,wa,fp,_⟩ := c.op a ha
    exact h.co_of_cause hw wa ⟨_,hit,by rwa [In,fp]⟩ (c.after _ ha).1 (c.after _ ha).2
  exact .inr (.inl m)

theorem first {a : E} (ha : a ∈ A) (old : ∀ l f, X.rf f l a → f ∉ A) : X.rv a = .num 0 := by
  obtain ⟨wz,nz,fz,vz⟩ := c.reset
  obtain ⟨read,_,fa,_⟩ := c.op a ha
  obtain ⟨ne,ca⟩ := c.after a ha
  rw [← vz]
  refine h.rv_eq read ?_ (fz.trans fa.symm) (.inr ⟨0,8,vz,by rw [fa]; exact c.eight,?_⟩)
  · intro l hl
    obtain ⟨f,hf⟩ := h.wf.rf_total _ _ read hl
    obtain ⟨wf,_,hit,_⟩ := h.wf.rf_wf _ _ _ hf
    have hz : X.In z l := by rwa [In,fz,←fa]
    have ini : ¬X.IsInit f := fun ini => h.no_read_init hf ini wz hz nz ne ca
    rw [In,fa] at hl
    rwa [(c.writes _ _ wf ini hl hit).resolve_right (old l f hf)] at hf
  rw [fa,c.four]
  decide

theorem value {a : E} (ha : a ∈ A) :
    X.rv a = .num ((A.filter (X.co · a)).card % 2^32) ∧
    X.wv a = .num (((A.filter (X.co · a)).card + 1) % 2^32) := by
  have wid : (ls.map fun l => (X.space l).bits).sum = 32 := by
    rw [width_sum c.eight,c.four]
  have step (b) (hb : b ∈ A)
      (v : X.rv b = .num ((A.filter (X.co · b)).card % 2^32)) :
      X.wv b = .num (((A.filter (X.co · b)).card + 1) % 2^32) := by
    rw [c.step _ hb _ v,Nat.mod_add_mod]
  have read := CountedOver.count h (c.counted h)
    (P := fun F v => v = .num (F.card % 2^32))
    (fun F v eq => ⟨_,eq,by rw [wid]; exact Nat.mod_lt _ (by decide)⟩)
    (fun b hb old => by rw [c.first h hb old]; rfl)
    (fun b hb v => by
      have ni : b ∉ A.filter (X.co · b) :=
        fun m => h.wf.co_irrefl b (Finset.mem_filter.mp m).2
      rw [Finset.card_insert_of_notMem ni]
      exact step b hb v)
  exact ⟨read a ha,step a ha (read a ha)⟩

/-- The last write is the zero when the rank supplied no slot for this expert. -/
theorem last :
    ∃ f, X.Writes f ∧ X.fp f = ls ∧ X.wv f = .num (A.card % 2^32) ∧
      (f = z ∨ f ∈ A) ∧ ∀ b, b = z ∨ b ∈ A → b ≠ f → X.co b f := by
  obtain ⟨wz,_,fz,vz⟩ := c.reset
  by_cases nil : A = ∅
  · subst A
    exact ⟨z,wz,fz,by simpa using vz,.inl rfl,by simp⟩
  have pos := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp nil)
  obtain ⟨f,hf,idx⟩ := CountedOver.card_surj h (c.counted h)
    (show A.card - 1 < A.card by omega)
  obtain ⟨_,wf,ff,_⟩ := c.op f hf
  refine ⟨f,wf,ff,?_,.inr hf,?_⟩
  · rw [(c.value h hf).2, idx,Nat.sub_add_cancel pos]
  rintro b (rfl|hb) ne
  · have h0 := (c.after f hf).2
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil ls (c.counted h).ne
    exact h.co_of_cause wz wf ⟨l,by rwa [In,fz],by rwa [In,ff]⟩ ne h0
  rcases CountedOver.compare h (c.counted h) hb hf with yes|eq|no
  · exact yes
  · exact (ne eq).elim
  have := CountedOver.increasing h (c.counted h) hf hb no
  have := CountedFp.card_lt h hb
  omega

theorem final_read {r : E} (hr : X.Reads r) (fr : X.fp r = ls)
    (before : ∀ b, b = z ∨ b ∈ A → b ≠ r ∧ X.Cause b r) :
    X.rv r = .num (A.card % 2^32) := by
  obtain ⟨f,wf,ff,vf,hf,last⟩ := c.last h
  obtain ⟨ne,cf⟩ := before f hf
  have ni : ¬ X.IsInit f := hf.elim (fun eq => eq.symm ▸ c.reset.2.1) (fun mem => (c.op f mem).2.2.2)
  rw [← vf]
  refine h.rv_eq hr ?_ (ff.trans fr.symm) (.inr ⟨_,8,vf,by rw [fr]; exact c.eight,?_⟩)
  · intro l hl
    obtain ⟨b,rf⟩ := h.wf.rf_total _ _ hr hl
    obtain ⟨wb,_,hit,_⟩ := h.wf.rf_wf _ _ _ rf
    have loc : X.In f l := by rwa [In,ff,←fr]
    have init : ¬ X.IsInit b := fun ini => h.no_read_init rf ini wf loc ni ne cf
    rw [In,fr] at hl
    by_cases eq : b = f
    · rwa [eq] at rf
    exact (h.no_read_overwritten rf wf loc (Ne.symm eq) ne cf (last b (c.writes _ _ wb init hl hit) eq)).elim
  rw [fr,c.four]
  exact Nat.mod_lt _ (by decide)

end Counter
end Lachesis.Router
#print axioms Lachesis.Router.Counter.value
#print axioms Lachesis.Router.Counter.final_read
