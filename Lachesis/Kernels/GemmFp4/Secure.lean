import Proofs.Kit.ByLocation
import Proofs.Kit.Launch

/-! # Safety by location with unwritten global inputs

The data condition in Kit.ByLocation would require numeric initial values in global
memory. Here a data source must be free of object state. It may be leftover
where D-LO allows that. The proof for the returned value still uses Returns.number. -/
namespace Lachesis.GemmFp4
open Front Exec

variable {I : Ids} {E : Type} {G : Exec I E} {done : Prop} {l : I.Loc}

/-- A numerical read returns a number, even when a byte was unspecified. -/
def NumericRead (G : Exec I E) (r : E) : Prop :=
  G.Reads r → G.obj r = false → ∃ n, G.rv r = .num n

structure Secure (G : Exec I E) (l : I.Loc) (done : Prop) : Prop where
  order : ¬G.RaceAt l
  source : ∀ {r w}, G.rf w l r → G.obj r = false → (G.wv w).obj = false ∧
    (G.space l = .local ∨ G.space l = .tmem → G.wv w ≠ .leftover)
  valid : ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.In e l → NumericRead G e → ∀ op ∈ G.acc? e, op.2.defined
  overwrite : ∀ {a b}, G.co a b → (∀ x, G.co a x → ¬G.co x b) → (G.wv a).obj → G.WriteOnly b →
    ¬G.IsInit b → G.In a l → G.In b l → False
  nonlocal : ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.In e l → G.strong e → G.space l ≠ .local
  lifetime : done → ∀ {e}, G.Remote e l → G.InLifetime (G.home l) e
  owed : done → ∀ {a}, G.Writes a → ¬G.IsInit a → G.In a l →
    (∀ b, ¬G.co a b) → (G.wv a).owed = false

theorem Secure.resource (ad : G.Admitted) (hs : G.space l = .res)
    (hr : ∀ {e}, G.IsMemOp e → ¬G.IsInit e → G.In e l → G.Reads e ∧ G.obj e)
    (hat : ∀ {a b}, G.IsMemOp a → G.IsMemOp b → ¬G.IsInit a → ¬G.IsInit b →
      G.In a l → G.In b l → G.AtomicWith a b)
    (hd : ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.In e l → ∀ op ∈ G.acc? e, op.2.defined)
    (ho : done → ∀ {a}, G.Writes a → ¬G.IsInit a → G.In a l → (∀ b, ¬G.co a b) → (G.wv a).owed = false) :
    Secure G l done := by
  refine ⟨?_,?_,fun hi hm hl _ => hd hi hm hl,?_,?_,?_,ho⟩
  · rintro ⟨a,b,hw,hm,hi,hj,ha,hb,_,neg,_⟩
    exact neg (hat (.inr hw) hm hi hj ha hb)
  · intro r w source he
    obtain ⟨_,rd,_,hl⟩ := ad.wf.rf_wf _ _ _ source
    exact (Bool.false_ne_true (he.symm.trans (hr (.inl rd) rd.not_init hl).2)).elim
  · intro _ _ _ _ _ hw hi _ hl
    exact hw.2 (hr (.inr hw.1) hi hl).1
  · intros; simp [hs]
  · rintro _ _ ⟨_,_,hl,_⟩
    simp [hs] at hl

private theorem strong_mem {e : E} (hs : G.strong e) (hl : G.In e l) : ¬G.IsInit e ∧ G.IsMemOp e := by
  suffices ∃ op, op ∈ G.acc? e by
    obtain ⟨op,h⟩ := this
    exact acc_mem h
  cases he : G.ev e with
  | init => simp [strong,scope?,acc?,he] at hs
  | unit => simp [acc?,he]
  | own t r k x =>
    cases x <;> simp [In,fp_own he,Ev.fp,strong,scope?,acc?,he] at hl hs ⊢

variable {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {X : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}

theorem checked (hx : (ℓ.prog d).Executes runs X) (ad : X.Admitted)
    (empty : ∀ {e}, ¬X.IsInit e → X.IsMemOp e → X.fp e = [] → (∀ y, NumericRead X y) →
      (∀ op ∈ X.acc? e, op.2.defined) ∧ (X.Writes e → (X.wv e).owed = false))
    (cells : ∀ {e l}, ¬X.IsInit e → X.IsMemOp e → X.In e l → Secure X l ((ℓ.prog d).Complete runs)) :
    ¬X.Race ∧ (∀ i, ¬X.ReadsLeftover i) ∧ ¬X.Invalid ∧
      ((ℓ.prog d).Complete runs → (∀ y l, X.Remote y l → X.InLifetime (X.home l) y) ∧ ¬X.Leak) := by
  classical
  have ans (r : E) : NumericRead X r := by
    intro rd ho
    apply (ad.wf.rv_wf r rd).number
    intro w l rf
    exact ((cells rd.not_init (.inl rd) (ad.wf.rf_wf w l r rf).2.2.2).source rf ho).1
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨l,bad⟩
    obtain ⟨a,b,hw,hm,hi,hj,ha,_⟩ := id bad
    exact (cells hi (.inr hw) ha).order bad
  · rintro r ⟨ho,w,l,rf,val,space⟩
    obtain ⟨_,rd,_,hl⟩ := ad.wf.rf_wf _ _ _ rf
    exact ((cells rd.not_init (.inl rd) hl).source rf ho).2 space val
  · rintro (⟨e,op,hacc,hn⟩ | ⟨a,b,hco,hn,ho,hw⟩ | ⟨e,l,hs,hl,hlocal⟩)
    · obtain ⟨hi,hm⟩ := Exec.acc_mem hacc
      suffices op.2.defined by exact Bool.false_ne_true (hn.symm.trans this)
      by_cases h : X.fp e = []
      · exact (empty hi hm h ans).1 op hacc
      obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ h
      exact (cells hi hm hl).valid hi hm hl (ans e) op hacc
    · obtain ⟨hwa,hwb,l,hl,hl'⟩ := ad.wf.co_wf a b hco
      have hne : a ≠ b := by rintro rfl; exact ad.wf.co_irrefl a hco
      have hi : ¬X.IsInit b := fun h =>
        ad.co_cycle hco (ad.wf.co_init b a h hwa ⟨l,hl',hl⟩ hne.symm)
      exact (cells hi (.inr hwb) hl').overwrite hco hn ho ⟨hwb,hw⟩ hi hl hl'
    obtain ⟨hi,hm⟩ := strong_mem hs hl
    exact (cells hi hm hl).nonlocal hi hm hl hs hlocal
  intro done
  refine ⟨fun _ _ hr => (cells hr.not_init hr.1 hr.2.1).lifetime done hr,?_⟩
  rintro ⟨a,ho,hlast⟩
  have hw := Exec.writes_of_owed ho
  suffices (X.wv a).owed = false by exact Bool.false_ne_true (this.symm.trans ho)
  by_cases hi : X.IsInit a
  · obtain ⟨l,v,hev⟩ := hi
    rw [Exec.wv,hev,hx.initial_value hev]
    exact ℓ.init_owed d l
  by_cases h : X.fp a = []
  · exact (empty hi (.inr hw) h ans).2 hw
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ h
  exact (cells hi (.inr hw) hl).owed done hw hi hl hlast

end Lachesis.GemmFp4
