import Proofs.Kit.Safety
import Proofs.Kit.Matrix.Data
import Front.Kernel

/-!
# Safety at one location

Classify a location once, then check all of its accesses with the same
description. A read may span several classes. The argument for the value
it returns uses the source condition at each location before any of the
definedness proofs. A clipped transfer can have an empty footprint.
-/

namespace Lachesis

namespace Exec

structure Protected {I : Ids} [I.One] {E : Type} (G : Exec I E) (l : I.Loc) (done : Prop) : Prop where
  order : ∀ {a b}, a ≠ b → G.Writes a → G.IsMemOp b → ¬G.IsInit a → ¬G.IsInit b →
    G.In a l → G.In b l → ¬G.SameUnit a b → G.AtomicWith a b ∨ G.Cause a b ∨ G.Cause b a
  feed : G.FedAt l
  defined : G.Fed → ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.In e l → ∀ op ∈ G.acc? e, op.2.defined
  overwrite : ∀ {a b}, G.co a b → (∀ x, G.co a x → ¬G.co x b) → (G.wv a).obj → G.WriteOnly b →
    ¬G.IsInit b → G.In a l → G.In b l → False
  nonlocal : G.Fed → ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.In e l → G.strong e → G.space l ≠ .local
  lifetime : done → ∀ {e}, G.Remote e l → G.InLifetime (G.home l) e
  owed : G.Fed → done → ∀ {a}, G.Writes a → ¬G.IsInit a → G.In a l →
    (∀ b, ¬G.co a b) → (G.wv a).owed = false

variable {I : Ids} [I.One] {E : Type} {G : Exec I E} {e : E} {l : I.Loc}

/-- Ordinary shared records. A read requires one preceding store to the
location, independently of which store the execution gives it. -/
theorem Protected.of_data {T : E → Prop} {done : Prop}
    (ha : G.Admitted) (coherent : ∀ e, ¬G.IsNc e)
    (classify : ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.In e l → T e)
    (initial : ∀ {w e}, T e → G.In e l → G.IsInit w → G.In w l → (G.wv w).obj = false)
    (data : ∀ {e}, T e → G.Data e)
    (origin : ∀ {e}, T e → G.In e l → G.originCta e = G.home l)
    (num : ∀ {e}, T e → G.Writes e → ∃ n, G.wv e = .num n)
    (order : ∀ {e x}, T e → T x → G.In e l → G.In x l → G.Writes e → e ≠ x → ¬G.SameUnit e x →
      G.Cause e x ∨ G.Cause x e)
    (cover : ∀ {e}, T e → G.In e l → G.Reads e →
      ∃ x, T x ∧ G.Writes x ∧ G.In x l ∧ x ≠ e ∧ G.Cause x e) :
    G.Protected l done := by
  refine ⟨fun hne hw hm hi hi' hl hl' hu => .inr (order (classify hi (.inr hw) hl)
    (classify hi' hm hl') hl hl' hw hne hu),?_,?_,?_,?_,?_,?_⟩
  · intro r w hr hi _ hl hw hl'
    by_cases h : G.IsInit w
    · obtain ⟨x,hx,hxw,hxl,hne,hc⟩ := cover (classify hi (.inl hr) hl) hl hr
      by_cases he : w = x
      · subst w; exact .inl (num hx hxw)
      exact .inr (.inr ⟨x,hxw,hxl,ha.wf.co_init _ _ h hxw ⟨l,hl',hxl⟩ he,hne,hc⟩)
    exact .inl (num (classify h (.inr hw) hl') hw)
  · intro hf e hi hm hl op hop
    obtain ⟨ho,_,hd⟩ := data (classify hi hm hl)
    exact hd op hop (fun hr => hf.value ha hr ho (coherent e))
  · intro a b hc _ ho hw hi' hl hl'
    by_cases hi : G.IsInit a
    · exact Bool.false_ne_true ((initial (classify hi' (.inr hw.1) hl') hl' hi hl).symm.trans ho)
    have hw := (ha.wf.co_wf _ _ hc).1
    obtain ⟨_,hv⟩ := num (classify hi (.inr hw) hl) hw
    rw [hv] at ho
    cases ho
  · intro _ e hi hm hl hs
    exact ((data (classify hi hm hl)).2.1 hs).elim
  · intro _ e h
    have hi := h.not_init
    obtain ⟨hm,hl,_,hn⟩ := h
    exact (hn (origin (classify hi hm hl) hl)).elim
  · intro _ _ a hw hi hl _
    obtain ⟨_,hv⟩ := num (classify hi (.inr hw) hl) hw
    rw [hv]
    rfl

theorem acc_mem {op} (h : op ∈ G.acc? e) : ¬G.IsInit e ∧ G.IsMemOp e := by
  have hi : ¬G.IsInit e := by
    rintro ⟨_,_,he⟩
    simp [acc?,he] at h
  refine ⟨hi,?_⟩
  rw [Option.mem_def] at h
  unfold IsMemOp Reads Writes
  split
  · exact .inr trivial
  rw [h]
  obtain ⟨p,op⟩ := op
  cases op <;> simp [Op.reads,Op.writes]

private theorem strong_mem (hs : G.strong e) (hl : G.In e l) : ¬G.IsInit e ∧ G.IsMemOp e := by
  suffices ∃ op, op ∈ G.acc? e by
    obtain ⟨op,h⟩ := this
    exact acc_mem h
  cases he : G.ev e with
  | init => simp [strong,scope?,acc?,he] at hs
  | unit => simp [acc?,he]
  | own t r k x =>
    cases x <;> simp [In,fp,Ev.fp,strong,scope?,acc?,he] at hl hs ⊢

end Exec

namespace Front

theorem KLaunch.initial_clear (ℓ : KLaunch) (d : KDecoded) (l : Loc) :
    ((ℓ.prog d).init l).owed = false := by
  cases l with
  | byte _ c _ =>
    cases c with
    | some => rfl
    | none => simp only [KLaunch.prog,KLaunch.init,Loc.init]; split <;> first | rfl | split <;> rfl
  | heap => simp only [KLaunch.prog,KLaunch.init,Loc.init]; split <;> rfl
  | _ => rfl

end Front

namespace Prog

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L R} {runs : Th → List (StepOut L)} {E : Type} {G : Exec (ids Th Cta Clu L) E}

/-- Read-only data supplied by a launch, for example a kernel argument. -/
theorem Executes.read_only (he : P.Executes runs G) (ha : G.Admitted) {l : L}
    (coherent : ∀ e, ¬G.IsNc e)
    (initial : ∃ n, P.init l = .num n)
    (space : ¬(G.space l = .shared ∨ G.space l = .tmem))
    (uses : ∀ {e}, ¬G.IsInit e → G.In e l → G.Data e ∧ ¬G.Writes e) :
    G.Protected l (P.Complete runs) := by
  refine ⟨fun _ hw _ hi _ hl _ _ => ((uses hi hl).2 hw).elim,?_,?_,
    fun _ _ _ hw hi _ hl => (uses hi hl).2 hw.1,fun _ _ hi _ hl hs => ((uses hi hl).1.2.1 hs).elim,
    fun _ _ hr => (space hr.2.2.1).elim,fun _ _ _ hw hi hl _ => ((uses hi hl).2 hw).elim⟩
  · intro r w _ _ _ _ hw hl
    have hi : G.IsInit w := by by_contra h; exact (uses h hl).2 hw
    obtain ⟨l',v,hv⟩ := hi
    simp only [Exec.In,Exec.fp,hv,List.mem_singleton] at hl
    subst l'
    rw [Exec.wv,hv,he.initial_value hv]
    exact .inl initial
  · intro hf e hi _ hl op ho
    obtain ⟨hobj,_,hd⟩ := (uses hi hl).1
    exact hd _ ho (fun hr => hf.value ha hr hobj (coherent e))

/-- Cancellation may write a response or signal a barrier in the issuing CTA.
Both events must lie in the destination's lifetime, even for a local request. -/
theorem Executes.checked_of_lifetime (he : P.Executes runs G) (ha : G.Admitted)
    (initial : ∀ l, (P.init l).owed = false) (coherent : ∀ e, ¬G.IsNc e)
    (cancel : P.Complete runs → ∀ {e l}, G.CancelIn e l → G.InLifetime (G.home l) e)
    (empty : G.Fed → ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.fp e = [] →
      G.Data e ∧ (G.Writes e → (G.wv e).owed = false))
    (cells : ∀ {e l}, ¬G.IsInit e → G.IsMemOp e → G.In e l → G.Protected l (P.Complete runs)) :
    ¬G.Race ∧ G.Fed ∧ ¬G.Invalid ∧ (P.Complete runs → ¬G.OutsideLifetime ∧ ¬G.Leak) := by
  classical
  have hf : G.Fed := by
    intro l r w hr hi ho hl hw hl'
    exact (cells hi (.inl hr) hl).feed hr hi ho hl hw hl'
  refine ⟨Exec.no_race_of (fun _ _ _ hne hw hm hi hi' hl hl' hu =>
    (cells hi (.inr hw) hl).order hne hw hm hi hi' hl hl' hu),hf,?_,?_⟩
  · rintro (⟨e,op,hacc,hn⟩ | ⟨a,b,hco,hn,ho,hw⟩ | ⟨e,l,hs,hl,hlocal⟩)
    · obtain ⟨hi,hm⟩ := Exec.acc_mem hacc
      suffices op.2.defined by exact Bool.false_ne_true (hn.symm.trans this)
      by_cases h : G.fp e = []
      · obtain ⟨⟨ho,_,hd⟩,-⟩ := empty hf hi hm h
        exact hd _ hacc (fun hr => hf.value ha hr ho (coherent e))
      obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ h
      exact (cells hi hm hl).defined hf hi hm hl op hacc
    · obtain ⟨hwa,hwb,l,hl,hl'⟩ := ha.wf.co_wf a b hco
      have hne : a ≠ b := by rintro rfl; exact ha.wf.co_irrefl a hco
      have hi : ¬G.IsInit b := fun h =>
        ha.co_cycle hco (ha.wf.co_init b a h hwa ⟨l,hl',hl⟩ hne.symm)
      exact (cells hi (.inr hwb) hl').overwrite hco hn ho ⟨hwb,hw⟩ hi hl hl'
    obtain ⟨hi,hm⟩ := Exec.strong_mem hs hl
    exact (cells hi hm hl).nonlocal hf hi hm hl hs hlocal
  intro done
  constructor
  · rintro ⟨e,l,hr,hn⟩
    apply hn
    rcases hr with hr|hr
    · exact (cells hr.not_init hr.1 hr.2.1).lifetime done hr
    exact cancel done hr
  rintro ⟨a,ho,hlast⟩
  have hw := Exec.writes_of_owed ho
  suffices (G.wv a).owed = false by exact Bool.false_ne_true (this.symm.trans ho)
  by_cases hi : G.IsInit a
  · obtain ⟨l,v,hev⟩ := hi
    rw [Exec.wv,hev,he.initial_value hev]
    exact initial l
  by_cases h : G.fp a = []
  · exact (empty hf hi (.inr hw) h).2 hw
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ h
  exact (cells hi (.inr hw) hl).owed hf done hw hi hl hlast

theorem Executes.checked (he : P.Executes runs G) (ha : G.Admitted)
    (initial : ∀ l, (P.init l).owed = false) (coherent : ∀ e, ¬G.IsNc e) (cancel : ∀ e l, ¬G.CancelIn e l)
    (empty : G.Fed → ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.fp e = [] →
      G.Data e ∧ (G.Writes e → (G.wv e).owed = false))
    (cells : ∀ {e l}, ¬G.IsInit e → G.IsMemOp e → G.In e l → G.Protected l (P.Complete runs)) :
    ¬G.Race ∧ G.Fed ∧ ¬G.Invalid ∧ (P.Complete runs → ¬G.OutsideLifetime ∧ ¬G.Leak) :=
  he.checked_of_lifetime ha initial coherent (fun _ _ _ h => (cancel _ _ h).elim) empty cells

#print axioms Executes.checked

end Prog

end Lachesis
