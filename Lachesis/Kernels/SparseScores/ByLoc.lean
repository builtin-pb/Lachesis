import Proofs.Kit.ByLocation
import Proofs.Kit.Warp.Protect

/-!
# Safety at one location, where some of the host's memory was never written

As `Proofs/Kit/Safety` and `Proofs/Kit/ByLocation`, copied: a data read's source is a number, or contents that nobody wrote, where to read them is no fault: in global memory. The read returns a number either way.
-/

namespace Lachesis

namespace Exec

variable {I : Ids} {E : Type} {G : Exec I E}

/-- All candidate sources of every data byte are data or contents that may be read though nobody wrote them, too late, or overwritten before the read. -/
def FedAt' (G : Exec I E) (l : I.Loc) : Prop :=
  ∀ {r w}, G.Reads r → ¬G.IsInit r → G.obj r = false → G.In r l → G.Writes w → G.In w l →
    ((∃ n, G.wv w = .num n) ∨ G.wv w = .leftover ∧ G.space l ≠ .local ∧ G.space l ≠ .tmem) ∨ G.Cause r w ∨
      ∃ x, G.Writes x ∧ G.In x l ∧ G.co w x ∧ x ≠ r ∧ G.Cause x r

def Fed' (G : Exec I E) : Prop := ∀ l, G.FedAt' l

theorem FedAt.loose {l : I.Loc} (h : G.FedAt l) : G.FedAt' l := fun a b c d e f => (h a b c d e f).imp_left .inl

theorem FedAt'.source {r w : E} {l : I.Loc} (hf : G.FedAt' l) (h : G.Admitted) (ho : G.obj r = false) (hr : G.rf w l r) :
    (∃ n, G.wv w = .num n) ∨ G.wv w = .leftover ∧ G.space l ≠ .local ∧ G.space l ≠ .tmem := by
  obtain ⟨hw, hr', hwl, hrl⟩ := h.wf.rf_wf w l r hr
  rcases hf hr' hr'.not_init ho hrl hw hwl with hnum | hc | ⟨x, hx, hxl, hwx, hne, hc⟩
  · exact hnum
  · exact absurd hc (h.not_cause_rf hr)
  · exact (h.no_read_overwritten hr hx hxl (by rintro rfl; exact h.wf.co_irrefl _ hwx) hne hc hwx).elim
theorem Fed'.source (hf : G.Fed') (h : G.Admitted) {r w : E} {l : I.Loc} (ho : G.obj r = false) (hr : G.rf w l r) :
    (∃ n, G.wv w = .num n) ∨ G.wv w = .leftover ∧ G.space l ≠ .local ∧ G.space l ≠ .tmem := FedAt'.source (hf l) h ho hr

/-- What a read whose places are all fed returns. -/
theorem fed_value' (h : G.Admitted) {r : E} (hr : G.Reads r) (ho : G.obj r = false) (hf : ∀ l, G.In r l → G.FedAt' l) : ∃ n, G.rv r = .num n := by
  apply (h.wf.rv_wf r hr).number
  intro w l hw
  rcases FedAt'.source (hf l (h.wf.rf_wf w l r hw).2.2.2) h ho hw with ⟨n, hn⟩ | ⟨hn, -⟩ <;> rw [hn] <;> rfl
theorem Fed'.value (hf : G.Fed') (h : G.Admitted) {r : E} (hr : G.Reads r) (ho : G.obj r = false) : ∃ n, G.rv r = .num n :=
  fed_value' h hr ho fun l _ => hf l
/-- No read returns contents that nobody wrote where that is a fault. -/
theorem Fed'.no_leftover (hf : G.Fed') (h : G.Admitted) (r : E) : ¬G.ReadsLeftover r := by
  rintro ⟨ho, w, l, hrf, hv, hs⟩
  rcases hf.source h ho hrf with ⟨n, hn⟩ | ⟨-, h1, h2⟩
  · rw [hn] at hv; cases hv
  · exact hs.elim h1 h2

structure Protected' {I : Ids} {E : Type} (G : Exec I E) (l : I.Loc) (done : Prop) : Prop where
  order : ∀ {a b}, a ≠ b → G.Writes a → G.IsMemOp b → ¬G.IsInit a → ¬G.IsInit b →
    G.In a l → G.In b l → (G.SameUnit a b → (G.operand? b).any (· != .acc)) → G.AtomicWith a b ∨ G.Cause a b ∨ G.Cause b a ∨ G.SameWrite a b
  feed : G.FedAt' l
  defined : G.Fed' → ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.In e l → ∀ op ∈ G.acc? e, op.2.defined
  overwrite : ∀ {a b}, G.co a b → (∀ x, G.co a x → ¬G.co x b) → (G.wv a).obj → G.WriteOnly b →
    ¬G.IsInit b → G.In a l → G.In b l → False
  nonlocal : G.Fed' → ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.In e l → G.strong e → G.space l ≠ .local
  lifetime : done → ∀ {e}, G.Remote e l → G.InLifetime (G.home l) e
  owed : G.Fed' → done → ∀ {a}, G.Writes a → ¬G.IsInit a → G.In a l →
    (∀ b, ¬G.co a b) → (G.wv a).owed = false

variable {I : Ids} {E : Type} {G : Exec I E} {e : E} {l : I.Loc}

/-- Ordinary shared records. A read requires one preceding store to the
location, independently of which store the execution gives it. -/
theorem Protected'.of_data {T : E → Prop} {done : Prop}
    (ha : G.Admitted)
    (classify : ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.In e l → T e)
    (initial : ∀ {w e}, T e → G.In e l → G.IsInit w → G.In w l → (G.wv w).obj = false)
    (data : ∀ {e}, T e → G.Data e)
    (origin : ∀ {e}, T e → G.In e l → G.originCta e = G.home l)
    (num : ∀ {e}, T e → G.Writes e → ∃ n, G.wv e = .num n)
    (order : ∀ {e x}, T e → T x → G.In e l → G.In x l → G.Writes e → e ≠ x →
      (G.SameUnit e x → (G.operand? x).any (· != .acc)) →
      G.Cause e x ∨ G.Cause x e)
    (cover : ∀ {e}, T e → G.In e l → G.Reads e →
      ∃ x, T x ∧ G.Writes x ∧ G.In x l ∧ x ≠ e ∧ G.Cause x e) :
    G.Protected' l done := by
  refine ⟨fun hne hw hm hi hi' hl hl' hu => .inr ((order (classify hi (.inr hw) hl)
    (classify hi' hm hl') hl hl' hw hne hu).imp_right .inl),?_,?_,?_,?_,?_,?_⟩
  · intro r w hr hi _ hl hw hl'
    by_cases h : G.IsInit w
    · obtain ⟨x,hx,hxw,hxl,hne,hc⟩ := cover (classify hi (.inl hr) hl) hl hr
      by_cases he : w = x
      · subst w; exact .inl (.inl <| num hx hxw)
      exact .inr (.inr ⟨x,hxw,hxl,ha.wf.co_init _ _ h hxw ⟨l,hl',hxl⟩ he,hne,hc⟩)
    exact .inl (.inl <| num (classify h (.inr hw) hl') hw)
  · intro hf e hi hm hl op hop
    obtain ⟨ho,_,hd⟩ := data (classify hi hm hl)
    exact hd op hop (fun hr => hf.value ha hr ho)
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

private theorem acc_mem_ {op} (h : op ∈ G.acc? e) : ¬G.IsInit e ∧ G.IsMemOp e := by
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
    exact acc_mem_ h
  cases he : G.ev e with
  | init => simp [strong,scope?,acc?,he] at hs
  | unit => simp [acc?,he]
  | own t r k x =>
    cases x <;> simp [In,fp_own he,Ev.fp,strong,scope?,acc?,he] at hl hs ⊢

end Exec

namespace Prog

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {host : HostProgram Clu L} {P : Prog Th Cta Clu L R host} {runs : Th → List (StepOut L)} {E : Type} {G : Exec (ids Th Cta Clu L host) E}

/-- Read-only data supplied by a launch, for example a kernel argument. -/
theorem Executes.read_only' (he : P.Executes runs G) (ha : G.Admitted) {l : L}
    (initial : (∃ n, P.init l = .num n) ∨ P.init l = .leftover)
    (space : ¬(G.space l = .shared ∨ G.space l = .tmem)) (space' : G.space l ≠ .local)
    (uses : ∀ {e}, ¬G.IsInit e → G.In e l → G.Data e ∧ ¬G.Writes e) :
    G.Protected' l (P.Complete runs) := by
  refine ⟨fun _ hw _ hi _ hl _ _ => ((uses hi hl).2 hw).elim,?_,?_,
    fun _ _ _ hw hi _ hl => (uses hi hl).2 hw.1,fun _ _ hi _ hl hs => ((uses hi hl).1.2.1 hs).elim,
    fun _ _ hr => (space hr.2.2.1).elim,fun _ _ _ hw hi hl _ => ((uses hi hl).2 hw).elim⟩
  · intro r w _ _ _ _ hw hl
    have hi : G.IsInit w := by by_contra h; exact (uses h hl).2 hw
    obtain ⟨l',v,hv⟩ := hi
    simp only [Exec.In,Exec.fp,hv,List.mem_singleton] at hl
    subst l'
    rw [Exec.wv,hv,he.initial_value hv]
    exact .inl (initial.imp_right fun h => ⟨h, space', fun h => space (.inr h)⟩)
  · intro hf e hi _ hl op ho
    obtain ⟨hobj,_,hd⟩ := (uses hi hl).1
    exact hd _ ho (fun hr => hf.value ha hr hobj)

/-- Cancellation may write a response or signal a barrier in the issuing CTA.
Both events must lie in the destination's lifetime, even for a local request. -/
theorem Executes.checked_of_lifetime' (he : P.Executes runs G) (ha : G.Admitted)
    (initial : ∀ l, (P.init l).owed = false)
    (cancel : P.Complete runs → ∀ {e l}, G.CancelIn e l → G.InLifetime (G.home l) e)
    (empty : G.Fed' → ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.fp e = [] →
      G.Data e ∧ (G.Writes e → (G.wv e).owed = false))
    (cells : ∀ {e l}, ¬G.IsInit e → G.IsMemOp e → G.In e l → G.Protected' l (P.Complete runs)) :
    ¬G.Race ∧ G.Fed' ∧ ¬G.Invalid ∧ (P.Complete runs → ¬G.OutsideLifetime ∧ ¬G.Leak) := by
  classical
  have hf : G.Fed' := by
    intro l r w hr hi ho hl hw hl'
    exact (cells hi (.inl hr) hl).feed hr hi ho hl hw hl'
  refine ⟨?_,hf,?_,?_⟩
  · rintro ⟨l,a,b,hw,hm,hi,hi',hl,hl',hu,hat,hab,hba,hs⟩
    rcases (cells hi (.inr hw) hl).order (Exec.ne_of_conflict hw hi hu hat) hw hm hi hi' hl hl' hu with h|h|h|h
    exacts [hat h,hab h,hba h,hs h]
  · rintro (⟨e,op,hacc,hn⟩ | ⟨a,b,hco,hn,ho,hw⟩ | ⟨e,l,hs,hl,hlocal⟩)
    · obtain ⟨hi,hm⟩ := Exec.acc_mem_ hacc
      suffices op.2.defined by exact Bool.false_ne_true (hn.symm.trans this)
      by_cases h : G.fp e = []
      · obtain ⟨⟨ho,_,hd⟩,-⟩ := empty hf hi hm h
        exact hd _ hacc (fun hr => hf.value ha hr ho)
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

theorem Executes.checked' (he : P.Executes runs G) (ha : G.Admitted)
    (initial : ∀ l, (P.init l).owed = false) (cancel : ∀ e l, ¬G.CancelIn e l)
    (empty : G.Fed' → ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.fp e = [] →
      G.Data e ∧ (G.Writes e → (G.wv e).owed = false))
    (cells : ∀ {e l}, ¬G.IsInit e → G.IsMemOp e → G.In e l → G.Protected' l (P.Complete runs)) :
    ¬G.Race ∧ G.Fed' ∧ ¬G.Invalid ∧ (P.Complete runs → ¬G.OutsideLifetime ∧ ¬G.Leak) :=
  he.checked_of_lifetime' ha initial (fun _ _ _ h => (cancel _ _ h).elim) empty cells

#print axioms Executes.checked'

end Prog

/-- Plain records of a place, some of them by other blocks' threads. -/
theorem Exec.Protected'.of_plain {I : Ids} [I.One] {E : Type} {G : Exec I E} {l : I.Loc} {T : E → Prop} {done : Prop} (ha : G.Admitted)
    (classify : ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.In e l → T e)
    (initial : ∀ {w}, G.IsInit w → G.In w l → (G.wv w).obj = false)
    (data : ∀ {e}, T e → G.Data e)
    (num : ∀ {e}, T e → G.Writes e → ∃ n, G.wv e = .num n)
    (order : ∀ {e x}, T e → T x → G.Writes e → e ≠ x → (G.SameUnit e x → (G.operand? x).any (· != .acc)) → G.Cause e x ∨ G.Cause x e)
    (cover : ∀ {e}, T e → G.Reads e → (∀ w, G.Writes w → G.In w l → (∃ n, G.wv w = .num n) ∨ G.wv w = .leftover ∧ G.space l ≠ .local ∧ G.space l ≠ .tmem) ∨ ∃ x, T x ∧ G.Writes x ∧ G.In x l ∧ x ≠ e ∧ G.Cause x e)
    (life : done → ∀ {e}, G.Remote e l → G.InLifetime (G.home l) e) : G.Protected' l done := by
  refine ⟨fun hne hw hm hi hi' hl hl' hu => .inr ((order (classify hi (.inr hw) hl) (classify hi' hm hl') hw hne hu).imp_right .inl), ?_, ?_, ?_, ?_, fun hd _ h => life hd h, ?_⟩
  · intro r w hr hi _ hl hw hl'
    by_cases h : G.IsInit w
    · rcases cover (classify hi (.inl hr) hl) hr with hn | ⟨x, hx, hxw, hxl, hne, hc⟩
      · exact .inl (hn w hw hl')
      by_cases he : w = x
      · subst w; exact .inl (.inl <| num hx hxw)
      exact .inr (.inr ⟨x, hxw, hxl, ha.wf.co_init _ _ h hxw ⟨l, hl', hxl⟩ he, hne, hc⟩)
    exact .inl (.inl <| num (classify h (.inr hw) hl') hw)
  · intro hf e hi hm hl op hop
    obtain ⟨ho, _, hd⟩ := data (classify hi hm hl)
    exact hd op hop (fun hr => hf.value ha hr ho)
  · intro a b hc _ ho hw hi' hl hl'
    by_cases hi : G.IsInit a
    · rw [initial hi hl] at ho; cases ho
    have hw := (ha.wf.co_wf _ _ hc).1
    obtain ⟨_, hv⟩ := num (classify hi (.inr hw) hl) hw
    rw [hv] at ho; cases ho
  · intro _ e hi hm hl hs
    exact ((data (classify hi hm hl)).2.1 hs).elim
  · intro _ _ a hw hi hl _
    obtain ⟨_, hv⟩ := num (classify hi (.inr hw) hl) hw
    rw [hv]; rfl


theorem Exec.Protected'.resource {I : Ids} {E : Type} {G : Exec I E} {l : I.Loc} {done : Prop}
    (hs : G.space l = .res)
    (hr : ∀ {e}, G.IsMemOp e → ¬G.IsInit e → G.In e l → G.Reads e ∧ G.obj e)
    (hat : ∀ {a b}, G.IsMemOp a → G.IsMemOp b → ¬G.IsInit a → ¬G.IsInit b →
      G.In a l → G.In b l → G.AtomicWith a b)
    (hd : ∀ {e}, ¬G.IsInit e → G.In e l → ∀ op ∈ G.acc? e, op.2.defined)
    (ho : done → ∀ {a}, G.Writes a → ¬G.IsInit a → G.In a l → (∀ b, ¬G.co a b) → (G.wv a).owed = false) :
    G.Protected' l done := by
  refine ⟨fun _ hw hm hi hj ha hb _ => .inl (hat (.inr hw) hm hi hj ha hb),?_,
    fun _ _ hi _ hl => hd hi hl,?_,?_,?_,fun _ => ho⟩
  · intro r _ h hi he hl
    exact (Bool.false_ne_true (he.symm.trans (hr (.inl h) hi hl).2)).elim
  · intro _ _ _ _ _ hw hi _ hl
    exact hw.2 (hr (.inr hw.1) hi hl).1
  · intros; simp [hs]
  · rintro _ _ ⟨_,_,hl,_⟩
    simp [hs] at hl


end Lachesis
