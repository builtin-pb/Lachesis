import Proofs.Kit.Ordinary
import Proofs.Kit.ByLocation
import Proofs.Kit.LemLast

/-! # Safety location by location

`Cell` is what a program owes at one location, whatever the others hold; the kit's `Protected`, with a read of an
object's last state by the instruction that ends the object allowed. `InTurns` is the use of a byte by a pipeline: its
accesses fall into turns, a write alone in its turn, a read one turn after the write it returns, and each turn over
before the next begins. -/

namespace Lachesis
namespace Exec
variable {I : Ids} {E : Type} {G : Exec I E} {e r w x : E} {l : I.Loc} {done : Prop}

structure Cell (G : Exec I E) (l : I.Loc) (done : Prop) : Prop where
  order : ∀ {a b}, a ≠ b → G.Writes a → G.IsMemOp b → ¬G.IsInit a → ¬G.IsInit b → G.In a l → G.In b l →
    (G.SameUnit a b → (G.operand? b).any (· != .acc)) → G.AtomicWith a b ∨ G.Cause a b ∨ G.Cause b a
  full : ∀ {r w}, G.obj r = false → G.rf w l r → G.wv w ≠ .leftover
  defined : ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.In e l → ∀ op ∈ G.acc? e, op.2.defined
  overwrite : ∀ {a b}, G.co a b → (∀ x, G.co a x → ¬G.co x b) → (G.wv a).obj → G.WriteOnly b → ¬G.IsInit b →
    G.In a l → G.In b l → False
  strong : ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.In e l → G.strong e → G.space l ≠ .local
  lifetime : done → ∀ {e}, G.Remote e l → G.InLifetime (G.home l) e
  owed : done → ∀ {a}, G.Writes a → ¬G.IsInit a → G.In a l → (∀ b, ¬G.co a b) → (G.wv a).owed = false

/-- A read all of whose bytes come from numbers returns a number. -/
theorem number (ad : G.Admitted) (hr : G.Reads r) (all : ∀ w l, G.rf w l r → ∃ n, G.wv w = .num n) : ∃ n, G.rv r = .num n :=
  (ad.wf.rv_wf r hr).number fun w l h => by obtain ⟨n,h⟩ := all w l h; rw [h]; rfl

/-- … below two to its width, over bytes. -/
theorem number_lt (ad : G.Admitted) (hr : G.Reads r) (all : ∀ w l, G.rf w l r → ∃ n, G.wv w = .num n) (byte : ∀ l ∈ G.fp r, (G.space l).bits = 8) :
    ∃ n, G.rv r = .num n ∧ n < 2^(8*(G.fp r).length) := by
  obtain ⟨n,h⟩ := number ad hr all
  refine ⟨n,h,?_⟩
  rcases ad.wf.rv_wf r hr with ⟨ho,-⟩|⟨⟨m,hm,lt⟩,-⟩
  · rw [h] at ho; cases ho
  · rw [h] at hm
    cases hm
    have : (G.fp r).map (fun l => (G.space l).bits) = (G.fp r).map fun _ => 8 := List.map_congr_left byte
    rwa [this,List.map_const',List.sum_replicate,smul_eq_mul,Nat.mul_comm] at lt

/-- A location nothing writes. -/
theorem Cell.read_only (space : ¬(G.space l = .shared ∨ G.space l = .tmem))
    (start : ∀ {w}, G.IsInit w → G.In w l → ∃ n, G.wv w = .num n)
    (uses : ∀ {e}, ¬G.IsInit e → G.In e l → G.Data e ∧ ¬G.Writes e)
    (value : ∀ {e}, ¬G.IsInit e → G.In e l → G.Reads e → ∃ n, G.rv e = .num n) (ad : G.Admitted) : G.Cell l done where
  order _ hw _ hi _ hl _ _ := ((uses hi hl).2 hw).elim
  full _ hrf := by
    obtain ⟨hw,-,hl,-⟩ := ad.wf.rf_wf _ _ _ hrf
    obtain ⟨n,h⟩ := start (by by_contra hi; exact (uses hi hl).2 hw) hl
    rw [h]; nofun
  defined hi _ hl op h := (uses hi hl).1.2.2 op h (value hi hl)
  overwrite _ _ _ hw hi _ hl := (uses hi hl).2 hw.1
  strong hi _ hl hs := ((uses hi hl).1.2.1 hs).elim
  lifetime _ _ h := (space h.2.2.1).elim
  owed _ _ hw hi hl _ := ((uses hi hl).2 hw).elim

/-- A location only numbers are written to, whose accesses are ordered. -/
theorem Cell.numbers (ad : G.Admitted)
    (order : ∀ {a b}, a ≠ b → G.Writes a → G.IsMemOp b → ¬G.IsInit a → ¬G.IsInit b → G.In a l → G.In b l →
      G.AtomicWith a b ∨ G.Cause a b ∨ G.Cause b a)
    (num : ∀ {w}, ¬G.IsInit w → G.Writes w → G.In w l → ∃ n, G.wv w = .num n)
    (start : ∀ {w}, G.IsInit w → G.In w l → G.wv w = .leftover ∨ ∃ n, G.wv w = .num n)
    (source : ∀ {r w}, G.rf w l r → ∃ n, G.wv w = .num n)
    (defined : ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.In e l → ∀ op ∈ G.acc? e, op.2.defined)
    (space : ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.In e l → G.strong e → G.space l ≠ .local)
    (near : ∀ {e}, ¬G.Remote e l) : G.Cell l done where
  order hne hw hm hi hj hl hl' _ := order hne hw hm hi hj hl hl'
  full _ hrf := by obtain ⟨n,h⟩ := source hrf; rw [h]; nofun
  defined := defined
  overwrite {a _} hc _ ho _ _ hl _ := by
    have hw := (ad.wf.co_wf _ _ hc).1
    by_cases hi : G.IsInit a
    · rcases start hi hl with h|⟨_,h⟩ <;> rw [h] at ho <;> cases ho
    · obtain ⟨n,h⟩ := num hi hw hl; rw [h] at ho; cases ho
  strong := space
  lifetime _ _ h := (near h).elim
  owed _ _ hw hi hl _ := by obtain ⟨n,h⟩ := num hi hw hl; rw [h]; rfl

/-- A word whose accesses are all steps of its object. -/
theorem Cell.resource (space : G.space l = .res) (step : ∀ {e}, G.IsMemOp e → ¬G.IsInit e → G.In e l → G.Reads e ∧ G.obj e)
    (atomic : ∀ {a b}, G.IsMemOp a → G.IsMemOp b → ¬G.IsInit a → ¬G.IsInit b → G.In a l → G.In b l → G.AtomicWith a b)
    (defined : ∀ {e}, ¬G.IsInit e → G.In e l → ∀ op ∈ G.acc? e, op.2.defined)
    (owed : done → ∀ {a}, G.Writes a → ¬G.IsInit a → G.In a l → (∀ b, ¬G.co a b) → (G.wv a).owed = false) (ad : G.Admitted) : G.Cell l done where
  order _ hw hm hi hj ha hb _ := .inl (atomic (.inr hw) hm hi hj ha hb)
  full {r _} ho hrf := by
    obtain ⟨-,hr,-,hl⟩ := ad.wf.rf_wf _ _ _ hrf
    exact (Bool.false_ne_true (ho.symm.trans (step (.inl hr) hr.not_init hl).2)).elim
  defined hi _ hl := defined hi hl
  overwrite _ _ _ hw hi _ hl := hw.2 (step (.inr hw.1) hi hl).1
  strong _ _ _ _ := by simp [space]
  lifetime _ _ h := by simp [Remote,space] at h
  owed := owed

/-- The accesses of a byte come in turns: `T n` are those of the `n`th. -/
structure InTurns (G : Exec I E) (l : I.Loc) (T : Nat → E → Prop) : Prop where
  only : ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.In e l → ∃ n, T n e
  data : ∀ {n e}, T n e → G.In e l ∧ G.Data e ∧ ¬G.IsInit e ∧ (G.Writes e → ∃ n, G.wv e = .num n)
  order : ∀ {m n e x}, T m e → T n x → m < n → G.Writes e ∨ G.Writes x → G.Cause e x
  alone : ∀ {m n e x}, T m e → T n x → m = n → G.Writes e → e = x
  fed : ∀ {n e}, T n e → G.Reads e → ∃ m x, m + 1 = n ∧ T m x ∧ G.WriteOnly x

namespace InTurns
variable {T : Nat → E → Prop} {n : Nat} (h : G.InTurns l T) (ad : G.Admitted)
include h ad

/-- **A read returns the write of the turn before.** -/
theorem source (tr : T n r) (hrf : G.rf w l r) : ∃ m, m + 1 = n ∧ T m w ∧ G.Writes w := by
  obtain ⟨hw,rd,hl,hl'⟩ := ad.wf.rf_wf _ _ _ hrf
  obtain ⟨m,x,rfl,tx,wx,only⟩ := h.fed tr rd
  have ne : x ≠ r := by rintro rfl; exact only rd
  have := LemLast.reads_last ad hrf rd.not_init wx (h.data tx).1 (h.data tx).2.2.1 ne (h.order tx tr (by omega) (.inl wx))
    fun w' hw' hl' hi' ne' ne'' => by
      obtain ⟨k,t'⟩ := h.only hi' (.inr hw') hl'
      rcases Nat.lt_trichotomy k m with lt|rfl|lt
      · exact .inl (h.order t' tx lt (.inl hw'))
      · exact (ne' (h.alone t' tx rfl hw')).elim
      · refine .inr (h.order tr t' (Nat.lt_of_le_of_ne lt fun e => ?_) (.inr hw'))
        exact ne'' (h.alone t' tr e.symm hw')
  subst this
  exact ⟨m,rfl,tx,wx⟩

theorem source_num (hrf : G.rf w l r) : ∃ n, G.wv w = .num n := by
  obtain ⟨-,rd,-,hl⟩ := ad.wf.rf_wf _ _ _ hrf
  obtain ⟨n,tr⟩ := h.only rd.not_init (.inl rd) hl
  obtain ⟨_,-,tw,ww⟩ := h.source ad tr hrf
  exact (h.data tw).2.2.2 ww

theorem cell (start : ∀ {w}, G.IsInit w → G.In w l → G.wv w = .leftover ∨ ∃ n, G.wv w = .num n)
    (value : ∀ {n e}, T n e → G.Reads e → ∃ n, G.rv e = .num n) (near : ∀ {e}, ¬G.Remote e l) : G.Cell l done := by
  refine .numbers ad (fun {a b} hne hw hm hi hj hl hl' => ?_) (fun hi hw hl => (h.data (h.only hi (.inr hw) hl).choose_spec).2.2.2 hw) start
    (fun hrf => h.source_num ad hrf) (fun hi hm hl op ho => ?_) (fun hi hm hl hs => ?_) near
  · obtain ⟨m,ta⟩ := h.only hi (.inr hw) hl
    obtain ⟨n,tb⟩ := h.only hj hm hl'
    rcases Nat.lt_trichotomy m n with lt|rfl|lt
    · exact .inr (.inl (h.order ta tb lt (.inl hw)))
    · exact (hne (h.alone ta tb rfl hw)).elim
    · exact .inr (.inr (h.order tb ta lt (.inr hw)))
  · obtain ⟨_,t⟩ := h.only hi hm hl
    exact (h.data t).2.1.2.2 op ho (value t)
  · exact ((h.data (h.only hi hm hl).choose_spec).2.1.2.1 hs).elim

end InTurns
end Exec

namespace Prog
variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L] [DecidableEq R]
  [Inhabited Cta] [Inhabited Clu] [Inhabited L] {P : Prog Th Cta Clu L R} {runs : Th → List (StepOut L)}
  {E : Type} {G : Exec (ids Th Cta Clu L) E}

/-- **An execution safe at every location is free of faults of memory.** -/
theorem Executes.sound (he : P.Executes runs G) (ha : G.Admitted) (initial : ∀ l, (P.init l).owed = false)
    (cancel : ∀ e l, ¬G.CancelIn e l) (some : ∀ e, G.IsMemOp e → G.fp e ≠ [])
    (cells : ∀ {e l}, ¬G.IsInit e → G.IsMemOp e → G.In e l → G.Cell l (P.Complete runs)) :
    ¬G.Race ∧ (¬∃ i, G.ReadsLeftover i) ∧ ¬G.Invalid ∧ (P.Complete runs → ¬G.OutsideLifetime ∧ ¬G.Leak) := by
  classical
  have at_ (e) (hm : G.IsMemOp e) : ∃ l, G.In e l := List.exists_mem_of_ne_nil _ (some e hm)
  refine ⟨Exec.no_race_of fun _ _ _ hne hw hm hi hj hl hl' hu => (cells hi (.inr hw) hl).order hne hw hm hi hj hl hl' hu,?_,?_,
    fun done => ⟨?_,?_⟩⟩
  · rintro ⟨r,ho,w,l,hrf,lo,-⟩
    obtain ⟨-,hr,-,hl⟩ := ha.wf.rf_wf _ _ _ hrf
    exact (cells hr.not_init (.inl hr) hl).full ho hrf lo
  · rintro (⟨e,op,hacc,hn⟩|⟨a,b,hco,hn,ho,hw⟩|⟨e,l,hs,hl,hlocal⟩)
    · obtain ⟨hi,hm⟩ := Exec.acc_mem hacc
      obtain ⟨l,hl⟩ := at_ e hm
      exact Bool.false_ne_true (hn.symm.trans ((cells hi hm hl).defined hi hm hl op hacc))
    · obtain ⟨hwa,hwb,l,hl,hl'⟩ := ha.wf.co_wf a b hco
      have hne : a ≠ b := by rintro rfl; exact ha.wf.co_irrefl a hco
      have hi : ¬G.IsInit b := fun h => ha.co_cycle hco (ha.wf.co_init b a h hwa ⟨l,hl',hl⟩ hne.symm)
      exact (cells hi (.inr hwb) hl').overwrite hco hn ho ⟨hwb,hw⟩ hi hl hl'
    · have : ¬G.IsInit e ∧ G.IsMemOp e := by
        suffices ∃ op, op ∈ G.acc? e by obtain ⟨op,h⟩ := this; exact Exec.acc_mem h
        cases he : G.ev e with
        | init => simp [Exec.strong,Exec.scope?,Exec.acc?,he] at hs
        | unit => simp [Exec.acc?,he]
        | own t r k x => cases x <;> simp [Exec.In,Exec.fp,Ev.fp,Exec.strong,Exec.scope?,Exec.acc?,he] at hl hs ⊢
      exact (cells this.1 this.2 hl).strong this.1 this.2 hl hs hlocal
  · rintro ⟨e,l,hr|hr,hn⟩
    · exact hn ((cells hr.not_init hr.1 hr.2.1).lifetime done hr)
    · exact cancel _ _ hr
  · rintro ⟨a,ho,hlast⟩
    have hw := Exec.writes_of_owed ho
    suffices (G.wv a).owed = false from Bool.false_ne_true (this.symm.trans ho)
    by_cases hi : G.IsInit a
    · obtain ⟨l,v,hev⟩ := hi
      rw [Exec.wv,hev,he.initial_value hev]
      exact initial l
    obtain ⟨l,hl⟩ := at_ a (.inr hw)
    exact (cells hi (.inr hw) hl).owed done hw hi hl hlast

/-- **Safety from the runs**: no failure to reach, no fault in any execution of runs stopped anywhere, and the least
waiting event of a stall answers. -/
theorem safe_of_sound (n : Nat) (hc : ∀ t, (P.env t).NoCancel) (ok : ¬P.Undefined)
    (sound : ∀ runs, P.Runs runs → ∀ {E : Type} {G : Exec (ids Th Cta Clu L) E}, P.Executes runs G → G.Admitted → ¬G.Failed →
      (∀ t, (runs t).length ≤ n) ∧ ¬G.Race ∧ (¬∃ i, G.ReadsLeftover i) ∧ ¬G.UnwaitedPhase ∧ ¬G.Invalid ∧
        (P.Complete runs → ¬G.OutsideLifetime ∧ ¬G.Leak))
    (waits : ∀ runs, P.Runs runs → ∀ {E : Type} {G : Exec (ids Th Cta Clu L) E}, P.Executes runs G →
      ∀ D, G.HangAt D → (∀ e t r k, D e → G.ev e ≠ .own t r k .fail) → (∀ t, (∀ e, G.thOf e = some t → D e) →
        ∃ s, Run (P.env t) (P.env t).start (runs t) s ∧ ∀ r y, ¬Valid (P.env t) s r y) → False) : P.Safe := by
  refine safe_of ok ⟨n,fun runs hr E G he ha nf => ?_⟩ ?_
  · obtain ⟨ht,race,left,phase,valid,fin⟩ := sound runs hr he ha nf
    have right : ¬G.Wrong := by
      rintro (h|h|h|h|h|h)
      · exact race h
      · exact left h
      · exact phase h
      · exact valid h
      · exact he.noRetryCancel hc hr.1 h
      · exact nf h
    exact ⟨ht,right,fun done bad => bad.elim right fun bad => bad.elim (fin done).1 (fin done).2⟩
  · rintro ⟨runs,hsched,E,G,D,_,he,hang,nf,hend⟩
    have hr := Prog.Runs.of_post hsched hend
    exact waits runs hr he D hang.whole nf fun t hdone => by
      obtain ⟨s,hrun,hx⟩ := hend t
      exact ⟨s,hrun,(hx hdone).resolve_right fun ⟨e,t,q,r,_,h,_⟩ => he.noCancel hc hr.1 e t q r h⟩

end Prog
end Lachesis
