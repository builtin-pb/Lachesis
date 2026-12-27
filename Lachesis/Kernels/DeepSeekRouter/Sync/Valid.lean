import Kernels.DeepSeekRouter.Sync.Sound
import Kernels.DeepSeekRouter.Exit

/-! # Validity on admitted prefixes

All noninitial data writers write numbers. Only a private read can
incur a leftover fault, and only if it reads from initialization.
For such reads the producer's replay excludes that source. -/

namespace Lachesis.Router.History
open Front Exec Realizable

variable {S : Launches} {gate : Gate} {left right : Launched}
    {H : History gate S left right} {e f : H.E} {l : Location}

private theorem initial_clear (S : Launches) (l : Location) : (S.prog.init l).owed = false := by
  rcases l with ⟨_|k,v⟩
  · cases v <;> try rfl
    case heap m b =>
      change (match S.init m b with | some n => Val.num n.val | none => .leftover).owed = false
      split <;> rfl
  · change (S.launches[k]?.elim .leftover fun g => g.ℓ.init g.d v).owed = false
    cases S.launches[k]? with
    | none => rfl
    | some g => exact g.ℓ.init_owed g.d v

private theorem mem_of_op {op} (h : op ∈ H.X.acc? e) : ¬H.X.IsInit e ∧ H.X.IsMemOp e := by
  constructor
  · rintro ⟨_,_,he⟩
    simp [acc?,he] at h
  rw [Option.mem_def] at h
  unfold IsMemOp Exec.Reads Writes
  split
  · exact .inr trivial
  rw [h]
  obtain ⟨_,op⟩ := op
  cases op <;> simp [Op.reads,Op.writes]

variable (H)
include H

private theorem no_blind (co : H.X.co e f) (obj : (H.X.wv e).obj) : H.X.Reads f := by
  obtain ⟨we,wf,⟨o,v⟩,he,hf⟩ := H.ok.wf.co_wf e f co
  have ne : e ≠ f := by rintro rfl; exact H.ok.wf.co_irrefl _ co
  have no : ¬H.X.IsInit f := fun hi =>
    H.ok.co_cycle co (H.ok.wf.co_init _ _ hi we ⟨_,hf,he⟩ ne.symm)
  cases H.access_case no (.inr wf) with
  | data ev op place =>
    have tag := (place hf).1
    by_cases init : H.X.IsInit e
    · exact (Bool.false_ne_true ((initial_plain tag init he).symm.trans obj)).elim
    obtain ⟨_,num⟩ := (H.sound (.inr we) init).plain tag he
    rw [num] at obj; cases obj
  | bar t hit => exact (H.sync_access t hit no).1
  | warp κ c w μ m hit => exact ((H.counted κ c w μ m).reads (.inr wf) no hit).1
  | round κ c d hit => exact ((H.round_counted κ c d).reads (.inr wf) no hit).1

private theorem nonlocal (no : ¬H.X.IsInit e) (hop : H.X.IsMemOp e) (hs : H.X.strong e)
    (hl : H.X.In e l) : H.X.space l ≠ .local := by
  cases H.access_case no hop with
  | data ev op place => rw [(place hl).2.2.2 hs]; simp
  | bar t hit =>
    rw [In,(H.sync_access t hit no).2.2,List.mem_singleton,bar] at hl
    rw [hl,H.own_space t.1 (by intros; simp)]
    intro h; cases h
  | warp κ c w μ m hit =>
    cases (H.counted κ c w μ m).one hit hl
    rw [H.own_space κ (by intros; simp)]
    intro h; cases h
  | round κ c d hit =>
    cases (H.round_counted κ c d).one hit hl
    rw [H.own_space κ (by intros; simp)]
    intro h; cases h

theorem valid : ¬H.X.Invalid ∧ ¬H.X.Leak ∧ ¬H.X.UnwaitedPhase := by
  refine ⟨?_,?_,?_⟩
  · rintro (⟨e,a,h,n⟩|⟨_,_,co,_,obj,n⟩|⟨e,l,hs,hl,loc⟩)
    · obtain ⟨no,hop⟩ := mem_of_op h
      exact Bool.false_ne_true (n.symm.trans ((H.sound hop no).defined _ h))
    · exact n (H.no_blind co obj)
    have mem : ∃ op, op ∈ H.X.acc? e := by
      cases he : H.X.ev e with
      | init => simp [strong,scope?,acc?,he] at hs
      | unit => simp [acc?,he]
      | own t r k x =>
        cases x <;> simp [In,fp_own he,Ev.fp,strong,scope?,acc?,he] at hl hs ⊢
    obtain ⟨_,ho⟩ := mem
    obtain ⟨no,hop⟩ := mem_of_op ho
    exact H.nonlocal no hop hs hl loc
  · rintro ⟨e,owed,_⟩
    have write := writes_of_owed owed
    by_cases init : H.X.IsInit e
    · obtain ⟨_,_,ev⟩ := init
      rw [wv,ev,H.graph.initial_value ev,initial_clear] at owed
      cases owed
    exact Bool.false_ne_true (((H.sound (.inr write) init).free write).symm.trans owed)
  · rintro ⟨e,h,_⟩
    cases op : H.X.acc? e with
    | none => simp [mbUpdate,upd?,op] at h
    | some a =>
      obtain ⟨no,hop⟩ := mem_of_op (H:=H) (e:=e) (op:=a) op
      exact (H.sound hop no).phase h

theorem no_leftover (private_source : ∀ {e w l}, H.X.rf w l e → H.X.space l = .local →
    ¬ H.X.IsInit w) (e : H.E) : ¬H.X.ReadsLeftover e := by
  rintro ⟨plain,w,l,rf,old,loc⟩
  obtain ⟨wr,rd,hw,hr⟩ := H.ok.wf.rf_wf w l e rf
  have no := rd.not_init
  cases H.access_case no (.inl rd) with
  | bar t hit =>
    exact Bool.false_ne_true (plain.symm.trans (H.sync_access t hit no).2.1)
  | warp κ c j μ m hit =>
    exact Bool.false_ne_true (plain.symm.trans ((H.counted κ c j μ m).reads (.inl rd) no hit).2)
  | round κ c d hit =>
    exact Bool.false_ne_true (plain.symm.trans ((H.round_counted κ c d).reads (.inl rd) no hit).2)
  | data ev op place =>
    obtain ⟨o,v⟩ := l
    obtain ⟨tag,ne,_⟩ := place hr
    obtain ⟨_,num⟩ := (H.sound (.inr wr) (private_source rf (loc.resolve_right ne))).plain tag hw
    rw [num] at old; cases old

theorem no_retry : ¬H.X.RetryCancel := by
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,issued,_⟩
  exact H.no_request issued

end Lachesis.Router.History

#print axioms Lachesis.Router.History.valid
#print axioms Lachesis.Router.History.no_leftover
#print axioms Lachesis.Router.History.no_retry
