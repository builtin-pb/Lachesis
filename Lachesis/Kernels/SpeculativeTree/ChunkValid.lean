import Kernels.SpeculativeTree.ChunkSound

/-! # No invalid operation, leak or missed phase

The only locations holding objects are the meeting and barrier
words. Each operation on either of them reads it. -/

namespace Lachesis.SpeculativeTree.History
open Front Exec

variable {S : Launches} {n : Nat} {calls : Nat → Batch} {H : History S programs n calls} {e f : H.E} {l : Location}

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

private theorem initial_plain {o v} (tag : dataByte v)
    (init : H.X.IsInit e) (hit : H.X.In e (o,v)) : (H.X.wv e).obj = false := by
  obtain ⟨l,w,ev⟩ := init
  rw [In,Exec.fp,ev,List.mem_singleton] at hit
  subst l
  rw [wv,ev,H.graph.initial_value ev]
  cases o with
  | none =>
    cases v <;> try contradiction
    · rfl
    · simp only [Launches.prog]
      split <;> rfl
  | some k =>
    change (S.launches[k]?.elim .leftover fun g => g.ℓ.init g.d v).obj = false
    cases S.launches[k]? with
    | none => rfl
    | some g =>
      cases v with
      | byte _ c _ =>
        cases c <;> simp only [Option.elim,KLaunch.init,Loc.init]
        all_goals repeat' split
        all_goals rfl
      | heap => simp only [Option.elim,KLaunch.init,Loc.init]; split <;> rfl
      | _ => contradiction

private theorem ByteCase.nonlocal (h : H.ByteCase e l) : H.X.space l ≠ .local := by
  cases h with
  | heap => rw [H.graph.space]; intro h; cases h
  | @param κ _ _ p => rw [H.param_space κ p]; simp
  | @shared κ | @meet κ => rw [H.own_space κ (by intros; simp)]; intro h; cases h
  | @sync t => rw [H.own_space t.1 (by intros; simp)]; intro h; cases h

private theorem mem_of_op {op} (h : op ∈ H.X.acc? e) : ¬H.X.IsInit e ∧ H.X.IsMemOp e := by
  constructor
  · rintro ⟨_,_,he⟩
    simp [acc?,he] at h
  rw [Option.mem_def] at h
  unfold IsMemOp Exec.Reads Exec.Writes
  split
  · exact .inr trivial
  rw [h]
  obtain ⟨_,op⟩ := op
  cases op <;> simp [Op.reads,Op.writes]

variable (H) (fed : H.X.Fed)
include H fed

private theorem no_blind (co : H.X.co e f) (obj : (H.X.wv e).obj) : H.X.Reads f := by
  obtain ⟨we,wf,⟨o,v⟩,he,hf⟩ := H.ok.wf.co_wf e f co
  have ne : e ≠ f := by rintro rfl; exact H.ok.wf.co_irrefl _ co
  have no : ¬H.X.IsInit f := fun hi =>
    H.ok.co_cycle co (H.ok.wf.co_init _ _ hi we ⟨_,hf,he⟩ ne.symm)
  have other : ¬ (dataByte v) := by
    intro tag
    by_cases init : H.X.IsInit e
    · exact Bool.false_ne_true ((initial_plain tag init he).symm.trans obj)
    exact Bool.false_ne_true (((H.sound fed (.inr we) init).plain tag he).symm.trans obj)
  cases H.case_of no (.inr wf) hf with
  | @sync t =>
    rw [← History.bar (S := S) t] at hf
    exact (H.sync_access t hf no).1
  | @meet κ c w μ n =>
    exact ((H.counted κ c w μ n).reads (.inr wf) no hf).1
  | _ => exact (other rfl).elim

theorem valid : ¬H.X.Invalid ∧ ¬H.X.Leak ∧ ¬H.X.UnwaitedPhase := by
  refine ⟨?_,?_,?_⟩
  · rintro (⟨e,a,h,n⟩|⟨_,_,co,_,obj,n⟩|⟨e,l,hs,hl,loc⟩)
    · obtain ⟨no,hop⟩ := mem_of_op h
      exact Bool.false_ne_true (n.symm.trans ((H.sound fed hop no).defined _ h))
    · exact n (H.no_blind fed co obj)
    have mem : ∃ op, op ∈ H.X.acc? e := by
      cases he : H.X.ev e with
      | init => simp [strong,scope?,acc?,he] at hs
      | unit => simp [acc?,he]
      | own t r k x =>
        cases x <;> simp [In,fp_own he,Ev.fp,strong,scope?,acc?,he] at hl hs ⊢
    obtain ⟨_,ho⟩ := mem
    obtain ⟨no,hop⟩ := mem_of_op ho
    exact (H.case_of no hop hl).nonlocal loc
  · rintro ⟨e,owed,_⟩
    have write := writes_of_owed owed
    by_cases init : H.X.IsInit e
    · obtain ⟨_,_,ev⟩ := init
      rw [wv,ev,H.graph.initial_value ev,initial_clear] at owed
      cases owed
    exact Bool.false_ne_true (((H.sound fed (.inr write) init).free write).symm.trans owed)
  · rintro ⟨e,h,_⟩
    cases op : H.X.acc? e with
    | none => simp [mbUpdate,upd?,op] at h
    | some a =>
      obtain ⟨no,hop⟩ := mem_of_op (H:=H) (e:=e) (op:=a) op
      exact (H.sound fed hop no).phase h

end Lachesis.SpeculativeTree.History
#print axioms Lachesis.SpeculativeTree.History.valid
