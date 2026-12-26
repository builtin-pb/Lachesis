import Kernels.GemmFp4.UnitCase

/-! # The source of a copy and the width of each matrix operand -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec
set_option maxRecDepth 30000
set_option maxHeartbeats 1500000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {t : Thread ℓ} {m : Nat} {r : StepOut Loc} {e : E}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)

include a h hr hx ad

theorem record_directed (row : (runs t)[m]? = some r) : Directed r :=
  record_cases a h hr hx ad Directed (by simp [Directed]) (fun made run _ => directed h made run) row

/-- A copy's source is a read of data. -/
theorem copy_source {g s : E} {fp : List Loc}
    (ev : X.ev e = .unit g ⟨fp,.copy s⟩) : ∃ fp' x, X.ev s = .unit g ⟨fp',.read .weak (.feed .src) x⟩ := by
  obtain ⟨nm,inj,_,named,_⟩ := id hx
  obtain ⟨t,m,u,j,r,b,name,row,there,here,eq⟩ := Prog.unit_name named ev
  obtain ⟨us,hu,hb⟩ := Option.bind_eq_some_iff.mp there
  obtain ⟨_,op⟩ := b
  have same : Op.copy (nm s) = op.mapR (.unit t m u) := (Access.mk.inj eq).2
  cases op <;> simp [Op.mapR] at same
  rename_i q
  rcases record_directed a h hr hx ad row us (List.mem_of_getElem? hu) _ (List.mem_of_getElem? hb) with
    ⟨_,src⟩|⟨_,_,_,_,_,eq,_⟩
  swap
  · cases eq
  obtain ⟨b,x,at_,is⟩ := src q rfl
  obtain ⟨g',b',ev',here',eq'⟩ := Prog.unit_ev named same row (by rw [hu]; exact at_)
  obtain rfl := inj (here'.trans here.symm)
  obtain ⟨fp',op'⟩ := b'
  have h := (Access.mk.inj eq').2
  rw [is] at h
  cases op' <;> simp [Op.mapR] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  exact ⟨fp',_,ev'⟩

omit a h hr ad in
theorem byte_wide {l : Loc} (no : ¬Cell l) : (X.space l).bits = 8 := by
  rw [hx.space]
  cases l with
  | cell => exact (no ⟨_,_,_,rfl⟩).elim
  | byte _ o _ =>
    rcases o with _ | ⟨_,_ | _⟩
    · change (if _ then Space.param else Space.global).bits = 8
      split <;> rfl
    · rfl
    · rfl
  | _ => rfl

omit a h hr ad hx in
theorem operand_acc {o : AsyncOperand} (op : X.operand? e = some o) : ∃ x, X.acc? e = some x ∧ x.2.operand? = some o ∧ Op.reads x.2 = true ∧ X.Reads e ∧ ¬X.IsInit e ∧
    ∃ g a, X.ev e = .unit g a ∧ x = ⟨_,a.op⟩ := by
  obtain ⟨x,act,h⟩ := Option.bind_eq_some_iff.mp op
  have rd : Op.reads x.2 = true := by obtain ⟨_,x⟩ := x; cases x <;> first | rfl | cases h
  refine ⟨x,act,h,rd,by rw [Exec.Reads,act]; exact rd,by rintro ⟨_,_,ev⟩; simp [Exec.acc?,ev] at act,?_⟩
  cases ev : X.ev e with
  | init => simp [Exec.acc?,ev] at act
  | unit g a => rw [Exec.acc?,ev] at act; exact ⟨g,a,rfl,(Option.some.inj act).symm⟩
  | own _ _ _ y =>
    rw [Exec.acc?,ev] at act
    cases y with
    | acc a =>
      cases act
      obtain ⟨_,o⟩ := a
      cases o with
      | read _ u _ => cases u <;> cases h
      | _ => cases h
    | _ => cases act

omit a h hr ad hx in
theorem operand_number (valid : ¬X.Invalid) {o : AsyncOperand} (op : X.operand? e = some o) :
    (X.rv e).obj = false := by
  obtain ⟨x,act,what,_,_,_,g,⟨ls,y⟩,ev,rfl⟩ := operand_acc op
  have good : y.defined = true := by
    by_contra bad
    exact valid (.inl ⟨e,_,act,Bool.eq_false_iff.mpr bad⟩)
  rw [rv,act]
  cases y with
  | read _ use v =>
    cases use; cases what
    simpa [Op.defined] using good
  | _ => cases what

theorem operand_places {o : AsyncOperand} {l : Loc} (op : X.operand? e = some o) (at_ : X.In e l) :
    (o = .src → (X.space l).bits = 8) ∧ (o = .tmem ∨ o = .acc → (X.space l).bits = 32) := by
  obtain ⟨x,act,what,_,_,_,g,b,ev,rfl⟩ := operand_acc op
  obtain ⟨nm,_,_,named,_⟩ := id hx
  obtain ⟨t,m,u,j,r,b',_,row,there,_,eq⟩ := Prog.unit_name named ev
  obtain ⟨us,hu,hb⟩ := Option.bind_eq_some_iff.mp there
  obtain ⟨fp,ops⟩ := Access.mk.inj eq
  simp only [Exec.In,Exec.fp,ev,fp] at at_
  have oper : b'.op.operand? = some o := by
    rw [← Op.operand?_mapR b'.op (Name.unit t m u : Nat → Name (Thread ℓ) Loc),← ops,Op.operand?_mapR]
    exact what
  rcases record_directed a h hr hx ad row us (List.mem_of_getElem? hu) _ (List.mem_of_getElem? hb) with
    ⟨moved,_⟩|⟨_,_,_,_,_,rfl,_⟩
  · rcases moved.2 with ⟨soft,tmem,acc,_⟩ | ⟨cell,src⟩
    · exact ⟨fun _ => byte_wide hx (by rintro ⟨_,_,_,rfl⟩; exact soft _ at_),
        fun e => (e.elim (fun e => tmem (oper.trans (congrArg _ e))) fun e => acc (oper.trans (congrArg _ e))).elim⟩
    refine ⟨fun e => (src (oper.trans (congrArg _ e))).elim,fun _ => ?_⟩
    obtain ⟨_,_,_,rfl⟩ := cell _ at_
    rw [hx.space]
    rfl
  cases oper

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.operand_places
