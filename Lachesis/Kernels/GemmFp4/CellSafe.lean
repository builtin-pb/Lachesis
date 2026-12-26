import Kernels.GemmFp4.CellValue

/-! # Tensor Memory cells under the grant, use and free order -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec Stall
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {e f g w : E}
  {u i n m : Nat} {t : Thread ℓ} {c : Slot} {name : E → Name (Thread ℓ) Loc}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)
  (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))
  (inj : Function.Injective name) (tn : Tenure X name)
include a h hr hx ad named inj tn


theorem cell_valid (hi : ¬X.IsInit e) (hm : X.IsMemOp e) (here : X.In e (.cell u i n))
    (ans : NumericRead X e) : ∀ op ∈ X.acc? e, op.2.defined := by
  intro op hit
  rcases cell_event a h hr hx ad named hi hm here with ⟨_,_,ev,mv⟩|grant|free
  · apply data_defined hit _ ans
    rw [Option.mem_def,acc?,ev] at hit
    cases hit
    exact mv
  · have value := (grant_read a h hr hx ad named inj tn grant here).1
    obtain ⟨_,_,_,_,_,_,_,_,_,_,ev⟩ := grant
    simp [rv,acc?,ev,Op.rv?] at value
    simp [acc?,ev] at hit
    subst op
    simp [Op.defined,Upd.eval,value]
  obtain ⟨⟨_,value⟩,_⟩ := free_read a h hr hx ad named inj tn free
  obtain ⟨_,_,_,_,_,_,_,_,_,ev⟩ := free
  simp [rv,acc?,ev,Op.rv?] at value
  simp [acc?,ev] at hit
  subst op
  simp [Op.defined,Upd.eval,value]

theorem secure_cell (order : ¬X.RaceAt (.cell u i n))
    (life : (ℓ.prog text.program).Complete runs → ∀ {y}, X.Remote y (.cell u i n) → X.InLifetime (X.home (.cell u i n)) y) :
    Secure X (.cell u i n) ((ℓ.prog text.program).Complete runs) := by
  refine ⟨order,?_,fun hi hm here => cell_valid a h hr hx ad named inj tn hi hm here,?_,?_,life,?_⟩
  · intro e w rf data
    obtain ⟨_,rd,_,here⟩ := ad.wf.rf_wf _ _ _ rf
    rcases cell_event a h hr hx ad named rd.not_init (.inl rd) here with use|grant|free
    · obtain ⟨v,ev⟩ := use_value a h hr hx ad (use_source a h hr hx ad named inj tn use rf)
      rw [ev]; exact ⟨rfl,fun _ h => by cases h⟩
    · exact (Bool.false_ne_true (data.symm.trans grant.facts.2.2.2.1)).elim
    exact (Bool.false_ne_true (data.symm.trans free.facts.2.2.2.1)).elim
  · intro x y co near obj wo hi ax ay
    have use : CellUse X y := by
      rcases cell_event a h hr hx ad named hi (.inr wo.1) ay with use|grant|free
      · exact use
      · exact (wo.2 grant.facts.1).elim
      exact (wo.2 free.facts.1).elim
    by_cases ini : X.IsInit x
    · obtain ⟨g,grant,ag,cause⟩ := tn.before use ay
      have ne := (use.not_grant grant).symm
      exact near g (ad.wf.co_init x g ini grant.facts.2.1 ⟨_,ax,ag⟩
        (by rintro rfl; exact grant.facts.2.2.1 ini))
        (ad.co_of_cause grant.facts.2.1 wo.1 ⟨_,ag,ay⟩ ne cause)
    rcases cell_event a h hr hx ad named ini (.inr (ad.wf.co_wf _ _ co).1) ax with move|grant|free
    · obtain ⟨v,ev⟩ := use_value a h hr hx ad move
      rw [ev] at obj; cases obj
    · rw [(grant_read a h hr hx ad named inj tn grant ax).2] at obj; cases obj
    exact ad.cohCause x y (.inr (.inl co)) (tn.after use ay free ax)
  · intros
    rw [hx.space]
    exact fun h => Space.noConfusion h
  intro _ w wr hi aw _
  rcases cell_event a h hr hx ad named hi (.inr wr) aw with use|grant|free
  · obtain ⟨v,ev⟩ := use_value a h hr hx ad use
    rw [ev]; rfl
  · rw [(grant_read a h hr hx ad named inj tn grant aw).2]; rfl
  rw [(free_read a h hr hx ad named inj tn free).2]; rfl

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.secure_cell
