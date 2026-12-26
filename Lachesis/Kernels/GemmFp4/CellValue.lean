import Kernels.GemmFp4.CellSource

/-! # Values during the use of a cell -/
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

theorem use_source (use : CellUse X e) (rf : X.rf w (.cell u i n) e) : CellUse X w := by
  obtain ⟨wr,rd,aw,ae⟩ := ad.wf.rf_wf _ _ _ rf
  obtain ⟨x,unit,writes,inside,ne,cause⟩ := tn.written use ae rd
  have ix : ¬X.IsInit x := by
    obtain ⟨_,_,ev,_⟩ := unit
    simp [IsInit,ev]
  have iw : ¬X.IsInit w := fun ini => ad.no_read_init rf ini writes inside ix ne cause
  rcases cell_event a h hr hx ad named iw (.inr wr) aw with unit'|grant|free
  · exact unit'
  · obtain ⟨g,gr,ag,before⟩ := tn.before unit inside
    obtain rfl := gr.one inj grant
    have diff := unit.not_grant grant
    have co := ad.co_of_cause_rf rf writes inside diff ne cause
    exact (ad.cohCause _ _ (.inr (.inl co)) before).elim
  exact (ad.not_cause_rf rf (tn.after use ae free aw)).elim

theorem free_read (free : CellFree X name u f) :
    (∃ v, X.rv f = .num v) ∧ X.wv f = .unheld := by
  have rd := free.facts.1
  have num : ∃ v, X.rv f = .num v := by
    apply (ad.wf.rv_wf _ rd).number
    intro w l rf
    obtain ⟨wr,_,aw,af⟩ := ad.wf.rf_wf _ _ _ rf
    obtain ⟨j,k,rfl⟩ := free.cells af
    obtain ⟨g,gr,ag,prior⟩ := grant_free a h hr hx ad named free af
    have diff : g ≠ f := by
      have up := gr.facts.2.2.2.2.1
      rintro rfl
      rw [free.facts.2.2.2.2] at up
      cases up
    have iw : ¬X.IsInit w := fun ini => ad.no_read_init rf ini gr.facts.2.1 ag gr.facts.2.2.1 diff prior
    rcases cell_event a h hr hx ad named iw (.inr wr) aw with use|grant|freed
    · obtain ⟨_,eq⟩ := use_value a h hr hx ad use
      rw [eq]; rfl
    · rw [(grant_read a h hr hx ad named inj tn grant aw).2]; rfl
    obtain rfl := freed.one inj free
    exact (ad.rf_self rf iw).elim
  refine ⟨num,?_⟩
  obtain ⟨v,hv⟩ := num
  obtain ⟨_,_,_,_,_,_,_,_,_,ev⟩ := free
  simp [rv,acc?,ev,Op.rv?] at hv
  simp [wv,acc?,ev,hv,Upd.eval]

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.free_read
