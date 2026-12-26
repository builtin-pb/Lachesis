import Kernels.GemmFp4.CellCycle
import Kernels.GemmFp4.Data

/-! # What a cell grant can read -/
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



/-- Access order between the cell operations of the two leaders and the asynchronous units. -/
structure Tenure (X : Exec (ids (Thread ℓ) Nat Nat Loc) E) (name : E → Name (Thread ℓ) Loc) : Prop where
  before : ∀ {e u i n}, CellUse X e → X.In e (.cell u i n) →
    ∃ g, CellGrant X name u g ∧ X.In g (.cell u i n) ∧ X.Cause g e
  after : ∀ {e u i n f}, CellUse X e → X.In e (.cell u i n) → CellFree X name u f →
    X.In f (.cell u i n) → X.Cause e f
  written : ∀ {e u i n}, CellUse X e → X.In e (.cell u i n) → X.Reads e →
    ∃ w, CellUse X w ∧ X.Writes w ∧ X.In w (.cell u i n) ∧ w ≠ e ∧ X.Cause w e

theorem CellGrant.cells (grant : CellGrant X name u g) {l} (here : X.In g l) :
    ∃ v j k, l = Loc.cell v j k ∧ CellGrant X name v g := by
  obtain ⟨t,m,c,y,lane,group,side,slot,site,nm,ev⟩ := grant
  simp only [Exec.In,fp,ev,Ev.fp,bothSides,List.mem_append] at here
  rcases here with left|right
  · obtain ⟨j,_,k,_,rfl⟩ := mem_rectangle.mp left
    exact ⟨_,_,_,rfl,t,m,c,y,lane,by omega,side,slot,site,nm,ev⟩
  obtain ⟨j,_,k,_,rfl⟩ := mem_rectangle.mp right
  exact ⟨_,_,_,rfl,t,m,c,y,lane,by omega,side,slot,site,nm,ev⟩

theorem CellFree.cells (free : CellFree X name u f) {l} (here : X.In f l) :
    ∃ j k, l = Loc.cell u j k := by
  obtain ⟨t,_,_,_,_,rfl,_,_,_,ev⟩ := free
  simp only [Exec.In,fp,ev,Ev.fp] at here
  obtain ⟨j,_,k,_,rfl⟩ := mem_rectangle.mp here
  exact ⟨_,_,rfl⟩

include hx in
theorem init_cell (ini : X.IsInit w) (mem : X.In w (.cell u i n)) : X.wv w = .unheld := by
  obtain ⟨l,v,ev⟩ := ini
  obtain rfl : l = .cell u i n := by simpa [Exec.In,fp,ev,eq_comm] using mem
  rw [wv,ev,hx.initial_value ev]
  rfl

include a h hr hx ad

theorem use_value (use : CellUse X e) : ∃ n, X.wv e = .num n := by
  obtain ⟨g,⟨ls,o⟩,ev,mv⟩ := use
  change moves o = true at mv
  cases o with
  | read | write => simp [wv,acc?,ev]
  | copy r =>
    obtain ⟨ls',v,src⟩ := copy_source a h hr hx ad ev
    have rd : X.Reads r := by rw [Reads,acc?,src]; rfl
    have sr : ∀ b ∈ ls', Soft b := by
      rcases unit_kind a h hr hx ad src with ⟨_,⟨soft,_⟩|⟨_,bad⟩⟩|⟨_,_,_,_,bad⟩
      · exact soft
      · exact (bad rfl).elim
      contradiction
    rw [wv,acc?,ev]
    apply (ad.wf.rv_wf r rd).number
    intro w l rf
    obtain ⟨wr,_,here,mem⟩ := ad.wf.rf_wf _ _ _ rf
    exact soft_write a h hr hx ad (sr l (by simpa [Exec.In,fp,src] using mem)) here wr
  | _ => contradiction

variable (inj : Function.Injective name) (tn : Tenure X name)
include named inj tn

theorem grant_source (grant : CellGrant X name u g) (rf : X.rf w (.cell u i n) g) : X.IsInit w := by
  obtain ⟨wr,_,aw,ag⟩ := ad.wf.rf_wf _ _ _ rf
  by_contra real
  have late (prior : ∃ g', CellGrant X name u g' ∧ X.In g' (.cell u i n) ∧ X.Cause g' w) : False := by
    obtain ⟨g',gr,_,cause⟩ := prior
    obtain rfl := gr.one inj grant
    exact ad.not_cause_rf rf cause
  rcases cell_event a h hr hx ad named real (.inr wr) aw with use|gr|free
  · exact late (tn.before use aw)
  · obtain rfl := gr.one inj grant
    exact ad.rf_self rf real
  exact late (grant_free a h hr hx ad named free aw)

theorem grant_read (grant : CellGrant X name u g) (at_ : X.In g (.cell u i n)) :
    X.rv g = .unheld ∧ X.wv g = .leftover := by
  have fresh {w : E} {l : Loc} (rf : X.rf w l g) : X.wv w = .unheld := by
    obtain ⟨_,_,aw,ag⟩ := ad.wf.rf_wf _ _ _ rf
    obtain ⟨v,j,k,rfl,gr⟩ := grant.cells ag
    exact init_cell hx (grant_source a h hr hx ad named inj tn gr rf) aw
  have rd := grant.facts.1
  obtain ⟨w,rf⟩ := ad.wf.rf_total _ _ rd at_
  have ret := ad.wf.rv_wf g rd
  obtain ⟨w',l',rf',same⟩ := ret.object_source (ret.obj_of rf (by rw [fresh rf]; rfl))
  have read : X.rv g = .unheld := by rw [← same,fresh rf']
  refine ⟨read,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ev⟩ := grant
  simp [rv,acc?,ev,Op.rv?] at read
  simp [wv,acc?,ev,read,Upd.eval]

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.grant_read
