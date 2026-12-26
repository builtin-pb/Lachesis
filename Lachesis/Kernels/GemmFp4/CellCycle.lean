import Kernels.GemmFp4.CellEvent

/-! # The two changes that delimit a cell's use -/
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



theorem CellGrant.one (inj : Function.Injective name) (one : CellGrant X name u e)
    (two : CellGrant X name u f) : e = f := by
  obtain ⟨t,m,c,_,lane,group,side,slot,at_,nm,_⟩ := one
  obtain ⟨s,n,d,_,lane',group',side',slot',at',nm',_⟩ := two
  obtain rfl := same_leader lane lane' (side.trans side'.symm) (group.trans group'.symm)
  obtain rfl := (sorted_index (tape_sorted _ _) slot slot').2.mp (at_.trans at'.symm)
  exact inj (nm.trans nm'.symm)

theorem CellFree.one (inj : Function.Injective name) (one : CellFree X name u e)
    (two : CellFree X name u f) : e = f := by
  obtain ⟨t,m,c,_,lane,home,slot,at_,nm,_⟩ := one
  obtain ⟨s,n,d,_,lane',home',slot',at',nm',_⟩ := two
  obtain rfl : t = s := Prod.ext (Fin.ext (home.trans home'.symm)) (Fin.ext (lane.trans lane'.symm))
  obtain rfl := (sorted_index (tape_sorted _ _) slot slot').2.mp (at_.trans at'.symm)
  exact inj (nm.trans nm'.symm)

theorem CellGrant.facts (grant : CellGrant X name u g) : X.Reads g ∧ X.Writes g ∧ ¬X.IsInit g ∧
    X.obj g ∧ X.upd? g = some (.alloc 0 16) ∧
    ∀ {v j k}, X.In g (.cell v j k) ↔ v / 2 = u / 2 ∧ j < 128 ∧ k < 512 := by
  obtain ⟨t,_,_,_,_,pair',_,_,_,_,ev⟩ := grant
  refine ⟨by rw [Reads,acc?,ev]; rfl,by rw [Writes,acc?,ev]; rfl,by simp [IsInit,ev],
    by rw [obj,acc?,ev]; rfl,by rw [upd?,acc?,ev]; rfl,?_⟩
  intro v j k
  rw [Exec.In,fp,ev,← pair']
  exact bothSides_mem

theorem CellFree.facts (free : CellFree X name u f) : X.Reads f ∧ X.Writes f ∧ ¬X.IsInit f ∧
    X.obj f ∧ X.upd? f = some (.dealloc (u%2) 0 16) := by
  obtain ⟨t,_,_,_,_,rfl,_,_,_,ev⟩ := free
  exact ⟨by rw [Reads,acc?,ev]; rfl,by rw [Writes,acc?,ev]; rfl,by simp [IsInit,ev],
    by rw [obj,acc?,ev]; rfl,by rw [upd?,acc?,ev]; rfl⟩

theorem CellUse.not_grant (use : CellUse X e) (grant : CellGrant X name u g) : e ≠ g := by
  rintro rfl
  obtain ⟨_,_,ev,_⟩ := use
  obtain ⟨_,_,_,_,_,_,_,_,_,_,eg⟩ := grant
  cases ev.symm.trans eg

include a h hr hx ad named

theorem grant_free (free : CellFree X name u f) (mem : X.In f (.cell u i n)) :
    ∃ g, CellGrant X name u g ∧ X.In g (.cell u i n) ∧ X.Cause g f := by
  obtain ⟨t,m,c,y,lane,rfl,slot,at_,nm,ev⟩ := free
  have zero : kind t = 0 := by simp [kind,lane]
  obtain ⟨s,j,d,lead,same,even,hit,op,site,lt,carry⟩ := leader_before a h hr hx ad lane zero slot
    (by rw [at_]; simp [Spot.lt_def,grantAt,farewell]) ev
  obtain ⟨v,atGrant⟩ := cell_record a h hr hx ad lead even hit op site lt
  obtain ⟨g,eg⟩ := hx.own_event atGrant
  have gm : X.In g (.cell t.1 i n) := by
    simp only [Exec.In,fp,ev,Ev.fp,cell_rectangle] at mem
    rw [Exec.In,fp,eg]
    exact bothSides_mem.mpr ⟨same.symm,by omega,by omega⟩
  have ne : g ≠ f := by rintro rfl; rw [eg] at ev; cases ev
  have real : ¬X.IsInit g := by simp [IsInit,eg]
  have wr : X.Writes g := by rw [Writes,acc?,eg]; rfl
  rcases cell_event a h hr hx ad named real (.inr wr) gm with ⟨_,_,bad,_⟩|gr|⟨_,_,_,_,_,_,_,_,_,bad⟩
  · cases eg.symm.trans bad
  · exact ⟨_,gr,gm,(carry eg (by decide)).reach.cause ne (by simp [proxy,eg]) (by simp [proxy,ev])⟩
  cases eg.symm.trans bad

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.grant_free
