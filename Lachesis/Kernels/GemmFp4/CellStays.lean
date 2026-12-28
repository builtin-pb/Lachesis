import Kernels.GemmFp4.CellSafe
import Kernels.GemmFp4.Target

/-! # No copy takes a number out of a cell -/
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



theorem last_call {q : Nat} (late : 888 < q) (x : Nat → Nat) :
    callAt t (farewell t q) x = .asyncWait (.groupRead 0) ∨ callAt t (farewell t q) x = .exit := by
  change call _ _ _ _ _ _ _ q = _ ∨ call _ _ _ _ _ _ _ q = _
  by_lines first | (exfalso; omega) | exact .inl rfl | exact .inr rfl

include a h hr hx ad named

theorem free_last {l : Loc} (free : CellFree X name u f) (po : X.po f w) (here : X.In w l) : ¬X.Writes w := by
  obtain ⟨t,m,c,y,lane,home,slot,at_,nm,ev⟩ := free
  obtain ⟨t',q,q',k,k',z,z',he,hs,ord⟩ := po
  cases ev.symm.trans he
  intro wr
  obtain ⟨m',j,rfl,name',read⟩ := Prog.own_name named hs
  obtain ⟨r,row,hit⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨b,rfl⟩ : ∃ b, z' = Ev.acc b := by
    cases z' <;> first | exact ⟨_,rfl⟩ | simp [Writes,acc?,hs] at wr
  have writes : b.op.writes := by simpa [Writes,acc?,hs,writes_mapR] using wr
  rcases ord with later|⟨same,lt⟩
  · have less : m < m' := by
      obtain ⟨_,_,_,_,ro,_⟩ := id hx.upTo
      rw [ro] at later
      exact later.2
    simp only [Exec.In,fp,hs,Ev.fp] at here
    obtain ⟨d,dc,_,s,v,_,_,run⟩ := (Window.full hx).touched h a hr ad
      (issued_index hx hs).le row (Touch.own hit here)
    have spot : farewell t 888 < d.spot := by
      rw [← at_]
      exact (sorted_index (tape_sorted _ _) slot dc).1.mpr less
    obtain ⟨p,late,dp⟩ : ∃ p, 888 < p ∧ d.spot = farewell t p := by
      obtain ⟨_,_,S,x,_,_,_,_,rfl⟩ := tape_slot (List.mem_of_getElem? dc)
      cases S <;> rw [Spot.lt_def] at spot <;> simp [farewell,Entry.slot] at spot
      exact ⟨x.pc,spot,rfl⟩
    rw [dp] at run
    rcases last_call (t := t) late (data s) with e|e <;> rw [e] at run <;>
      obtain ⟨_,_,step⟩ := run <;> simp [Instr.step] at step <;> obtain ⟨rfl,_⟩ := step <;>
      rcases k' with _|k' <;> rcases j with _|j <;> simp at hit
  cases same
  have zero : kind t = 0 := by simp [kind,lane]
  obtain ⟨d,dc,op,dp⟩ : ∃ d : Slot, (tape t (wins ℓ t))[m]? = some d ∧ d.op.isSome ∧ d.spot = farewell t 888 := by
    obtain ⟨i,d,dc,op,dp⟩ := at_tensor (p := farewell t 888) zero (.inr (.inr rfl))
    obtain rfl := (sorted_index (tape_sorted _ _) slot dc).2.mp (at_.trans dp.symm)
    exact ⟨_,dc,op,dp⟩
  obtain ⟨r',s,v,row',ok,run⟩ := (Window.full hx).passed h a hr ad (issued_index hx ev) le_rfl dc op
  obtain rfl := Option.some.inj (row.symm.trans row')
  rw [dp] at run
  obtain ⟨_,_,_,_,blk,rest,_,_,eq⟩ := (leave_record h zero (.inr rfl) run).2 (.inl ok)
  rw [eq,ite_eq_left lane] at hit
  rcases k' with _|_|_|k'
  · omega
  · omega
  · omega
  cases blk <;> rcases k' with _|k' <;> rcases j with _|j <;> simp [syncEvs,meetEv] at hit
  subst b; cases writes

variable (inj : Function.Injective name) (tn : Tenure X name)
include inj tn in
theorem cell_stays {p q : E × Loc} {m : Nat} (cell : Cell p.2) (num : X.wv p.1 = .num m) :
    ¬Copies X p q := by
  rintro ⟨r,n,rf,wr,at_,put,how⟩
  have inR : X.In r p.2 := List.mem_of_getElem? at_
  obtain ⟨u,i,k,eq⟩ := cell
  rw [eq] at rf inR
  rcases how with ⟨g,fp,ev⟩|⟨po,_⟩
  · obtain ⟨_,_,src⟩ := copy_source a h hr hx ad ev
    have small := (operand_places a h hr hx ad (e := r) (o := .src)
      (by rw [Exec.operand?,Exec.acc?,src]; rfl) inR).1 rfl
    rw [hx.space] at small; cases small
  obtain ⟨_,rd,from_,_⟩ := ad.wf.rf_wf _ _ _ rf
  rcases cell_event a h hr hx ad named rd.not_init (.inl rd) inR with ⟨_,_,ev,_⟩|grant|free
  · obtain ⟨_,_,_,_,_,_,_,own,_⟩ := po
    cases ev.symm.trans own
  · have ini := grant_source a h hr hx ad named inj tn grant rf
    rw [init_cell hx ini from_] at num
    cases num
  exact free_last a h hr hx ad named free po (List.mem_of_getElem? put) wr

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.cell_stays
