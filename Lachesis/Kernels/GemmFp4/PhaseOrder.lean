import Kernels.GemmFp4.Area

/-! # Validity and order at each byte of a phase barrier -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {e b : E} {u o : Nat}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)
  (lo : o < 104)
include a h hr hx ad lo

private theorem phase_form (hi : ¬X.IsInit e) (hm : X.IsMemOp e) (mem : X.In e (octet u o)) :
    (∀ x ∈ X.acc? e, x.2.defined) ∧ (X.Writes e → (X.wv e).owed = false) ∧
      ((X.obj e ∧ ∃ w : Word, w.Real ℓ ∧ X.fp e = w.fp) ∨ (X.obj e = false ∧ X.Writes e ∧ ¬X.Reads e)) := by
  obtain ⟨name,inj,_,named,_⟩ := id hx
  have win := Window.full hx
  have rules := win.rules a h hr ad named inj (fun _ => le_rfl)
  rcases phase_access a h hr hx ad lo hi hm mem with obj|⟨_,_,_,_,_,ev⟩
  swap
  · simp [acc?,ev,Op.defined,Op.reads,Op.writes,Reads,Writes,Exec.obj,wv,Op.obj,Val.owed]
  by_cases wr : X.Writes e
  · rcases win.written a h hr ad named lo hi wr mem with ⟨no,_⟩|⟨w,real,_,_,pay⟩
    · rw [no] at obj; cases obj
    have good := (rules.good ad e).arr pay
    refine ⟨good.defined,fun _ => ?_,.inl ⟨obj,w,real,(win.update a h hr ad named pay).2⟩⟩
    obtain ⟨m,S,hist⟩ := good.history
    rw [hist.value]
    rfl
  obtain ⟨w,n,t,m,c,real,_,_,_,_,sc,y,read⟩ := win.probe a h hr ad lo mem obj wr
  have fp : X.fp e = w.fp := by
    rcases read with ev|⟨_,ev⟩ <;> rw [Exec.fp,ev] <;> rfl
  refine ⟨?_,fun yes => (wr yes).elim,.inl ⟨obj,w,real,fp⟩⟩
  rcases read with ev|⟨_,ev⟩
  · obtain ⟨z,word,init⟩ := win.seeded a h hr ad named inj (fun _ => le_rfl) w real e fp obj
    exact rules.test_defined ad word rfl (fun l => by rw [Exec.In,Exec.In,fp,init]) ev
  intro x hit
  have ans := ad.waitsSatisfied e x hit
  simp [acc?,ev] at hit
  subst x
  simp [Op.blocks,Op.answers] at ans
  simp [Op.defined,ans]


private theorem phase_first {name : E → Name (Thread ℓ) Loc}
    (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))
    (hi : ¬X.IsInit e) (wr : X.Writes e) (mem : X.In e (octet u o)) (no : X.obj e = false) :
    ∃ q v n, (q,v,n) ∈ seeds0 ++ seeds5 ∧ Began (fun t => (runs t).length) name u q e ∧
      v ≤ o ∧ o < v + 8 := by
  have win := Window.full hx
  rcases win.written a h hr ad named lo hi wr mem with ⟨_,hit⟩|⟨_,_,_,_,pay⟩
  · exact hit
  have ob := ((win.update a h hr ad named pay).1.modifies (Ring.Mode.upd_obj _ _)).obj
  rw [no] at ob
  contradiction

private theorem phase_cause (hi : ¬X.IsInit b) (wr : X.Writes b) (mem : X.In b (octet u o))
    (no : X.obj b = false) (other : X.In e (octet u o)) (obj : X.obj e)
    (place : ∃ w : Word, w.Real ℓ ∧ X.fp e = w.fp) : X.Cause b e := by
  obtain ⟨name,inj,_,named,_⟩ := id hx
  obtain ⟨q,v,n,seed,start,lower,upper⟩ := phase_first a h hr hx ad lo named hi wr mem no
  obtain ⟨w,real,fp⟩ := place
  rw [Exec.In,fp] at other
  obtain ⟨rfl,le,lt⟩ := Word.mem_fp.mp other
  obtain ⟨z,_,_,began,_,cause⟩ := (Window.full hx).observed_init a h hr ad named inj
    (fun _ => le_rfl) real obj (by rw [Exec.In,fp]; exact Word.mem_fp.mpr ⟨rfl,le_rfl,by omega⟩)
  cases seeds_apart _ seed _ (Word.seed real) (by dsimp only; omega) (by dsimp only; omega)
  rwa [start.one inj (Word.seed real) began]

theorem secure_phase
    (life : (ℓ.prog text.program).Complete runs → ∀ {y}, X.Remote y (octet u o) → X.InLifetime (X.home (octet u o)) y) :
    Secure X (octet u o) ((ℓ.prog text.program).Complete runs) := by
  refine ⟨?_,?_,fun hi hm mem _ => (phase_form a h hr hx ad lo hi hm mem).1,?_,?_,life,
    fun _ _ wr hi mem _ => (phase_form a h hr hx ad lo hi (.inr wr) mem).2.1 wr⟩
  · rintro ⟨x,y,wx,my,ix,iy,ex,ey,unit,atomic,xy,yx,_⟩
    rcases (phase_form a h hr hx ad lo ix (.inr wx) ex).2.2 with ⟨ox,place⟩|⟨nx,_⟩ <;>
      rcases (phase_form a h hr hx ad lo iy my ey).2.2 with ⟨oy,place'⟩|⟨ny,wy,_⟩
    · obtain ⟨w,real,fp⟩ := place
      obtain ⟨w',real',fp'⟩ := place'
      obtain rfl := Word.apart (l := octet u o) real real' (fp ▸ ex : octet u o ∈ w.fp) (fp' ▸ ey : octet u o ∈ w'.fp)
      exact atomic (.inr ⟨ox,oy,fun l => by rw [Exec.In,Exec.In,fp,fp']⟩)
    · exact yx (phase_cause a h hr hx ad lo iy wy ey ny ex ox place)
    · exact xy (phase_cause a h hr hx ad lo ix wx ex nx ey oy place')
    obtain ⟨name,inj,_,named,_⟩ := id hx
    obtain ⟨_,_,_,left,lx,_,_⟩ := phase_first a h hr hx ad lo named ix wx ex nx
    obtain ⟨_,_,_,right,ly,_,_⟩ := phase_first a h hr hx ad lo named iy wy ey ny
    cases seeds_apart _ left _ right (by dsimp only; omega) (by dsimp only; omega)
    exact Exec.ne_of_conflict wx ix unit atomic (lx.one inj left ly)
  · intro y x rf no
    obtain ⟨_,read,_,mem⟩ := ad.wf.rf_wf _ _ _ rf
    rcases (phase_form a h hr hx ad lo read.not_init (.inl read) mem).2.2 with ⟨ob,_⟩|⟨_,_,bad⟩
    · rw [no] at ob; contradiction
    exact (bad read).elim
  · intro x y co _ ob wo hi ex ey
    obtain ⟨wx,_,_⟩ := ad.wf.co_wf _ _ co
    have ix : ¬X.IsInit x := by
      rintro ⟨l,v,ev⟩
      obtain rfl : l = octet u o := by simpa [Exec.In,fp,ev,eq_comm] using ex
      rw [wv,ev,hx.initial_value ev] at ob
      cases ob
    rcases (phase_form a h hr hx ad lo hi (.inr wo.1) ey).2.2 with ⟨oy,_⟩|⟨ny,_⟩
    · exact wo.2 (obj_reads oy)
    rcases (phase_form a h hr hx ad lo ix (.inr wx) ex).2.2 with ⟨ox,place⟩|⟨nx,_⟩
    · exact ad.cohCause x y (.inr (.inl co)) (phase_cause a h hr hx ad lo hi wo.1 ey ny ex ox place)
    obtain ⟨name,inj,_,named,_⟩ := id hx
    obtain ⟨_,_,_,left,lx,_,_⟩ := phase_first a h hr hx ad lo named ix wx ex nx
    obtain ⟨_,_,_,right,ly,_,_⟩ := phase_first a h hr hx ad lo named hi wo.1 ey ny
    cases seeds_apart _ left _ right (by dsimp only; omega) (by dsimp only; omega)
    rw [lx.one inj left ly] at co
    exact ad.wf.co_irrefl _ co
  · intros
    rw [hx.space]
    exact fun h => Space.noConfusion h

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.secure_phase
