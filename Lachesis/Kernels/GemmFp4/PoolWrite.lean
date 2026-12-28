import Kernels.GemmFp4.Granted

/-! # All changes to one pair's allocator word -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec Stall
open Flow (State Took)
set_option maxHeartbeats 2200000
set_option maxRecDepth 30000

variable {ℓ : KLaunch} {t : Thread ℓ} {m n k j u : Nat}
  {runs : Thread ℓ → List (StepOut Loc)} {stop : Thread ℓ → Nat}
  {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E} {r : StepOut Loc}

variable (h : Contract ℓ text.program) (a : ℓ.Admits text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : Window ℓ text.program runs X stop) (ad : X.Admitted)
include h a hr hx ad

private theorem edit_site (le : m ≤ stop t) (row : (runs t)[m]? = some r) (touch : Touch r (.alloc u 2) true) :
    r.unit = [] ∧ ∀ (k j : Nat) (x : Access Loc Empty .thread), (r.own[k]?).bind (·[j]?) = some (.acc x) →
      x.op.writes → Loc.alloc u 2 ∈ x.fp →
      t.2.val = 0 ∧ kind t = 0 ∧ 2 * pair t = u ∧ k = 2 ∧ j = 0 ∧
      ∃ c : Slot, (tape t (wins ℓ t))[m]? = some c ∧ c.op.isSome ∧
       ((c.spot = grantAt ∧ rank t = 0 ∧ ∃ b w, x = ⟨[.alloc u 2],.rmw .weak (.alloc b 16) (some (.wait (.room 16))) w⟩ ∧
        ((Cond.room 16).eval w = some true → w.fits b 16)) ∨
       ∃ pc, (pc = 875 ∨ pc = 888) ∧ c.spot = farewell t pc ∧
         ∃ w, x = ⟨[.alloc u 2],.rmw .weak (leaveOp pc (rank t)) none w⟩) := by
  obtain ⟨c,slot,op,s,z,mark,pc,took⟩ := hx.touched h a hr ad le row touch
  obtain ⟨g,i,line,form⟩ := mark
  have sites : Static.lines (fun p gi => !manages gi.2 || tensorLines.contains p) 0 text.program.body := by by_reduction
  have where_ : c.spot.pc ∈ tensorLines := by
    rw [← pc]
    simpa only [Nat.zero_add,form,Bool.not_true,Bool.false_or,List.contains_iff_mem] using Static.lines.get sites line
  obtain ⟨zero,site⟩ := (steps_iff where_).mp (show Made t (wins ℓ t) c.spot from
    ⟨_,List.mem_of_getElem? slot,op,rfl⟩)
  rcases site with e|es
  · rw [e] at took
    refine ⟨(take_record h zero took).1,?_⟩
    intro k j x hit wr mem
    obtain ⟨lead,even,pair,stage,col,give⟩ := granted h zero took hit mem
    exact ⟨lead,zero,pair.symm,stage,col,c,slot,op,.inl ⟨e,even,give⟩⟩
  obtain ⟨p,line,here⟩ : ∃ p, (p = 875 ∨ p = 888) ∧ c.spot = farewell t p := by
    rcases es with e|e
    · exact ⟨_,.inl rfl,e⟩
    exact ⟨_,.inr rfl,e⟩
  rw [here] at took
  refine ⟨(leave_record h zero line took).1,?_⟩
  intro k j x hit wr mem
  obtain ⟨lead,pair,stage,col,edit⟩ :=
    ((leave_stage h zero line took (.inr ⟨_,_,_,hit⟩)).2 _ _ _ hit).1 u mem wr
  exact ⟨lead,zero,pair.symm,stage,col,c,slot,op,.inr ⟨p,line,here,edit⟩⟩

theorem Window.pool_writer {e : E} (real : ¬X.IsInit e) (wr : X.Writes e) (mem : X.In e (.alloc u 2)) :
    ∃ (t : Thread ℓ) (m : Nat) (c : Slot), t.2.val = 0 ∧ kind t = 0 ∧ 2 * pair t = u ∧
      (tape t (wins ℓ t))[m]? = some c ∧ c.op.isSome ∧
       ((c.spot = grantAt ∧ rank t = 0 ∧ ∃ b w, X.ev e = .own t (t,m) 2 (.acc
        ⟨[.alloc u 2],.rmw .weak (.alloc b 16) (some (.wait (.room 16))) w⟩) ∧
        ((Cond.room 16).eval w = some true → w.fits b 16)) ∨
       ∃ pc, (pc = 875 ∨ pc = 888) ∧ c.spot = farewell t pc ∧
         ∃ w, X.ev e = .own t (t,m) 2 (.acc ⟨[.alloc u 2],.rmw .weak (leaveOp pc (rank t)) none w⟩)) := by
  obtain ⟨name,_,_,ev,_⟩ := hx.events
  cases he : X.ev e with
  | init => exact (real ⟨_,_,he⟩).elim
  | unit =>
    obtain ⟨t,k,w,j,r,b0,_,read,hit,index,hb⟩ := Prog.unit_name ev he
    simp only [Access.mk.injEq] at hb
    simp only [Exec.In,Exec.fp,he] at mem
    simp only [Exec.Writes,Exec.acc?,he,Option.any_some] at wr
    rw [← writes_mapR name,hb.2,writes_mapR] at wr
    rw [hb.1] at mem
    obtain ⟨us,hu,hj⟩ := Option.bind_eq_some_iff.mp hit
    have unit := (edit_site (u := u) h a hr hx ad (hx.unit ev index) read
      (.inr ⟨us,List.mem_of_getElem? hu,b0,List.mem_of_getElem? hj,mem,wr⟩)).1
    simp [unit] at hu
  | own t q k x =>
    obtain ⟨m,j,rfl,_,at_⟩ := Prog.own_name ev he
    cases x with
    | acc b =>
      simp only [Exec.In,Exec.fp,he,Ev.fp] at mem
      simp only [Exec.Writes,Exec.acc?,he,Option.any_some,writes_mapR] at wr
      obtain ⟨r,row,hit⟩ := Option.bind_eq_some_iff.mp at_
      obtain ⟨lane,zero,pair,rfl,_,c,slot,op,site⟩ := (edit_site (u := u) h a hr hx ad
        (hx.past he) row (wr ▸ Touch.own hit mem)).2 _ _ _ hit wr mem
      refine ⟨t,m,c,lane,zero,pair,slot,op,?_⟩
      rcases site with ⟨s,e,x,y,rfl,fit⟩|⟨p,hp,s,y,rfl⟩
      · exact .inl ⟨s,e,x,y,rfl,fit⟩
      exact .inr ⟨p,hp,s,y,rfl⟩
    | _ => simp [Exec.Writes,acc?,he] at wr

theorem Window.pool_state (u : Nat) : Pool X u := by
  refine ⟨hx.events.finite_noninitial,?_,?_⟩
  · rintro z ⟨l,v,ev⟩ mem
    obtain rfl : l = .alloc u 2 := by simpa [Exec.In,fp,ev,eq_comm] using mem
    rw [wv,ev,hx.events.initial_value ev]
    rfl
  intro w real wr loc
  obtain ⟨t,m,c,_,_,_,_,_,site⟩ := hx.pool_writer h a hr ad real wr loc
  rcases site with ⟨_,_,b,y,ev,_⟩|⟨pc,hl,_,y,ev⟩
  · exact ⟨_,_,_,_,_,_,ev,.take _⟩
  refine ⟨_,_,_,_,_,_,ev,?_⟩
  rcases hl with rfl|rfl
  · exact .quit _ (rank_lt t)
  exact .free _ (rank_lt t)

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Window.pool_state
