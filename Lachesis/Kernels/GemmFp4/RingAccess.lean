import Kernels.GemmFp4.RingEvents
import Kernels.GemmFp4.DirectStage

/-! # Every data access in the input buffers -/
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
  (inj : Function.Injective name) (done : Finishes ℓ runs)

  {p p' : Spot} {N j k q : Nat} {r r' : StepOut Loc}

  {z : Access Loc Nat .unit} {o : Nat} {x y s : E}
  (cover : ∀ v, ((ℓ.prog text.program).evAt runs v).isSome → ∃ e, name e = v)

include h hx named in
theorem used_of (D : Did runs t (inStep ℓ N q) m r) (line : q ∈ feeds)
    (key : name x = .unit t m k j) (hit : (r.unit[k]?).bind (·[j]?) = some z)
    (far : 104 ≤ o) (at_ : X.In x (octet u o)) :
    ∃ i, Used X runs t N q m u o x i := by
  obtain ⟨i,⟨fp,op⟩,ev,ni,eq⟩ := Prog.unit_ev named key D.row hit
  obtain ⟨rfl,ope⟩ := Access.mk.inj eq
  have at' : octet u o ∈ z.fp := by simpa [Exec.In,Exec.fp,ev] using at_
  obtain ⟨⟨near,feedsAt⟩,act,com,own⟩ := D.feed h line hit at'
  have issue := Prog.ev_own named ni (x := .issue act) (by rw [ownAt,D.row]; exact own)
  obtain ⟨⟨v,rd⟩,b,hb,span⟩ := feedsAt (buffer_soft far)
  obtain ⟨o',hs,loc⟩ := span _ at'
  obtain ⟨rfl,rfl⟩ := octet_inj.mp loc
  dsimp only [inStep] at hs
  rw [Nat.div_add_mod'] at hs
  rw [rd] at ope
  have op' := op_read ope
  refine ⟨i,⟨_,D⟩,line,⟨act,com,issue⟩,by rw [Exec.issueOf,ev],?_,?_,near,hs⟩
  · refine shared_access issue (by cases act <;> first | rfl | cases com) ev (by rw [op']; rfl) at_ (fun l hl' => ?_) (by rw [op']; simp [Op.operand?])
    obtain ⟨o',_,rfl⟩ := span l hl'; exact octet_home hx _ _
  dsimp only at op'
  rw [Exec.Writes,Exec.acc?,ev]; dsimp only; rw [op']; simp [Op.writes]

include a h hr hx ad named inj cover in
theorem ring_access (far : 33792 ≤ o) (at_ : X.In x (octet u o)) (mem : X.IsMemOp x) (real : ¬X.IsInit x) :
    (∃ t N q m i s, Fill X runs name t N q m x i s ∧ N < turns ℓ (pair t) * steps ℓ ∧ kind t = 5 ∧ wins ℓ t) ∨
      ∃ t N q m i, Used X runs t N q m u o x i ∧ N < turns ℓ (pair t) * steps ℓ ∧ Lead t (wins ℓ t) := by
  cases ev : X.ev x with
  | init => exact (real ⟨_,_,ev⟩).elim
  | own t row k act =>
    cases act with
    | acc b =>
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,lt⟩ := direct_stage a h hr hx ad named ev (by omega) at_
      omega
    | _ => simp [IsMemOp,Reads,Writes,acc?,ev] at mem
  | unit g b =>
    obtain ⟨t,p,m,r,i,j,z,d,nm,hit,_,_,ra⟩ := unit_byte a h hr hx ad named ev at_ (buffer_soft (by omega))
    cases ra with
    | input _ _ _ loc =>
      obtain ⟨_,_,_,_,eq⟩ := KLaunch.allocLoc_heap loc; cases eq
    | stage => omega
    | fill line =>
      obtain ⟨w5,won,N,lt,eq⟩ := ship_step d.made line
      rw [eq] at d
      obtain ⟨i,s,f⟩ := filled_of h hx named inj cover d line nm hit (by omega) at_
      exact .inl ⟨_,_,_,_,_,_,f,lt,w5,won⟩
    | matrix line =>
      obtain ⟨lead,N,lt,eq⟩ := d.step line
      rw [eq] at d
      obtain ⟨i,use⟩ := used_of h hx named d line nm hit (by omega) at_
      exact .inr ⟨_,_,_,_,_,use,lt,lead⟩

end Lachesis.GemmFp4
