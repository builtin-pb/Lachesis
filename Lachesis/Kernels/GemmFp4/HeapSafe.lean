import Kernels.GemmFp4.OutputMemory
import Kernels.GemmFp4.RingSafe

/-! # All tensor reads come from the inputs and overlapping output writes agree -/
namespace Lachesis.GemmFp4.Stage
open Front Static Warp Exec Stall
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {e f g w : E}
  {u i n m : Nat} {t : Thread ℓ} {c i' V V' c' o : Nat} {name : E → Name (Thread ℓ) Loc}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)
  (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))
  (inj : Function.Injective name)

  {p p' : Spot} {j k q q' : Nat} {r r' : StepOut Loc}
  {s t' : Thread ℓ} {x y z : E} {l : Loc} {ls ld : List Loc}
  (cover : ∀ v, ((ℓ.prog text.program).evAt runs v).isSome → ∃ e, name e = v)

open Flow (Took State)
theorem touched_load {env : Env Reg Loc} {σ τ : State} {d k j : Nat} {x : Access Loc Empty .thread}
    (hit : (r.own[k]?).bind (·[j]?) = some (.acc x)) (mem : l ∈ x.fp)
    (run : Took env σ (.ld .weak (.sp .global) 4 [141] (.imm d)) r τ) :
    ∃ n < 4, env.locate (.sp .global) 1 (d+n) = some l := by
  obtain ⟨_,_,step⟩ := run
  simp only [Instr.step,loadStep,TState.val,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.bind_some,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨ls,eq,rfl,_⟩ := step
  obtain ⟨st,hs,hb⟩ := Option.bind_eq_some_iff.mp hit
  cases List.mem_singleton.mp (List.mem_of_getElem? hs)
  obtain ⟨⟨fp,j⟩,m,eq'⟩ := List.mem_map.mp (List.mem_of_getElem? hb)
  cases eq'
  obtain ⟨i,hi,n,hn,loc⟩ := Env.elems_loc eq (List.fst_mem_of_mem_zipIdx m) mem
  obtain rfl : i = 0 := by simp at hi;exact hi
  exact ⟨n,hn,by simpa using loc⟩

include a h hr hx ad
include named inj cover in
theorem heap_access (at_ : X.In x (.heap k o)) (mem : X.IsMemOp x) (ni : ¬X.IsInit x) :
    (∃ t V m g y ls ld, Taken X runs name t V m g y x ls ld) ∨
      ¬X.Writes x ∧ ∃ n, Input ℓ n ∧ ℓ.allocLoc 1 n = some (.heap k o) := by
  cases ev : X.ev x with
  | init => exact (ni ⟨_,_,ev⟩).elim
  | own t row st act =>
    cases act with
    | acc b =>
      obtain ⟨m,j,p,r,_,_,D,hit,site⟩ := direct_call a h hr hx ad named ev (show Soft (.heap k o) from trivial) at_
      rcases site with ⟨_,rd,line⟩|⟨_,bad,_⟩
      swap; · cases bad
      have here : Loc.heap k o ∈ b.fp := by simpa [Exec.In,fp,ev,Ev.fp] using at_
      obtain ⟨s,z,run⟩ := D.took
      have call : callAt t p (data s) = .ld .weak (.sp .global) 4 [141] (.imm (alpha ℓ)) := by
        rw [callAt,line k o rfl];rfl
      rw [call] at run
      obtain ⟨n,hn,loc⟩ := touched_load hit here run
      rw [output_loc] at loc
      refine .inr ⟨by simp [Writes,acc?,ev,rd],_,?_,loc⟩
      exact ⟨(alpha ℓ,4),by simp [loaded],by dsimp only;omega,by dsimp only;omega⟩
    | _ => simp [IsMemOp,Reads,Writes,acc?,ev] at mem
  | unit g b =>
    obtain ⟨t,p,m,r,i,j,z,d,nm,hit,_,eq,ra⟩ := unit_byte a h hr hx ad named ev at_ trivial
    have here : Loc.heap k o ∈ z.fp := by simpa [Exec.In,fp,ev,(Access.mk.inj eq).1] using at_
    cases ra with
    | input _ rd src loc => exact .inr ⟨by simp [Writes,acc?,ev,rd],_,src,loc⟩
    | output line =>
      obtain ⟨V,_,loc,_⟩ := (made_out (by rw [line];decide)).mp d.made
      rw [loc,line] at d
      obtain ⟨g',y,ls,ld,⟨K,bad⟩|⟨K,_⟩⟩ := taken_at h named inj cover d nm hit here
      · obtain ⟨_,_,e⟩ := K.stage _ bad; cases e
      exact .inl ⟨_,_,_,_,_,_,_,K⟩

include named inj cover in
theorem heap_safe (k o : Nat) : ¬X.RaceAt (.heap k o) := by
  have apart {t V m g y x ls ld} (C : Taken X runs name t V m g y x ls ld) (at_ : X.In x (.heap k o)) : ∃ n, Within t V n ∧ ℓ.allocLoc 1 n = some (.heap k o) :=
    C.cells _ (by rwa [Exec.In,Exec.fp,C.write] at at_)
  have clash {t V m g y x ls ld} (C : Taken X runs name t V m g y x ls ld) (at_ : X.In x (.heap k o)) (inp : ∃ n, Input ℓ n ∧ ℓ.allocLoc 1 n = some (.heap k o)) : False := by
    obtain ⟨n,a,e⟩ := apart C at_
    obtain ⟨n',b,e'⟩ := inp
    obtain rfl := KLaunch.allocLoc_inj e e'
    exact not_input h a b
  rintro ⟨x,y,wx,my,nx,ny,ax,ay,_,_,_,_,no⟩
  rcases heap_access a h hr hx ad named inj cover ax (.inr wx) nx with ⟨t,V,m,g,z,ls,ld,A⟩ | ⟨bad,_⟩
  swap; · exact bad wx
  rcases heap_access a h hr hx ad named inj cover ay my ny with ⟨t',V',m',g',z',ls',ld',B⟩ | ⟨_,inp⟩
  · obtain ⟨n,atA,e⟩ := apart A ax
    obtain ⟨n',b,e'⟩ := apart B ay
    obtain rfl := KLaunch.allocLoc_inj e e'
    obtain ⟨cta,rfl⟩ := element_one h A.inside B.inside atA b
    exact no (same_write a h hr hx ad named inj cover A B cta)
  · exact clash A ax inp

theorem soft_safe (soft : Soft l) : ¬X.RaceAt l := by
  obtain ⟨nm,inj,cover,named,_⟩ := id hx
  apply buffer_safe a h hr hx ad _ soft
  rintro _ (⟨k,o,rfl⟩|⟨u,o,rfl,lo,hi⟩)
  · exact heap_safe a h hr hx ad named inj cover k o
  exact (stage_refilled a h hr hx ad named inj cover lo hi).race

end Lachesis.GemmFp4.Stage
#print axioms Lachesis.GemmFp4.Stage.soft_safe
