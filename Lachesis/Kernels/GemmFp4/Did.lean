import Kernels.GemmFp4.PaidExit
/-! # The record of an executed call, located by its place in the lane -/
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

/-- Thread `t` made the call at place `p` in record `m`. -/
structure Did (runs : Thread ℓ → List (StepOut Loc)) (t : Thread ℓ) (p : Spot) (m : Nat) (r : StepOut Loc) : Prop where
  row : (runs t)[m]? = some r
  slot : ∃ c, (tape t (wins ℓ t))[m]? = some c ∧ c.op.isSome ∧ c.spot = p
  took : ∃ s z, Flow.Took ((ℓ.prog text.program).env t) s (callAt t p (data s)) r z

theorem Did.made (d : Did runs t p m r) : Made t (wins ℓ t) p :=
  have ⟨c,hc,op,at_⟩ := d.slot; ⟨c,List.mem_of_getElem? hc,op,at_⟩

theorem Did.lt (d : Did runs t p m r) (b : Did runs t p' i r') (lt : p < p') : m < i := by
  obtain ⟨c,hc,_,rfl⟩ := d.slot
  obtain ⟨v,hv,_,rfl⟩ := b.slot
  exact (sorted_index (tape_sorted _ _) hc hv).1.mp lt

theorem Did.same (d : Did runs t p m r) (b : Did runs t p i r') : m = i ∧ r = r' := by
  obtain ⟨c,hc,_,rfl⟩ := d.slot
  obtain ⟨v,hv,_,eq⟩ := b.slot
  obtain rfl := (sorted_index (tape_sorted _ _) hc hv).2.mp eq.symm
  exact ⟨rfl,Option.some.inj (d.row.symm.trans b.row)⟩

include a h hr hx ad in
theorem Did.prior (d : Did runs t p m r) (made : Made t (wins ℓ t) p') (lt : p' < p) :
    ∃ i r', i < m ∧ Did runs t p' i r' := by
  obtain ⟨c,hc,_,rfl⟩ := d.slot
  obtain ⟨i,b,r',s,z,less,slot,op,spot,row,_,took⟩ := (Window.full hx).past_site a h hr ad
    (fun _ => le_rfl) (List.getElem?_eq_some_iff.mp d.row).1.le hc made lt
  exact ⟨i,r',less,row,⟨_,slot,op,spot⟩,s,z,took⟩

include hx in
theorem Did.fence {c : Fence} (D : Did runs t p m r) (call : ∀ x, callAt t p x = .fence c) : ∃ f, X.ev f = .own t (t,m) 0 (.fence c) := by
  obtain ⟨_,_,told,pick,step⟩ := D.took
  rw [call] at step
  simp only [Instr.step,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  exact hx.own_event (t:=t) (i:=m) (k:=0) (j:=0) (x := .fence c) (by rw [ownAt,D.row,← step.1]; rfl)

include a h hr hx ad done in
theorem did (made : Made t (wins ℓ t) p) : ∃ i r, Did runs t p i r := by
  obtain ⟨i,c,r,s,z,_,slot,op,spot,row,_,took⟩ := complete_call a h hr hx ad done made
  exact ⟨i,r,row,⟨_,slot,op,spot⟩,s,z,took⟩

include a h hr hx ad named in
theorem unit_call {b : Access Loc E .unit} {l : Loc} (ev : X.ev e = .unit g b) (mem : X.In e l) :
    ∃ t p m r i j z, Did runs t p m r ∧ name e = .unit t m i j ∧ (r.unit[i]?).bind (·[j]?) = some z ∧
      name g = .own t m 0 i ∧ (⟨b.fp,b.op.mapR name⟩ : Access Loc _ .unit) = ⟨z.fp,z.op.mapR (.unit t m i)⟩ := by
  obtain ⟨t,m,i,j,r,z,ne,row,hit,ng,eq⟩ := Prog.unit_name named ev
  have here : l ∈ z.fp := by rw [← (Access.mk.inj eq).1]; simpa [Exec.In,fp,ev] using mem
  have touch : Touch r l z.op.writes := by
    obtain ⟨u,hu,hb⟩ := Option.bind_eq_some_iff.mp hit
    exact .inr ⟨u,List.mem_of_getElem? hu,z,List.mem_of_getElem? hb,here,rfl⟩
  obtain ⟨c,hc,op,s,f,_,_,took⟩ := (Window.full hx).touched h a hr ad
    (List.getElem?_eq_some_iff.mp row).1.le row touch
  exact ⟨t,_,m,r,i,j,z,⟨row,⟨_,hc,op,rfl⟩,s,f,took⟩,ne,hit,ng,eq⟩

include a h hr hx ad in
theorem Did.started {x : Ev Loc} (d : Did runs t p m r) (late : heading 146 < p)
    (ev : X.ev g = .own t (t,m) k x) (who : X.issueOf e = some g) (near : u / 2 = pair t) : ∃ o, X.IsThread o ∧ X.ctaOf o = u ∧ X.BaseOrBefore o e := by
  obtain ⟨c,slot,_,rfl⟩ := d.slot
  obtain ⟨o,th,home,path⟩ := starts_after a h hr hx ad slot late ev (.inr who) near
  exact ⟨o,th,home,.inr path⟩

end Lachesis.GemmFp4
