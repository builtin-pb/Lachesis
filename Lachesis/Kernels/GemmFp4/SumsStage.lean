import Kernels.GemmFp4.Claim
import Kernels.GemmFp4.Chain

/-! # The launch bytes behind each operand read in the input ring -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec
open Flow (Took State)
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {nm : E → Name (Thread ℓ) Loc}
  (adm : ℓ.Admits text.program) (h : Contract ℓ text.program)
  (hr : (ℓ.prog text.program).Runs runs) (hx : (ℓ.prog text.program).Executes runs G) (ad : G.Admitted)
  (key : ∀ e, (ℓ.prog text.program).evAt runs (nm e) = some ((G.ev e).mapE nm))
  (inj : Function.Injective nm)
  (total : ∀ v, ((ℓ.prog text.program).evAt runs v).isSome → ∃ e, nm e = v)
  {s t t' : Thread ℓ} {k k' q q' j j' n n' m m' u a b : Nat} {p p' : Spot}
  {e f g' x y w : E} {o o' : AsyncOp} {X Y : Access Loc E .unit} {r r' : StepOut Loc}

  {N N' g : Nat} {i i' s₀ : E} {l : Loc}

include adm h hr hx ad key inj total in
/-- A read of an input's byte takes the launch's. -/
theorem launched (inp : Stage.Input ℓ g) (loc : ℓ.allocLoc 1 g = some l) (rf : G.rf w l x) : G.IsInit w ∧ G.In w l := by
  obtain ⟨ww,_,aw,_⟩ := ad.wf.rf_wf _ _ _ rf
  refine ⟨?_,aw⟩
  by_contra ni
  obtain ⟨_,_,_,_,rfl⟩ := KLaunch.allocLoc_heap loc
  rcases Stage.heap_access adm h hr hx ad key inj total aw (.inr ww) ni with ⟨_,_,_,_,_,_,_,C⟩ | ⟨no,_⟩
  · obtain ⟨_,a,e⟩ := C.cells _ (by rwa [Exec.In,Exec.fp,C.write] at aw)
    obtain rfl := KLaunch.allocLoc_inj e loc
    exact Stage.not_input h a inp
  · exact no ww


include key

/-- A unit's event is an access of its record. -/
theorem _root_.Lachesis.GemmFp4.Did.hits {p : Spot} {t : Thread ℓ} (D : Did runs t p m r) (iss : nm g' = .own t m 0 q) {X : Access Loc E .unit} (ev : G.ev x = .unit g' X) :
    ∃ us n b, nm x = .unit t m q n ∧ r.unit[q]? = some us ∧ us[n]? = some b ∧ X.fp = b.fp ∧ X.op.mapR nm = b.op.mapR (.unit t m q) := by
  obtain ⟨t',m',q',n,r',b,name,row,here,iss',eq⟩ := Prog.unit_name key ev
  obtain ⟨rfl,rfl,_,rfl⟩ := Name.own.inj (iss.symm.trans iss')
  obtain rfl := Option.some.inj (D.row.symm.trans row)
  obtain ⟨us,hu,hb⟩ := Option.bind_eq_some_iff.mp here
  obtain ⟨fp,op⟩ := Access.mk.inj eq
  exact ⟨us,n,b,name,hu,hb,fp,op⟩


theorem Did.unit (a : Did runs t p m r) {q j : Nat} (name : nm e = .unit t m q j) : ∃ b g y, (r.unit[q]?).bind (·[j]?) = some b ∧
    nm g = .own t m 0 q ∧ G.ev e = .unit g y ∧ y.fp = b.fp ∧ y.op.mapR nm = b.op.mapR (.unit t m q) := by
  have read := key e
  rw [name] at read
  simp only [Prog.evAt,a.row,Option.bind_some,Option.map_eq_some_iff] at read
  obtain ⟨b,hb,_⟩ := read
  obtain ⟨g,y,ev,iss,eq⟩ := Prog.unit_ev key name a.row hb
  exact ⟨b,g,y,hb,iss,ev,(Access.mk.inj eq).1,(Access.mk.inj eq).2⟩


include adm h hr hx ad inj total

theorem Fill.supplied (F : Fill G runs nm t N q m w i s₀)
    (at_ : (G.fp x)[n]? = some (octet (other t) ((slab (N % 5) q).1 + j)))
    (rf : G.rf w (octet (other t) ((slab (N % 5) q).1 + j)) x) :
    Supplied G x n ((brought ℓ (pair t) (1 - rank t) N q j).bind (ℓ.allocLoc 1)) := by
  refine ⟨w,_,at_,rf,?_⟩
  have at_ := (ad.wf.rf_wf _ _ _ rf).2.2.1
  obtain ⟨r,D⟩ := F.did
  obtain ⟨ls,ld,lf,y,z,rfl,_,_,copies,zeros⟩ := D.loads h F.ship
  obtain ⟨X,ev⟩ := Exec.unitOf_some F.unit
  obtain ⟨us,p,b,_,hu,hb,fpX,opX⟩ := D.hits key F.issued ev
  have inB : octet (other t) ((slab (N % 5) q).1 + j) ∈ b.fp := by rw [← fpX]; rwa [Exec.In,Exec.fp,ev] at at_
  have writes : b.op.writes = true := by
    have := F.writes.1
    rw [Exec.Writes,Exec.acc?,ev] at this
    rw [← writes_mapR (Name.unit (L := Loc) t m 0),← opX,writes_mapR]; exact this
  simp only [List.getElem?_cons_zero,Option.some.injEq] at hu
  subst hu
  rcases p with _ | _ | _ | p
  · cases hb; cases writes
  · cases hb
    obtain ⟨n₀,hn⟩ := List.mem_iff_getElem?.mp inB
    obtain ⟨j',_,g,l',e,f,loc,src⟩ := copies n₀ _ hn
    obtain rfl : j' = j := by have := (octet_inj.mp e).2; omega
    rw [f,Option.bind_some,loc]
    obtain ⟨c,op⟩ := op_copy opX
    rw [op] at opX
    obtain ⟨b',g',Y,hb',_,evc,fpc,opc⟩ := D.unit key (e := c) (q := 0) (j := 0) (by simpa [Op.mapR] using opX)
    cases hb'
    have fpr : G.fp c = ls := by rw [Exec.fp,evc]; exact fpc
    obtain ⟨s₀,rf⟩ := ad.wf.rf_total c l' (by rw [Exec.Reads,Exec.acc?,evc]; dsimp only; rw [op_read opc]; rfl)
      (by rw [Exec.In,fpr]; exact List.mem_of_getElem? src)
    obtain ⟨init,inS⟩ := launched adm h hr hx ad key inj total (brought_input f) loc rf
    refine ⟨s₀,init,inS,.single ⟨c,n₀,rf,F.writes.1,by rw [fpr]; exact src,by rw [Exec.fp,ev]; dsimp only; rw [fpX]; exact hn,.inl ⟨i,X.fp,?_⟩⟩⟩
    dsimp only
    rw [ev,← op]
  · cases hb
    have o := F.access.mem
    rw [Exec.obj,Exec.acc?,ev] at o
    dsimp only at o
    cases e : X.op <;> rw [e] at opX o <;> simp [Op.mapR,Access.signal] at opX
    obtain ⟨_,rfl,_⟩ := opX
    cases o
  · split at hb
    · simp at hb
    have : p = 0 ∧ b = ⟨lf,.write .weak 0⟩ := by
      rcases p with _ | p <;> simp at hb; exact ⟨rfl,hb.symm⟩
    obtain ⟨rfl,rfl⟩ := this
    obtain ⟨j',_,e,f⟩ := zeros _ inB
    obtain rfl : j' = j := by have := (octet_inj.mp e).2; omega
    rw [f]
    obtain ⟨fp,op⟩ := X
    have op := op_write opX
    dsimp only at op
    subst op
    exact ⟨i,fp,by rw [Exec.asyncOp,F.issue],ev⟩


/-! ## What the operands read -/

/-- **A byte that the matrix unit reads is the launch's, as the boxes of its step say.** -/
theorem Used.supplied (U : Used G runs t N q m u ((slab (N % 5) q').1 + j) x i) (lead : Lead t (wins ℓ t))
    (lt : N < turns ℓ (pair t) * steps ℓ) (ship : q' ∈ ships) (hj : j < (slab (N % 5) q').2) (at_ : (G.fp x)[n]? = some (octet u ((slab (N % 5) q').1 + j)))
    (rd : G.Reads x) : Supplied G x n ((brought ℓ (pair t) (u % 2) N q' j).bind (ℓ.allocLoc 1)) := by
  obtain ⟨w,rf⟩ := ad.wf.rf_total x _ rd (List.mem_of_getElem? at_)
  obtain ⟨t',q₁,m',i',s,F,w5,_,home⟩ := U.source adm h hr hx ad key inj total lead lt rf
  have inW := (ad.wf.rf_wf _ _ _ rf).2.2.1
  obtain ⟨j',hj',e⟩ := F.span _ inW
  obtain rfl := slab_one (Nat.mod_lt _ (by decide)) ship F.ship hj hj' (octet_inj.mp e).2
  subst home
  have near := U.near; have rl := rank_lt t'
  have c := F.supplied adm h hr hx ad key inj total at_ rf
  rw [show pair t' = pair t by unfold other at near; omega,show 1 - rank t' = other t' % 2 by unfold other; omega] at c
  exact c

end Lachesis.GemmFp4
