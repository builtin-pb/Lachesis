import Proofs.Snapshot.Fp4Gemm.OutputMemory
import Proofs.Snapshot.Fp4Gemm.Ring
import Proofs.Snapshot.Fp4Gemm.Target
import Proofs.Snapshot.Fp4Gemm.CellsUse

/-! # Where the operands in the input ring come from

A read of the matrix unit takes each byte of the ring from the fill of its own step (`Used.source`). `Fill.carries`: that fill
put there the launch's byte that the box says (`brought`), or a zero past the tensor's end. So every byte that a copy of factors
or a multiply reads is supplied by the launch (`Used.supplied`). -/
namespace Lachesis.Fp4
open Front Static Project Warp Protocol Exec
open Flow (Term Valuation State Took)

/-- Write `w` puts in byte `l` the launch's byte `g`, through any number of copies, or, where `g` is none, a tile load's zero. -/
def Carries' {I : Ids} [I.One] {E : Type} (X : Exec I E) (w : E) (l : I.Loc) : Option I.Loc → Prop
  | some g => ∃ s, X.IsInit s ∧ X.In s g ∧ Relation.ReflTransGen (Copies X) (s,g) (w,l)
  | none => ∃ i fp, X.asyncOp i = some .bulkMb ∧ X.ev w = .unit i ⟨fp,.write .weak 0⟩

theorem Carries'.supplied {I : Ids} [I.One] {E : Type} {X : Exec I E} {w r : E} {l : I.Loc} {g : Option I.Loc} {n : Nat} (c : Carries' X w l g)
    (at_ : (X.fp r)[n]? = some l) (rf : X.rf w l r) : Supplied X r n g := by
  refine ⟨w,l,at_,rf,?_⟩
  cases g <;> exact c

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool} {T : Tale v (fun t => (runs t).length) wins} {t t' : Thread ℓ}
  {N N' q q' u o m m' j n g : Nat} {r r' : StepOut Loc} {x y i i' s w e g' : E} {l : Loc}

/-- **A read's source**: a write of the location that comes before the read, where no other write of it can be read. -/
theorem source_of (ad : G.Admitted) (rf : G.rf w l y) (plain : ¬G.IsNc y) (wx : G.Writes x) (inX : G.In x l) (real : ¬G.IsInit x) (ne : x ≠ y)
    (go : G.Cause x y) : ¬G.IsInit w ∧ (w ≠ x → ¬G.Cause w x) ∧ ¬G.Cause y w := by
  obtain ⟨ww,_,inW,_⟩ := ad.wf.rf_wf _ _ _ rf
  exact ⟨fun init => ad.no_read_init rf plain init wx inX real ne go,
    fun ne' c => ad.no_read_overwritten rf plain wx inX ne'.symm ne go (ad.co_of_cause ww wx ⟨_,inW,inX⟩ ne' c),ad.not_cause_rf rf plain⟩

/-! ## What a fill puts there -/

/-- A read of an input's byte takes the launch's. -/
theorem launched (W : Whole T) (inp : Stage.Input ℓ g) (loc : ℓ.allocLoc 1 g = some l) (rf : G.rf w l x) : G.IsInit w ∧ G.In w l := by
  obtain ⟨ww,_,aw,_⟩ := v.admitted.wf.rf_wf _ _ _ rf
  refine ⟨?_,aw⟩
  by_contra ni
  obtain ⟨_,_,_,_,_,rfl⟩ := allocLoc_byte loc
  rcases Stage.heap_access W aw (.inr ww) ni with ⟨_,_,_,_,_,_,_,C⟩ | ⟨no,_⟩
  · obtain ⟨_,a,e⟩ := C.cells _ (by rwa [Exec.In,Exec.fp,C.write] at aw)
    obtain rfl := KLaunch.allocLoc_inj e loc
    exact Stage.not_input T.host a inp
  · exact no ww

/-- A unit's event is an access of its record. -/
theorem _root_.Lachesis.Fp4.Did.hits {p : Spot} {t : Thread ℓ} (D : Did T t p m r) (iss : v.name g' = .own t m 0 q) {X : Access Loc E .unit} (ev : G.ev x = .unit g' X) :
    ∃ us n b, v.name x = .unit t m q n ∧ r.unit[q]? = some us ∧ us[n]? = some b ∧ X.fp = b.fp ∧ X.op.mapR v.name = b.op.mapR (.unit t m q) := by
  obtain ⟨t',m',q',n,r',b,name,row,here,iss',eq⟩ := Prog.unit_name v.index.atName ev
  obtain ⟨rfl,rfl,_,rfl⟩ := Name.own.inj (iss.symm.trans iss')
  obtain rfl := Option.some.inj (D.row.symm.trans row)
  obtain ⟨us,hu,hb⟩ := Option.bind_eq_some_iff.mp here
  obtain ⟨fp,op⟩ := Access.mk.inj eq
  exact ⟨us,n,b,name,hu,hb,fp,op⟩

/-- **What a fill puts at a byte**: the launch's byte that its box says, or a zero where the box lies past the tensor. -/
theorem Fill.carries (W : Whole T) (F : Fill T t N q m w i s) (at_ : G.In w (octet (other t) ((slab (N % 5) q).1 + j))) :
    Carries' G w (octet (other t) ((slab (N % 5) q).1 + j)) ((brought ℓ (pair t) (1 - rank t) N q j).bind (ℓ.allocLoc 1)) := by
  have h := T.host
  obtain ⟨r,D⟩ := F.did
  obtain ⟨ls,ld,lf,n,y,z,rfl,_,_,copies,zeros⟩ := D.loads F.ship
  obtain ⟨X,ev⟩ := Exec.unitOf_some F.unit
  obtain ⟨us,p,b,_,hu,hb,fpX,opX⟩ := D.hits F.issued ev
  have inB : octet (other t) ((slab (N % 5) q).1 + j) ∈ b.fp := by rw [← fpX]; rwa [Exec.In,Exec.fp,ev] at at_
  have writes : b.op.writes = true := by
    have := F.writes.1
    rw [Exec.Writes,Exec.acc?,ev] at this
    rw [← Warp.writes_mapR (Name.unit (L := Loc) t m 0),← opX,Warp.writes_mapR]; exact this
  simp only [tileRec,List.getElem?_cons_zero,Option.some.injEq] at hu
  subst hu
  rcases p with _ | _ | _ | p
  · cases hb; cases writes
  · cases hb
    obtain ⟨n₀,hn⟩ := List.mem_iff_getElem?.mp inB
    obtain ⟨j',_,g,l',e,f,loc,src⟩ := copies n₀ _ hn
    obtain rfl : j' = j := by have := (octet_inj.mp e).2; omega
    rw [f,Option.bind_some,loc]
    obtain ⟨c,op⟩ := Cells.op_copy opX
    rw [op] at opX
    obtain ⟨b',g',Y,hb',_,evc,fpc,opc⟩ := D.unit (e := c) (q := 0) (j := 0) (by simpa [Op.mapR] using opX)
    cases hb'
    have fpr : G.fp c = ls := by rw [Exec.fp,evc]; exact fpc
    obtain ⟨s₀,rf⟩ := v.admitted.wf.rf_total c l' (by rw [Exec.Reads,Exec.acc?,evc]; dsimp only; rw [Cells.op_read opc]; rfl)
      (by rw [Exec.In,fpr]; exact List.mem_of_getElem? src)
    obtain ⟨init,inS⟩ := launched W (brought_input f) loc rf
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
    have op := Cells.op_write opX
    dsimp only at op
    subst op
    exact ⟨i,fp,by rw [Exec.asyncOp,F.issue],ev⟩

/-! ## What the operands read -/

/-- **A byte that the matrix unit reads is the launch's, as the boxes of its step say.** -/
theorem Used.supplied (W : Whole T) (U : Used T t N q m u ((slab (N % 5) q').1 + j) x i) (w4 : kind t = 4) (r0 : rank t = 0) (win : wins t)
    (lt : N < turns ℓ (pair t) * steps ℓ) (ship : q' ∈ ships) (hj : j < (slab (N % 5) q').2) (at_ : (G.fp x)[n]? = some (octet u ((slab (N % 5) q').1 + j)))
    (rd : G.Reads x) : Supplied G x n ((brought ℓ (pair t) (u % 2) N q' j).bind (ℓ.allocLoc 1)) := by
  obtain ⟨w,rf⟩ := v.admitted.wf.rf_total x _ rd (List.mem_of_getElem? at_)
  obtain ⟨t',q₁,m',i',s,F,w5,_,home⟩ := U.source W w4 r0 win lt rf
  have inW := (v.admitted.wf.rf_wf _ _ _ rf).2.2.1
  obtain ⟨j',hj',e⟩ := F.span _ inW
  obtain rfl := slab_one (Nat.mod_lt _ (by decide)) ship F.ship hj hj' (octet_inj.mp e).2
  subst home
  have near := U.near.1; have rl := rank_lt t'
  have c := F.carries W inW
  rw [show pair t' = pair t by unfold other at near; omega,show 1 - rank t' = other t' % 2 by unfold other; omega] at c
  exact c.supplied at_ rf

end Lachesis.Fp4
