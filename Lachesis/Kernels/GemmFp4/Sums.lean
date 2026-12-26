import Kernels.GemmFp4.SumsPacked

/-! # One chain of multiply instructions per output tile -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec
open Cells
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
  {s t t' : Thread ℓ} {i i' k k' q q' j j' n n' m m' u a b p : Nat} {p' : Spot}
  {e f g g' x y w : E} {o : Nat} {X Y : Access Loc E .unit} {r r' : StepOut Loc}


include adm h hr hx ad key inj total

/-- **The `4k + j`-th multiply of a turn leaves in each CTA of the pair the running sum over `4k + j + 1` groups** of that CTA's half
of the turn's tile. -/
theorem chain (D : Did runs t ⟨1,i,1,k,n⟩ m r) (at_ : sums[j]? = some n) (hq : q < 2)
    (name : nm w = .unit t m q (first j k + 2)) : Chain ℓ text.program G (2 * tileRow ℓ (pair t) i + q) (tileCol ℓ (pair t) i) (4 * k + j + 1) w := by
  classical
  induction o : 4 * k + j using Nat.strong_induction_on generalizing k j n m r w with
  | _ o' ih =>
  subst o
  obtain ⟨w₁,g,z,nw,iss,ev,only⟩ := D.writeSum h key inj total at_ hq
  obtain rfl := inj (name.trans nw.symm)
  obtain ⟨_,_,_,_,_,_,_,issued⟩ := (D.work h key at_ hq iss ev).issued
  have fpw : G.fp w = sumCells (2 * pair t + q) (208 * (i % 2)) := by rw [Exec.fp,ev]
  -- the accesses of the multiply's unit are those of the write's
  have near {e p} (h : nm e = .unit t m q p) : G.SameUnit e w := by
    obtain ⟨_,f,_,_,nf,evf,_⟩ := D.unit key h
    obtain rfl := inj (nf.trans iss.symm)
    exact ⟨f,by rw [Exec.issueOf,evf],by rw [Exec.issueOf,ev]⟩
  obtain ⟨a,na,oa,la,A⟩ := D.readA adm h hr hx ad key inj total at_ hq
  let : Nonempty E := ⟨w⟩
  choose! b nb ob lb cb B using fun u hu => D.readB adm h hr hx ad key inj total at_ hq (side := u) hu
  obtain ⟨sa,ns,os,ls,S⟩ := D.readFactorsA adm h hr hx ad key inj total at_ hq
  obtain ⟨sb,nt,ot,lt,T⟩ := D.readFactorsB adm h hr hx ad key inj total at_ hq
  have pack := fun {prev} => D.packed h key (prev := prev) at_ hq name na nb ns nt
  rw [Chain]
  let prev : Option E := if zero : 4 * k + j = 0 then none else some (D.readSum adm h hr hx ad key inj total at_ hq (by omega)).choose
  refine ⟨by rw [Exec.Writes,Exec.acc?,ev]; rfl,by rw [fpw]; exact grid_length (f := fun r c => Loc.cell (2 * pair t + q) r (208 * (i % 2) + c)),⟨_,_,_,issued⟩,a,b,sa,sb,prev,
    ⟨near na,oa,la,A⟩,fun side hs => ⟨near (nb side hs),ob side hs,lb side hs,cb side hs,B side hs⟩,
    ⟨near ns,os,ls,S⟩,⟨near nt,ot,lt,T⟩,?_,?_⟩
  · apply pack
    split
    · exact dite_eq_left (by assumption)
    unfold prev
    rw [dite_eq_right (by assumption)]
    exact ⟨_,rfl,(D.readSum adm h hr hx ad key inj total at_ hq (by omega)).choose_spec.1⟩
  by_cases zero : 4 * k + j = 0
  · rw [ite_eq_left zero]
    refine ⟨dite_eq_left zero,?_⟩
    obtain ⟨rfl,rfl⟩ : j = 0 ∧ k = 0 := by omega
    exact fun e same => D.nothing h key at_ hq name same
  rw [ite_eq_right zero]
  let R := D.readSum adm h hr hx ad key inj total at_ hq (by omega)
  obtain ⟨ne,op,fpe,takes⟩ := R.choose_spec
  obtain ⟨j',k',n',at',prev,le,lt⟩ := before_it (i := i) (k := k) at_ (by omega)
  obtain ⟨lead,hi,(hk : k < steps ℓ),_⟩ := (feeds_iff (p := ⟨1,i,1,k,n⟩) (sums_line at_).1).mp D.made
  obtain ⟨m',r',_,D'⟩ := D.prior adm h hr hx ad (((made_mma lead.warp lead.first hi).2 k' (by omega)).2 lead.won n' (sums_line at').1) lt
  obtain ⟨w',g',z',nw',_,ev',_⟩ := D'.writeSum h key inj total at' hq
  have := ih (4 * k' + j') (by omega) D' at' nw' rfl
  rw [show 4 * k' + j' + 1 = 4 * k + j from prev] at this
  exact ⟨R.choose,w',dite_eq_right zero,near ne,op,this,fpe.trans fpw.symm,by rw [Exec.fp,ev',fpw],takes prev at' D' nw'⟩


/-- **The last multiply of a turn leaves the whole sum of its block's half**, row by row. -/
theorem last_sums {fp : List Loc} {z : Nat} (hq : q < 2) (work : Work G runs nm t i (steps ℓ - 1) 604 q (sumOp i 3) w ⟨fp,.write .weak z⟩) :
    Chain ℓ text.program G (2 * tileRow ℓ (pair t) i + q) (tileCol ℓ (pair t) i) (4 * steps ℓ) w ∧
      ∀ r < 128, ∀ n < 256, (G.fp w)[256 * r + n]? = some (.cell (2 * pair t + q) r (208 * (i % 2) + n)) := by
  obtain ⟨m,r,D,nw⟩ := work.wrote h key inj total (j := 3) rfl hq (by rw [work.writes]; rfl)
  obtain ⟨w₁,_,_,nw₁,_,ev₁,_⟩ := D.writeSum h key inj total (j := 3) rfl hq
  obtain rfl := inj (nw.trans nw₁.symm)
  have := chain adm h hr hx ad key inj total D (j := 3) rfl hq nw
  have pos := work.step
  rw [show 4 * (steps ℓ - 1) + 3 + 1 = 4 * steps ℓ by omega] at this
  exact ⟨this,fun r hr n hn => by rw [Exec.fp,ev₁]; exact sumCells_get hr hn⟩

end Lachesis.GemmFp4
