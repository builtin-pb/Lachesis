import Proofs.Snapshot.Fp4Gemm.SumsReads

/-! # The running sums

The multiplies of a turn form a chain, each adding one group of 64 terms to what the one before it left (`chain`), so every write of a multiply is a running
sum of its block (`sums_all`), and a turn's last holds all the groups (`last_sums`). -/
namespace Lachesis.Fp4
open Front Static Project Warp Protocol Exec
open Flow (Term Valuation State Took)
open Cells

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool} {T : Tale v (fun t => (runs t).length) wins} {t : Thread ℓ}
  {i j j' k k' m m' n n' p q u o : Nat} {r r' : StepOut Loc} {e g x y w : E} {l : Loc}

/-- **The `4k + j`-th multiply of a turn leaves in each CTA of the pair the running sum over `4k + j + 1` groups** of that CTA's half
of the turn's tile. -/
theorem chain (W : Whole T) (D : Did T t ⟨1,i,1,k,n⟩ m r) (at_ : sums[j]? = some n) (hq : q < 2)
    (name : v.name w = .unit t m q (first j k + 2)) : Summed ℓ program G (2 * tileRow ℓ (pair t) i + q) (tileCol ℓ (pair t) i) (4 * k + j + 1) w := by
  induction o : 4 * k + j using Nat.strong_induction_on generalizing k j n m r w with
  | _ o' ih =>
  subst o
  obtain ⟨w₁,g,z,nw,iss,ev,only⟩ := D.writeSum W at_ hq
  obtain rfl := one_write name nw
  obtain ⟨_,_,_,_,_,_,_,issued⟩ := (D.work at_ hq iss ev).issued
  have fpw : G.fp w = sumCells (2 * pair t + q) (208 * (i % 2)) := by rw [Exec.fp,ev]
  -- the accesses of the multiply's unit are those of the write's
  have near {e p} (h : v.name e = .unit t m q p) : G.SameUnit e w := by
    obtain ⟨_,_,_,_,_,_,f,_,evf,nf⟩ := v.index.unitAt h D.row
    obtain rfl := v.index.inj (nf.trans iss.symm)
    exact ⟨f,by rw [Exec.issueOf,evf],by rw [Exec.issueOf,ev]⟩
  rw [Summed]
  refine ⟨by rw [Exec.Writes,Exec.acc?,ev]; rfl,by rw [fpw]; exact grid_length (f := fun r c => Loc.cell (2 * pair t + q) r (208 * (i % 2) + c)),⟨_,_,_,issued⟩,?_,fun h hh => ?_,?_,?_,?_⟩
  · obtain ⟨e,ne,op,len,all⟩ := D.readA W at_ hq; exact ⟨e,near ne,op,len,all⟩
  · obtain ⟨e,ne,op,len,cta,all⟩ := D.readB W at_ hq hh; exact ⟨e,near ne,op,len,cta,all⟩
  · obtain ⟨e,ne,op,len,all⟩ := D.readFactorsA W at_ hq; exact ⟨e,near ne,op,len,all⟩
  · obtain ⟨e,ne,op,len,all⟩ := D.readFactorsB W at_ hq; exact ⟨e,near ne,op,len,all⟩
  by_cases zero : 4 * k + j = 0
  · rw [ite_eq_left zero]
    obtain ⟨rfl,rfl⟩ : j = 0 ∧ k = 0 := by omega
    exact fun e same => D.nothing at_ hq name same
  rw [ite_eq_right zero]
  obtain ⟨e,ne,op,fpe,takes⟩ := D.readSum W at_ hq (by omega)
  obtain ⟨j',k',n',at',prev,le,lt⟩ := before_it (i := i) (k := k) at_ (by omega)
  obtain ⟨lead,hi,(hk : k < steps ℓ),_⟩ := made_work (sums_line at_).1 D.made
  obtain ⟨m',r',_,D'⟩ := D.before (((made_mma lead.warp lead.first hi).2 k' (by omega)).2 lead.won n' (sums_line at').1) lt
  obtain ⟨w',g',z',nw',_,ev',_⟩ := D'.writeSum W at' hq
  have := ih (4 * k' + j') (by omega) D' at' nw' rfl
  rw [show 4 * k' + j' + 1 = 4 * k + j from prev] at this
  exact ⟨e,w',near ne,op,this,fpe.trans fpw.symm,by rw [Exec.fp,ev',fpw],takes prev at' D' nw'⟩

/-- Only the four lines of `sums` multiply. -/
theorem call_multiplies {rank tid c i k p dst : Nat} {x : Nat → Nat} {shape : Nat × Nat} (h : (call ℓ rank tid c i k x p).emits (.mma dst shape) = true) :
    p ∈ sums := by
  revert h
  by_lines intro h; first | (cases h; done) | decide

/-- **Every write of a multiply is a running sum of its block.** -/
theorem sums_all (W : Whole T) {f : E} {dst : Nat} {shape : Nat × Nat} (wr : G.Writes w) (iss : G.Issued w f (.mma dst shape)) :
    ∃ m n q, Summed ℓ program G m n q w := by
  cases ev : G.ev w with
  | init | own => simp [Exec.Issued,Exec.issueOf,ev] at iss
  | unit f' X =>
  obtain ⟨iw,kind⟩ := iss
  obtain rfl : f' = f := by simpa [Exec.issueOf,ev] using iw
  obtain ⟨t,m,q,p,r,b,name,row,hit,who,_⟩ := Prog.unit_name v.index.atName ev
  obtain ⟨us,hu,_⟩ := Option.bind_eq_some_iff.mp hit
  have lt := (List.getElem?_eq_some_iff.mp hu).1
  obtain ⟨s,r',D⟩ := did_of T (e := w) (t := t) (m := m) (by rw [name]; rfl)
  obtain rfl := Option.some.inj (row.symm.trans D.row)
  obtain ⟨_,step⟩ := D.took
  obtain ⟨o,_,own,emits⟩ := Instr.step_emits step (List.ne_nil_of_mem (List.mem_of_getElem? hu))
  have evf := v.index.own (v := .issue o) who row (by simp [own,lt])
  rw [Exec.asyncOp,evf] at kind
  cases Option.some.inj kind
  have line := call_multiplies emits
  obtain ⟨_,_,_,place⟩ := made_work (List.mem_append_right _ line) D.made
  obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp line
  rw [place] at D
  have hq : q < 2 := by
    have run := D.took
    obtain ⟨_,_,_,few⟩ := sums_line at_
    rw [sum_call at_] at run
    have := (T.host.multiply_list (Nat.mod_lt _ (by decide)) few (show 464 + 4 * j + 4 ≤ 512 by omega) (show 480 + 8 * j + 8 ≤ 512 by omega) run).2.1
    omega
  obtain ⟨w₁,_,_,nw,_,_,only⟩ := D.writeSum W at_ hq
  obtain rfl := only _ _ name wr
  exact ⟨_,_,_,chain W D at_ hq nw⟩

/-- **The last multiply of a turn leaves the whole sum of its block's half**, row by row. -/
theorem last_sums (W : Whole T) {fp : List Loc} {z : Nat} (hq : q < 2) (work : Work T t i (steps ℓ - 1) 604 q (sumOp i 3) w ⟨fp,.write .weak z⟩) :
    Summed ℓ program G (2 * tileRow ℓ (pair t) i + q) (tileCol ℓ (pair t) i) (4 * steps ℓ) w ∧
      ∀ r < 128, ∀ n < 256, (G.fp w)[256 * r + n]? = some (.cell (2 * pair t + q) r (208 * (i % 2) + n)) := by
  obtain ⟨m,r,D,nw⟩ := work.wrote W (j := 3) rfl hq (by rw [work.writes]; rfl)
  obtain ⟨w₁,_,_,nw₁,_,ev₁,_⟩ := D.writeSum W (j := 3) rfl hq
  obtain rfl := one_write nw nw₁
  have := chain W D (j := 3) rfl hq nw
  have pos := work.step
  rw [show 4 * (steps ℓ - 1) + 3 + 1 = 4 * steps ℓ by omega] at this
  exact ⟨this,fun r hr n hn => by rw [Exec.fp,ev₁]; exact sumCells_get hr hn⟩

end Lachesis.Fp4
