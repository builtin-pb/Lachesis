import Proofs.Snapshot.Fp8Gemm.Iterations.Load
import Proofs.Snapshot.Fp8Gemm.Iterations.Ports
import Proofs.Snapshot.Shared.Project.Query

/-! # The eight waits of a loader after its last fill

They ask for the eight stages of the input ring once more, as the next eight fills would. -/
namespace Lachesis.Gemm.Moves
open Front Project Flow Reader Iterations

namespace Rest

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

def inspect (_ : Nat) (l : Flow.Line) : List (Src Nat) :=
  match l with
  | (_,.waitLoop _ _ _ a _ q _ _ _ (some hint)) => [a,q,hint]
  | _ => []

noncomputable def body : Slice.Fragment := by_elab Slice.extract text 644 713 [340,341] inspect limits

theorem checked : body.check limits program.body := by by_reduction
theorem lo : body.first = 644 := by by_reduction
theorem hi : body.last = 713 := by by_reduction
theorem fields : body.supplied = [] := by by_reduction

def values' (r t bit s : Nat) := bindInputs r t false fun
  | 340 => bit
  | 341 => s
  | _ => 0

theorem init (r t bit s : Nat) : body.regs body.first (values' r t bit s) = [(340,some bit),(341,some s)] := by by_reduction

/-- The registers of the `j`-th wait's address and parity. -/
def place (j : Nat) : Nat := if j = 0 then 535 else 536+9*j
def parity (j : Nat) : Nat := if j = 0 then 340 else 533+9*j

theorem lines : ∀ j < 8, ∃ d, program.body[649+9*j]? = some
    (none,.waitLoop .acquire .cta d (.disp (place j) 32 0) .parity (.reg (parity j)) [] d false (some (.reg 536))) := by
  have test : (List.range 8).all (fun j => match program.body[649+9*j]? with
    | some (none,.waitLoop .acquire .cta d (.disp a 32 0) .parity (.reg q) [] d' false (some (.reg 536))) =>
      a == place j && q == parity j && d == d'
    | _ => false) = true := by by_reduction
  intro j hj
  have := List.all_eq_true.mp test j (List.mem_range.mpr hj)
  split at this <;> try contradiction
  rename_i eq
  simp only [Bool.and_eq_true,beq_iff_eq] at this
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := this
  exact ⟨_,eq⟩

theorem polls : ∀ r : Fin 4, ∀ s : Fin 8, ∀ b : Fin 2, ∀ j : Fin 8,
    body.operands (values' r 0 b s) (649+9*j) [.disp (place j) 32 0,.reg (parity j),.reg 536] =
      some [base r (64+8*((s.val+j.val)%8)),if s.val+j.val < 8 then b else 1-b,10000000] := by decide +kernel

theorem asks (r t n j : Nat) (hr : r < 4) (hj : j < 8) :
    body.operands (values' r t (Iterations.sent n) (n%8)) (649+9*j) [.disp (place j) 32 0,.reg (parity j),.reg 536] =
      some [base r (64+8*((n+j)%8)),Iterations.sent (n+j),10000000] := by
  have small : Iterations.sent n < 2 := by unfold Iterations.sent Rotation.lap Rotation.bit; simp
  have one := polls ⟨r,hr⟩ ⟨n%8,Nat.mod_lt _ (by decide)⟩ ⟨Iterations.sent n,small⟩ ⟨j,hj⟩
  dsimp only at one
  have turn : (if n%8+j < 8 then Iterations.sent n else 1-Iterations.sent n) = Iterations.sent (n+j) := by
    unfold Iterations.sent Rotation.lap Rotation.bit; simp; split <;> omega
  rw [show (n%8+j)%8 = (n+j)%8 by omega,turn] at one
  refine Eq.trans (Slice.Fragment.agree (ν := values' r 0 (Iterations.sent n) (n%8)) ?_) one
  interval_cases j <;> by_reduction

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} {t : Thread ℓ} {i k n j : Nat}

theorem quiet : intact 644 713 [] program.body := by by_reduction
theorem once : Interval.check ⟨0,712,[]⟩ program.body := by by_reduction

/-- The query of the `j`-th wait, from the registers the loop leaves. -/
theorem query (enter : (v.run t).reach i 644 (Load.state ℓ n)) (lo : i ≤ k) (live : k ≤ (runs t).length) (hj : j < 8)
    (pc : ((v.run t).st k).pc = 649+9*j) :
    Query (runs t) k (bytes t.1 (64+8*((n+j)%8)) 8) ((n+j)/8%2 == 0) := by
  have small : Iterations.sent n < 2 := by unfold Iterations.sent Rotation.lap Rotation.bit; simp
  have fix : Slice.Fixed ((ℓ.prog program).env t) limits (values' (ℓ.clusters.rank t.1) t.2 (Iterations.sent n) (n%8)) := by
    apply bounded h
    intro d
    split <;> omega
  obtain ⟨z,path,_⟩ := (v.run t).cross (i := i) quiet (fun le => by rw [(enter le).1]; decide)
  have im : body.Image (v.run t) i z (values' (ℓ.clusters.rank t.1) t.2 (Iterations.sent n) (n%8)) := by
    refine Slice.Fragment.project (v.start t) fix (config h) checked ?_ (by rw [Rest.lo,Rest.hi]; exact path) ?_
    · refine Slice.Fragment.beginAt ?_ (init _ _ _ _)
      rw [Rest.lo]
      intro le
      obtain ⟨at_,g⟩ := enter le
      exact ⟨at_,g.2.2.2.2.2.2.1,g.2.2.2.2.2.2.2.1,trivial⟩
    intro r _ _ _ _ d z mem
    rw [fields] at mem
    cases mem
  have near : k ≤ z := by
    by_contra! far
    have := (v.run t).past_head once (Nat.lt_of_lt_of_eq (by decide : 712 < 713) (path.endAt (by omega)).symm) far.le live
    omega
  obtain ⟨d,line⟩ := lines j hj
  rw [← pc] at line
  have call := (Trace.atWait (v.start t) live line
    (Slice.Fragment.Image.read im fix (config h) (asks _ t.2 n j (h.rank_lt _) hj) lo near live pc)
    ⟨_,h.barrier Gemm.layout .here (by omega) (by omega)⟩).2
  apply call.query (h.barrier Gemm.layout .here (by omega) (by omega))
  apply Bool.eq_iff_iff.mpr
  simp only [Phase.odd,Iterations.sent,Rotation.lap,Rotation.bit,ite_true,beq_iff_eq]
  omega

end Rest

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c} {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {v : View h runs G} {t : Thread ℓ}

/-- The loop leaves the loader's counters where the next fill would have them. -/
theorem leaving (role : View.assigned t .loader) (seen : Present v t) :
    (v.run t).reach (v.head t ((v.book t).last+1)) 644 (Load.state ℓ (((v.book t).last+1)*Iterations.count ℓ)) := by
  obtain ⟨k,_,_,path,post,_⟩ := Load.passes v (Load.current v role seen le_rfl)
  intro live
  have entry := (v.lower t _).trans live
  obtain ⟨q,eq,atQ,le,before⟩ := v.boundary t role le_rfl entry
  have near := (path.cut le atQ before Load.last).1 (by omega)
  have lt : q < (runs t).length := by omega
  obtain ⟨pc,regs⟩ := post (near.trans lt.le)
  have keep := (intact.carry (x := v.run t) Load.last (i := k) (j := q)
    (fun _ => pc.ge) (fun k lo l ok => before k (path.le.trans lo) l ok) near lt.le).2
  obtain ⟨g,o,site,_,frame⟩ := ((v.run t).step (List.getElem?_eq_getElem lt)).frame
  change program.body[_]? = _ at site
  rw [atQ lt.le] at site
  cases site.symm.trans (backedge .loader)
  obtain ⟨_,s,_⟩ := v.turns t role entry
  refine ⟨s.visits.exit live,?_⟩
  rw [Nat.succ_mul]
  refine regs.transport fun reg mem => ?_
  rw [eq,frame reg (by simp [Instr.dsts]),keep reg mem]

end Lachesis.Gemm.Moves
