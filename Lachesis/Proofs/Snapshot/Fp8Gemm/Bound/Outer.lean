import Proofs.Snapshot.Fp8Gemm.CLC.Bound
import Proofs.Snapshot.Fp8Gemm.Reader.Interactions
import Proofs.Snapshot.Shared.Project.Balance

/-! # Each outer branch consumes a distinct response -/
namespace Lachesis.Gemm.Bound
open Front Project Flow Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {l : Fin 32}
  {x : Actor} {i j k : Nat}

def outer (p : Nat) := [643,791,1024,1852].contains p

/-- A reader holds one unmatched receipt exactly in these intervals. -/
def pending (p : Nat) : Nat :=
  if (553 < p ∧ p ≤ 643) ∨ (767 < p ∧ p ≤ 791) ∨
     (862 < p ∧ p ≤ 1024) ∨ (1139 < p ∧ p ≤ 1852) then 1 else 0

def visits : Balance := ⟨Job.payloadPC,outer,pending⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 6000000 in
theorem flow : visits.check program.body := by by_reduction

def one : Flow.Line → Bool
  | (none,.ld _ _ _ [_] _) => true
  | _ => false

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1800000 in
theorem checks : program.body.zipIdx.all (fun (l,p) => !Job.payloadPC p || one l) = true := by
  by_reduction

theorem load {s z : State} {out : StepOut Loc}
    (step : Valid ((ℓ.prog program).env t) s out z)
    (site : Job.payloadPC s.pc) : Interaction.load.Hit out := by
  unfold Valid at step
  split at step <;> try contradiction
  rename_i g op line
  have ok := List.all_eq_true.mp checks ((g,op),s.pc) (List.mk_mem_zipIdx_iff_getElem?.mpr line)
  simp only [site,Bool.not_true,Bool.false_or] at ok
  unfold one at ok
  split at ok <;> try contradiction
  rename_i _ _ _ _ _ _ eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  rcases post_of_step step with ⟨_,cs,act⟩|⟨blocked,_⟩
  · simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.guard_eq_some',Option.pure_def,Option.some.injEq,Prod.mk.injEq] at act
    obtain ⟨_,_,ls,read,_,⟨len,_⟩,rfl,_⟩ := act
    have len' := Warp.elems_length read
    obtain ⟨_,rfl⟩ := List.length_eq_one_iff.mp len
    obtain ⟨_,rfl⟩ := List.length_eq_one_iff.mp len'
    exact ⟨_,List.mem_cons_self,_,List.mem_cons_self,rfl⟩
  simp [Guard.eval] at blocked

variable {h : Host ℓ program a b c} (v : View h runs G)
    (full : Total (ℓ.prog program) runs v.name)
    (sch : (ℓ.prog program).Scheduled runs)
    (tape : Tape ((ℓ.prog program).env t) (runs t)) (same : (v.run t).st = tape.st)
include full sch same

theorem reads (le : k ≤ (runs t).length) :
    tally (fun i => Job.payloadPC (tape.st i).pc) k ≤ ℓ.nctas+1 := by
  refine tally.capacity (slots := (v.book t).read) ?_
  intro j lt hit
  obtain ⟨out,row⟩ : ∃ out, (runs t)[j]? = some out := ⟨_,List.getElem?_eq_getElem (lt.trans_le le)⟩
  have op := load (tape.step row) hit
  rw [← same] at hit
  obtain ⟨busy,m,le,eq⟩ := (v.log t).load row op hit
  let u := t.1
  obtain ⟨x,atX⟩ := place_covers h (u := u) (t := t) rfl
  refine ⟨m,?_,eq.symm⟩
  rw [← atX] at busy le eq row
  rw [place_job] at busy
  have hx := reader_iff.mpr busy
  subst j
  obtain ⟨_,_,shape⟩ := CLC.load_row v u hx le row
  rw [shape] at row
  obtain ⟨e,pos⟩ := full (.own (place h u x) ((v.book (place h u x)).read m) 0 0)
    (by rw [Prog.evAt,ownAt,row]; rfl)
  obtain ⟨d,D⟩ := CLC.responses v u sch
  exact Nat.lt_succ_of_le ((D.agrees sch ⟨hx,le,pos⟩).1.trans D.cap)

theorem turns (le : k ≤ (runs t).length) :
    tally (fun i => outer (tape.st i).pc) k ≤ ℓ.nctas+1 := by
  have cap := reads v full sch tape same le
  have balance := Balance.exact_at (e := (ℓ.prog program).env t) flow (v.run t)
    (by rw [v.start]; rfl) le
  rw [same] at balance
  change tally (fun i => Job.payloadPC (tape.st i).pc) k =
    tally (fun i => outer (tape.st i).pc) k + _ at balance
  omega

end Lachesis.Gemm.Bound
