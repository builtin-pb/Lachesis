import Proofs.Snapshot.Fp8Gemm.Defined.Table
import Proofs.Snapshot.Fp8Gemm.Defined.Stage

/-! # What every reached state holds

While a thread's steps are valid, the registers of the table are written before each line, the usable cache policies are
the launch's, and the cluster barrier's halves are passed in turn. -/
namespace Lachesis.Project.Defined
open Flow Warp

variable {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)} {x : Trace e rs} {k : Nat}

theorem walk.reached {all : List Known} {a0 : Known} (cert : walk all 0 e.code all) (begin' : (x.st 0).pc = 0)
    (first : all[0]? = some a0) (start : a0.Holds (x.st 0)) (live : k ≤ rs.length) (good : ∀ j < k, Ready e (x.st j))
    (clean : ∀ j ≤ k, (x.st j).fault = false) :
    ∀ l, e.code[(x.st k).pc]? = some l → ∃ a : Known, all[(x.st k).pc]? = some a ∧ a.fits l ∧ a.Holds (x.st k) ∧
      ∀ q ∈ succs (x.st k).pc l.1 l.2, ∀ b, all[q]? = some b → b.le (a.after l) := by
  have line {p : Nat} {l : Line} (hl : e.code[p]? = some l) := walk.line (all := all) (p := 0) (k := p) cert List.drop_zero.symm hl
  simp only [Nat.zero_add] at line
  induction k with
  | zero =>
    intro l site
    obtain ⟨a,at_,ok,far⟩ := line site
    rw [begin',first] at at_
    cases at_
    exact ⟨_,by rw [begin',first],ok,start,far⟩
  | succ k ih =>
    intro l site
    have valid := (good k (Nat.lt_succ_self k)).valid (x.step (List.getElem?_eq_getElem (by omega : k < rs.length)))
    obtain ⟨_,g,i,here,facts⟩ := stepFacts valid
    obtain ⟨a,-,ok,has,far⟩ := ih (by omega) (fun j lt => good j (by omega)) (fun j le => clean j (by omega)) _ here
    obtain ⟨b,at_,ok',far'⟩ := line site
    have next : (x.st (k+1)).pc ∈ succs (x.st k).pc g i := by
      rcases nextPc_mem (facts.pc (clean _ le_rfl)) with yes|no
      · exact yes
      rw [no,List.getElem?_eq_none le_rfl] at site
      cases site
    exact ⟨b,at_,ok',(Known.Holds.step has ok here valid (clean _ le_rfl)).mono (far _ next b at_),far'⟩

end Lachesis.Project.Defined

namespace Lachesis.Gemm.Defined
open Front Project Project.Defined Flow Warp

set_option maxRecDepth 64000
set_option maxHeartbeats 20000000

/-- The cluster barrier's two halves are at lines 251 and 371, in that order on every way. -/
def orderly (l : Flow.Line) (p : Nat) : Bool :=
  (halves l.2 == if p = 251 ∨ p = 371 then 1 else 0) && ((halves l.2 == 0) || l.1.isNone) &&
  (succs p l.1 l.2).all fun q => if p < 251 then decide (q ≤ 251) else if p < 371 then decide (251 < q ∧ q ≤ 371) else decide (371 < q)

theorem orderlies : program.body.zipIdx.all (fun (l,p) => orderly l p) = true := by by_reduction

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {h : Host ℓ program a b c} (v : View h runs G) {t : Thread ℓ} {k : Nat}

theorem known (live : k ≤ (runs t).length) (good : ∀ j < k, Ready ((ℓ.prog program).env t) ((v.run t).st j))
    (clean : ∀ j ≤ k, ((v.run t).st j).fault = false) {l : Flow.Line} (site : program.body[((v.run t).st k).pc]? = some l) :
    ∃ a : Known, table[((v.run t).st k).pc]? = some a ∧ a.fits l ∧ a.Holds ((v.run t).st k) := by
  refine (walk.reached (e := (ℓ.prog program).env t) (x := v.run t) checked (by rw [v.start]; rfl) first ?_ live good clean l site).imp
    fun a r => ⟨r.1,r.2.1,r.2.2.1⟩
  rw [v.start]
  refine ⟨fun d hit => ?_,fun n _ d hit => by split at hit <;> simp at hit⟩
  change ((program.sregs[d]?).map _).isSome
  have : d < 10 := by
    by_contra! big
    rw [Nat.testBit_lt_two_pow (show 1023 < 2^d from (by decide : 1023 < 2^10).trans_le (Nat.pow_le_pow_right (by decide) big))] at hit
    cases hit
  rw [List.getElem?_eq_getElem (by rw [given]; exact this)]
  rfl

theorem passed (live : k ≤ (runs t).length) (good : ∀ j < k, Ready ((ℓ.prog program).env t) ((v.run t).st j))
    (clean : ∀ j ≤ k, ((v.run t).st j).fault = false) :
    ((v.run t).st k).policies = cachePolicies ∧ (((v.run t).st k).pc ≤ 251 → ((v.run t).st k).clu = 0) ∧
      (251 < ((v.run t).st k).pc → ((v.run t).st k).pc ≤ 371 → ((v.run t).st k).clu = 1) := by
  induction k with
  | zero =>
    rw [v.start]
    exact ⟨rfl,fun _ => rfl,fun hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨pol,low,mid⟩ := ih (by omega) (fun j lt => good j (by omega)) (fun j le => clean j (by omega))
    have valid := (good k (Nat.lt_succ_self k)).valid ((v.run t).step (List.getElem?_eq_getElem (by omega : k < (runs t).length)))
    obtain ⟨start,g,i,site,facts⟩ := stepFacts valid
    obtain ⟨a,-,ok,has⟩ := known v (by omega) (fun j lt => good j (by omega)) (fun j le => clean j (by omega)) site
    obtain ⟨on,val,_⟩ := has.operands (e := (ℓ.prog program).env t) ok
    have uses' : (uses i).isSome := by
      obtain ⟨xs,known,_⟩ := (Option.any_eq_true _ _).mp (Bool.and_eq_true_iff.mp ok).1
      exact Option.isSome_iff_exists.mpr ⟨xs,known⟩
    have line := List.all_eq_true.mp orderlies _ (List.mk_mem_zipIdx_iff_getElem?.2 site)
    simp only [orderly,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true] at line
    obtain ⟨⟨count,always⟩,far⟩ := line
    have both : ((v.run t).st (k+1)).policies = ((v.run t).st k).policies ∧
        ((v.run t).st (k+1)).clu = ((v.run t).st k).clu + halves i := by
      cases on with
      | true => have := counted uses' (took site val start valid); exact ⟨this.1,this.2 (clean _ le_rfl)⟩
      | false =>
        have none' : halves i = 0 := always.resolve_right fun n => by
          rw [Option.isNone_iff_eq_none.mp n] at val; cases val
        rw [((skip site val start).2 _ _ valid).2,none']
        exact ⟨rfl,rfl⟩
    refine ⟨both.1.trans pol,?_⟩
    rcases nextPc_mem (facts.pc (clean _ le_rfl)) with yes|no
    · have := List.all_eq_true.mp far _ yes
      rw [both.2,count]
      split at this
      · have p := of_decide_eq_true this
        rw [low (by omega)]
        refine ⟨fun _ => by rw [ite_eq_right (by omega)],by omega⟩
      split at this
      · have p := of_decide_eq_true this
        refine ⟨by omega,fun _ _ => ?_⟩
        by_cases e : ((v.run t).st k).pc = 251
        · rw [low (by omega),ite_eq_left (.inl e)]
        rw [mid (by omega) (by omega),ite_eq_right (by omega)]
      have p := of_decide_eq_true this
      exact ⟨by omega,by omega⟩
    have size : 1853 < program.body.length := List.getElem?_eq_some_iff.mp Scheduler.exit_line |>.choose
    have : 1853 < ((v.run t).st (k+1)).pc := by rw [no]; exact size
    exact ⟨by omega,by omega⟩

end Lachesis.Gemm.Defined
