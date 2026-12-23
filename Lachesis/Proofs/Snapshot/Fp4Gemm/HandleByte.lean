import Proofs.Snapshot.Fp4Gemm.Space
import Proofs.Snapshot.Fp4Gemm.ByRoles
import Proofs.Snapshot.Fp8Gemm.Grant.Only

/-! # Only the allocation uses the pair's hand-over byte -/
namespace Lachesis.Fp4
open Front Static Project Warp
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc} {i : Instr Nat} {u : Nat}

/-- Instructions of Tensor Memory, and one that emits nothing, that hand nothing over. -/
def alone : Instr Nat → Bool
  | .dealloc .. | .relinquish | .mma .. | .tcLd .. | .tcCp .. | .createPolicy .. => true
  | _ => false

theorem tensors : (program.body.zipIdx.all fun (l,p) => Tensor.away l.2 || alone l.2 || p == 643) = true := by by_computation

private def detach (e : Env Nat Loc) (p : Pair Loc) : Env Nat Loc := { e with pair := some { p with hand := e.meet 0 } }

private theorem same (ok : alone i) (e : Env Nat Loc) {p : Pair Loc} (hp : e.pair = some p) (c : Lachesis.Choice i) :
    Instr.step (detach e p) s i c = Instr.step e s i c := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := e
  subst hp
  cases i <;> first | contradiction | rfl

theorem alone.quiet {w : Bool} (ok : alone i) (run : Took ((ℓ.prog program).env t) s i r z) : ¬Touch r (.hand u) w := by
  intro hit
  obtain ⟨c,step⟩ := run
  have pair : ((ℓ.prog program).env t).pair = some (pairOf ℓ.clusters t.1) := ite_eq_left (e := none) grouped
  have fp := instr_fp ((same (s := s) ok ((ℓ.prog program).env t) pair c).trans step)
  have miss : ∀ wr, ¬Placed (detach ((ℓ.prog program).env t) (pairOf ℓ.clusters t.1)) i wr (.hand u) := by
    rintro wr (⟨w,k,n,loc,_⟩|⟨_,he⟩|⟨_,he⟩|he|he|⟨p,pair,here⟩)
    · exact absurd (Warp.located (ℓ := ℓ) (d := program) (t := t) loc) (by simp [windowLoc])
    · cases he
    · cases he
    · cases he
    · cases he
    obtain rfl := Option.some.inj pair
    rcases here with he|⟨a,he⟩
    · cases he
    cases a <;> simp [pairOf] at he
  rcases hit with ⟨hs,ha,m,_⟩|⟨hu,ha,m,_⟩
  · obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hs
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp ha
    obtain ⟨_,_,_,_,_,_,eq,_⟩ := fp.meetAt miss (k := k) (j := j) (by rw [hk]; exact hj) m
    cases eq
  exact miss _ (fp.1 _ hu _ ha _ m)

/-- The byte is touched at line 643. -/
theorem byte_line {p : Nat} {g : Guard Nat} {w : Bool} (site : program.body[p]? = some (g,i)) (hit : Touch r (.hand u) w)
    (run : Took ((ℓ.prog program).env t) s i r z) : p = 643 := by
  have ok := List.all_eq_true.mp tensors ((g,i),p) (List.mk_mem_zipIdx_iff_getElem?.2 site)
  simp only [Bool.or_eq_true,beq_iff_eq] at ok
  rcases ok with (a | a) | a
  · rw [Tensor.only (l := .hand u) rfl hit run] at a; cases a
  · exact (alone.quiet a run hit).elim
  · exact a

end Lachesis.Fp4
