import Proofs.Snapshot.Fp4Gemm.StallMeet
import Proofs.Snapshot.Fp4Gemm.HandleStops
import Proofs.Snapshot.Fp4Gemm.Events
import Proofs.Snapshot.Fp4Gemm.HandleGate
import Proofs.Snapshot.Shared.Project.Round

/-! # No thread stops in the head before the third round

Up to the loads of Tensor Memory's address the records are known without knowing what is done past the stops (`Heard.early`).
There a thread waits for its warp or for the cluster barrier's rounds, and lacks a thread stopped at an earlier line. So the
three rounds have passed wherever a thread stops, and what is done past a stop is what the threads do past their gates
(`Strays`). -/
namespace Lachesis.Fp4
open Front Static Project Warp
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch}

/-- Past its gate, which it reached as its tape says, a thread's plain stores lie in the staging area. -/
def Strays (ℓ : KLaunch) : Prop := ∀ {runs : Thread ℓ → List (StepOut Loc)} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  (v : View ℓ runs G) (win : Bool) (t : Thread ℓ) (g m : Nat) (c : Slot), (tape t win)[g]? = some c → c.spot = gate t →
    (∀ m' < g, ∀ a : Slot, (tape t win)[m']? = some a → a.Good (v.run t) m') → g ≤ m →
    ∀ e l, (v.name e).record = some (t,m) → G.IsThread e → ¬G.obj e → G.Writes e → G.In e l → ∃ o, 1024 ≤ o ∧ o < 33792 ∧ l = octet t.1.val o

theorem env_round (t : Thread ℓ) (n : Nat) : ((ℓ.prog program).env t).round n = .cround (ℓ.clusters.clu t.1) n := rfl

namespace Halt
variable {C : Stall (ℓ.prog program)} {v : View ℓ C.runs C.H} {live : Thread ℓ → Nat} {wins : Thread ℓ → Bool}
  (H : Halt C v live wins) {t s : Thread ℓ} {i j k m q : Nat} {r r' : StepOut Loc} {c : Slot} {p : Spot}
include H

/-- **A thread stopped at a cluster wait, and not at its warp's meeting, lacks a thread stopped before that round's arrival.** -/
theorem round_behind (wait : C.Waiting t (live t)) (hc : (tape t (wins t))[live t]? = some c) (line : c.spot.pc ∈ [98,116,156])
    (good : ∀ s : Thread ℓ, pair s = pair t → ∀ m < live s, ∀ a : Slot, (tape s (wins s))[m]? = some a →
      a.spot < c.spot → a.Good (v.run s) m) :
    C.Joining t (live t) ∨ c.spot.part = 0 ∧ ∃ s : Thread ℓ, pair s = pair t ∧ C.Waiting s (live s) ∧ ∃ a, (tape s (wins s))[live s]? = some a ∧ a.spot < c.spot := by
  have pr : Told v wins t (live t) := fun m lt a ha => good t rfl m lt a ha ((sorted_index (tape_sorted t (wins t)) ha hc).1.mpr lt)
  have hold {t : Thread ℓ} {m : Nat} {c : Slot} (hc : (tape t (wins t))[m]? = some c) (pr : Told v wins t m) :=
    Fp4.holds H.reckoned H.host (v.run t) (v.start t) (fun _ _ hc prior => at_slot H.host v t (wins t) hc prior) (List.getElem?_eq_some_iff.mp hc).1.le pr
  /- The wait is the second half of round `n`. -/
  have yes : half c := by
    obtain ⟨c',_,hc',op,_⟩ := H.slot wait pr
    obtain rfl := Option.some.inj (hc.symm.trans hc')
    refine half_of (call_line H.reckoned H.host (List.mem_of_getElem? hc) op ((v.run t).st (live t))) ?_
    rw [callAt]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at line
    rcases line with e | e | e <;> rw [e] <;> rfl
  obtain ⟨n,three,flat,count⟩ : ∃ n < 3, c.spot = ⟨0,0,0,0,[98,116,156].getD n 0⟩ ∧ rounds (tape t (wins t)) (live t) = 2*n+1 := by
    have at' := half_at.mpr ⟨_,_,hc,yes,rfl,rfl⟩
    have lt : rounds (tape t (wins t)) (live t) < 6 := (List.getElem?_eq_some_iff.mp at').1
    have odd := (half_even hc yes).not.mp (by revert line; generalize c.spot.pc = q; revert q; decide)
    refine ⟨rounds (tape t (wins t)) (live t) / 2,by omega,?_,by omega⟩
    generalize rounds (tape t (wins t)) (live t) = k at at' lt odd
    interval_cases k <;> first | exact (odd rfl).elim | exact (Option.some.inj at').symm
  have site : program.body[((C.tape t).st (live t)).pc]? = some (none,.cluWait) := by
    rw [← H.actual,(H.at_ hc pr).1,flat]; interval_cases n <;> by_reduction
  have clu : ((C.tape t).st (live t)).clu / 2 = n := by rw [← H.actual,(hold hc pr).clu,count]; omega
  by_cases paid : ∀ s : Thread ℓ, ℓ.clusters.clu s.1 = ℓ.clusters.clu t.1 →
      ∃ a, C.D a ∧ C.X.Arrival (((ℓ.prog program).env t).round (((C.tape t).st (live t)).clu/2)) a ∧ C.X.thOf a = some s
  · exact .inl (C.round H.host.admits H.whole wait site paid)
  right
  push Not at paid
  obtain ⟨s,clus,late⟩ := paid
  have same := H.host.same_clu.mp clus
  obtain ⟨m',a,ha,half',number,spot⟩ := (half_at (t := s) (win := wins s)).mp (show (halfLines.map fun q => (⟨0,0,0,0,q⟩ : Spot))[2*n]? = some ⟨0,0,0,0,[97,115,125].getD n 0⟩ by
    interval_cases n <;> rfl)
  have sorted := tape_sorted s (wins s)
  have inside := (List.getElem?_eq_some_iff.mp ha).1
  have below : a.spot < c.spot := by rw [spot,flat,Spot.lt_def]; interval_cases n <;> decide
  have before (m : Nat) (le : m ≤ m') (b : Slot) (hb : (tape s (wins s))[m]? = some b) : b.spot < c.spot := by
    rcases le.eq_or_lt with rfl | lt
    · rw [Option.some.inj (hb.symm.trans ha)]; exact below
    · exact Spot.trans ((sorted_index sorted hb ha).1.mpr lt) below
  have prs {q : Nat} (le : q ≤ live s) (le' : q ≤ m') : Told v wins s q := fun m lt b hb =>
    good s same m (by omega) b hb (before m (by omega) b hb)
  refine ⟨by rw [flat],s,same,?_⟩
  rcases Nat.lt_or_ge m' (live s) with lt | ge
  · exfalso
    have row := List.getElem?_eq_getElem (lt.trans_le (H.cut s).bound)
    have run := slot_took H.reckoned H.host ha (half_op half') (H.at_ ha (prs lt.le le_rfl)) (H.valid row)
    have e : callAt s a.spot (data ((v.run s).st m')) = .cluArrive .relaxed := by rw [callAt,spot]; interval_cases n <;> rfl
    rw [e] at run
    obtain ⟨_,mt,u,shape,_⟩ := Shape.cluArrive (H.clean (t := s) (m := m'+1) lt) run
    have ev : ownAt C.runs s m' 2 0 = some (.acc ⟨[((ℓ.prog program).env s).round (((v.run s).st m').clu/2)],
        .rmw (.strong (.relaxed,.relaxed) .cluster) .rendezvousArrive none u⟩) := by
      rw [ownAt,row,Option.bind_some,shape]; rfl
    obtain ⟨x,hx⟩ := H.event lt ev
    rw [H.named] at hx
    have evx := Prog.ev_own C.index.atName hx ev
    rw [(hold ha (prs lt.le le_rfl)).clu,number,Nat.mul_div_cancel_left _ (by decide)] at evx
    have word : ((ℓ.prog program).env s).round n = ((ℓ.prog program).env t).round (((C.tape t).st (live t)).clu/2) := by
      rw [clu,env_round,env_round,clus]
    rw [word] at evx
    exact late x.1 x.2 ⟨_,_,_,_,_,evx⟩ (by rw [Exec.thOf,evx])
  · exact ⟨H.stands (by omega) (prs le_rfl ge),_,List.getElem?_eq_getElem (by omega),before _ ge _ (List.getElem?_eq_getElem (by omega))⟩

end Halt
end Lachesis.Fp4
