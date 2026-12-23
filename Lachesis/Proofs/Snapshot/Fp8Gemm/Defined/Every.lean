import Proofs.Snapshot.Fp8Gemm.Defined.Answers
import Proofs.Snapshot.Fp8Gemm.Defined.Transfers
import Proofs.Snapshot.Fp8Gemm.Defined.Multiplies
import Proofs.Snapshot.Fp8Gemm.Defined.Clean

/-! # Every state a thread reaches has a step

One case for each kind of instruction. A thread that has had a step at every position so far, and whose meetings have
not failed, has a step where it is, or has exited. -/
namespace Lachesis.Gemm.Defined
open Front Project Project.Defined Flow

set_option maxRecDepth 64000
section
set_option maxHeartbeats 20000000

/-- The elections, with the registers of each. -/
def polls : List (Nat × Nat × Nat × Nat × Nat) := votes ++ [(456,383,386,387,453),(512,421,424,425,509)] ++
  Iterations.Mma.ballots.map (fun b => (b.pc,b.mask,b.dst,b.out,b.load)) ++ [(1006,843,846,847,1003)]

theorem polled : ∀ b ∈ polls, Nomination program b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2 := by
  intro b hb
  simp only [polls,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at hb
  rcases hb with ((hb|rfl|rfl)|⟨b,hb,rfl⟩)|rfl
  · exact voting b hb
  · exact Iterations.Load.firstVote
  · exact Iterations.Load.nextVote
  · exact Iterations.Mma.verified b hb
  exact Iterations.Mma.lastVote

/-- Where each kind of instruction is that a general argument does not cover. -/
def located (l : Flow.Line) (p : Nat) : Bool := match l.2 with
  | .elect .. => (polls.map (·.1)).contains p
  | .cluArrive _ => p == 251
  | .cluWait => p == 371
  | .tryCancel .. => decide (718 ≤ p ∧ p ≤ 807)
  | .alloc .. => p == 813
  | .bar .. => (Crews.table.map (·.1)).contains p
  | .relinquish => p == 1026
  | .dealloc .. => p == 1080
  | .tcLd .. => (Output.strips.map (·.1)).contains p
  | .mma .. => (Mma.factors.map (·.1)).contains p
  | .cpBulk .. => l.1.isNone && decide (p ≤ 1852)
  | .ld _ (.sp .shared) .. | .ld _ (.sp .param) .. | .st .. | .mbInit .. | .arrive .. | .waitLoop .. | .mapa .. | .policy _ | .prefetchMap _
  | .commit .. | .clcQuery _ _ _ (some _) => true
  | .ld _ (.sp .global) .. => decide (1130 ≤ p ∧ p ≤ 1852)
  | i => plain i

theorem sites : program.body.zipIdx.all (fun (l,p) => located l p) = true := by by_reduction
end

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {h : Host ℓ program a b c} (v : View h runs G) {t : Thread ℓ} {k : Nat}
local notation "S" => Trace.st (v.run t) k
local notation "Eₜ" => Prog.env (ℓ.prog program) t

/-- The lines that need the allocation's address. -/
def Late (p : Nat) : Prop := 818 < p ∧ p ≤ 1081 ∨ 1087 < p ∧ p ≤ 1852

theorem every (all : Total (ℓ.prog program) runs v.name) (sch : (ℓ.prog program).Scheduled runs)
    (live : k ≤ (runs t).length) (good : ∀ j < k, Ready ((ℓ.prog program).env t) ((v.run t).st j))
    (clean : ∀ j ≤ k, ((v.run t).st j).fault = false) (zero : Late (S).pc → Handle v) :
    Exited ((ℓ.prog program).env t) (S) ∨ Ready ((ℓ.prog program).env t) (S) := by
  cases site : program.body[(S).pc]? with
  | none => exact .inl site
  | some l =>
  obtain ⟨g,i⟩ := l
  have fault := clean k le_rfl
  obtain ⟨tab,-,ok,has⟩ := known v live good clean site
  obtain ⟨on,val,reads⟩ := has.operands (e := Eₜ) ok
  cases on with
  | false => exact .inr ⟨_,_,(skip (e := Eₜ) site val fault).1⟩
  | true =>
  obtain ⟨xs,known,args⟩ := reads rfl
  clear reads
  have done (can : Can Eₜ (S) i) : Exited Eₜ (S) ∨ Ready Eₜ (S) := .inr (Can.valid site val fault can)
  have placed := List.all_eq_true.mp sites _ (List.mk_mem_zipIdx_iff_getElem?.2 site)
  -- The thread's role, past the opening.
  have stage : Ready Eₜ (S) ∨ (S).pc < 372 ∨ (S).pc = 1853 ∨ v.entry t ≤ k ∧
      ((part t).beginAt ≤ (S).pc ∧ (S).pc ≤ (part t).finish) := by
    rcases lt_or_ge (S).pc 372 with low|past
    · exact .inr (.inl low)
    rcases staged v live past with r|gone|⟨e,last|range⟩
    · exact .inl r
    · cases gone.symm.trans site
    · exact .inr (.inr (.inl last))
    exact .inr (.inr (.inr ⟨e,range⟩))
  rcases stage with r|stage
  · exact .inr r
  have mine (d : Reader.Client) (lo : (Reader.sites d).first ≤ (S).pc) (hi : (S).pc ≤ (Job.work d).finish) (up : (S).pc < 1853) :
      View.assigned t d ∧ v.entry t ≤ k := by
    have base : 373 ≤ (Reader.sites d).first := by cases d <;> decide
    rcases stage with low|last|⟨e,l,u⟩
    · omega
    · omega
    refine ⟨?_,e⟩
    unfold View.assigned
    change part t = _
    cases eq : part t with
    | idle => rw [eq] at l; change 1853 ≤ _ at l; omega
    | schedule =>
      rw [eq] at l u; change 718 ≤ _ at l; change _ ≤ 807 at u
      cases d <;> simp only [Reader.sites,Job.finish] at lo hi <;> omega
    | work d' =>
      rw [eq] at l u
      cases d <;> cases d' <;> first | rfl | (simp only [Reader.sites,Job.finish,Job.beginAt] at lo hi l u; omega)
  by_cases sched : 718 ≤ (S).pc ∧ (S).pc ≤ 807
  · have role : part t = .schedule := by
      rcases stage with low|last|⟨e,l,u⟩
      · omega
      · omega
      cases eq : part t with
      | idle => rw [eq] at l; change 1853 ≤ _ at l; omega
      | schedule => rfl
      | work d => rw [eq] at l u; cases d <;> simp only [Reader.sites,Job.finish,Job.beginAt] at l u <;> omega
    have entered : v.entry t ≤ k := by
      rcases stage with low|last|⟨e,-⟩ <;> omega
    exact ((((v.log t).scheduler role).1.enabled entered live).symm)
  have away : (S).pc < 718 ∨ 807 < (S).pc := by omega
  obtain ⟨win,elections⟩ := Warp.issued_winners v.issued v.met
  have whole : ℓ.nthreads % 32 = 0 := by rw [Scheduler.threads h]
  have share (kind : Access.shares i) : Can Eₜ (S) i :=
    Access.shared (u := t.1) h (v.run t) (v.start t) live site kind away known args
  have half' (low : (S).pc ≤ 371) := passed v live good clean
  by_cases easy : plain i
  · exact done (Project.Defined.plain.can easy known args)
  cases i
  case mbInit => exact done (share rfl)
  case arrive => exact done (share rfl)
  case waitLoop => exact done (share rfl)
  case mapa => exact done (share rfl)
  case st => exact done (share rfl)
  case ld o w n ds a =>
    cases w with
    | generic => exact absurd placed easy
    | cluster => exact absurd placed easy
    | sp q =>
      cases q <;> try exact absurd placed easy
      · exact done (share rfl)
      · have range := of_decide_eq_true placed
        obtain ⟨role,entered⟩ := mine .output (by change 1084 ≤ _; omega) (by change _ ≤ 1853; omega) (by omega)
        exact done (Scale.scales v all live good clean sch role entered site)
      exact done (parameter v live good site)
  case policy => exact done (policed v live good (passed v live good clean).1 site)
  case prefetchMap => exact done (fetched v live good site)
  case clcQuery d x o fld =>
    cases fld with
    | none => exact absurd rfl easy
    | some fld => exact done (answered v live good clean val site)
  case cluArrive =>
    have pc := beq_iff_eq.mp placed
    exact done (half (.inr ⟨⟨_,rfl⟩,by rw [(passed v live good clean).2.1 pc.le]⟩))
  case cluWait =>
    have pc := beq_iff_eq.mp placed
    exact done (half (.inl ⟨rfl,by rw [(passed v live good clean).2.2 (by omega) pc.le]⟩))
  case tryCancel => have := of_decide_eq_true placed; omega
  case elect d p m =>
    obtain ⟨b,hb,pc⟩ := List.mem_map.mp (List.contains_iff_mem.mp placed)
    exact .inr ((polled b hb).ready whole elections (v.start t) pc.symm live fault)
  case alloc =>
    have geo := Exist.Cluster.frame (ℓ := ℓ) decoded h.admits.tiles h.admits.even h.elements
    exact .inr (Iterations.Mma.allocation v geo live fault (beq_iff_eq.mp placed)).choose_spec.2.2.1
  case bar =>
    obtain ⟨b,hb,pc⟩ := List.mem_map.mp (List.contains_iff_mem.mp placed)
    exact .inr (Output.barrier v live fault hb pc.symm).choose_spec.2.2.1
  case relinquish => exact .inr (Mma.relinquishes v fault (beq_iff_eq.mp placed)).choose_spec.2.2.1
  case dealloc =>
    have pc := beq_iff_eq.mp placed
    exact .inr (Mma.releases v (zero (.inl (by omega))) live fault pc).choose_spec.2.2.1
  case tcLd =>
    obtain ⟨b,hb,pc⟩ := List.mem_map.mp (List.contains_iff_mem.mp placed)
    have range := (by decide : ∀ b ∈ Output.strips, 1130 ≤ b.1 ∧ b.1 ≤ 1852) b hb
    obtain ⟨role,entered⟩ := mine .output (by change 1084 ≤ _; omega) (by change _ ≤ 1853; omega) (by omega)
    obtain ⟨i,hi,lo,up⟩ := v.segment t role entered live (by change 1130 ≤ _; omega) (by change _ ≤ 1852; omega)
    exact .inr (Output.load v (zero (.inr (by omega))) all role hi lo up live fault hb pc.symm).choose_spec.2.2.1
  case commit x cm =>
    exact done (committed v live good clean known args (fun pc => (mine .mma (by change 810 ≤ _; omega) (by change _ ≤ 1081; omega) (by omega)).1) site)
  case cpBulk =>
    obtain ⟨free,last⟩ := Bool.and_eq_true_iff.mp placed
    obtain rfl : g = none := Option.isNone_iff_eq_none.mp free
    have last := of_decide_eq_true last
    exact done (copied v live good all sch (fun lo => mine .output (by change 1084 ≤ _; omega) (by change _ ≤ 1853; omega) (by omega))
      site known args)
  case mma =>
    obtain ⟨⟨p,a',b',i',z,e⟩,hf,pc⟩ := List.mem_map.mp (List.contains_iff_mem.mp placed)
    dsimp only at pc
    have range := (by decide : ∀ f ∈ Mma.factors, 916 ≤ f.1 ∧ f.1 ≤ 985) _ hf
    dsimp only at range
    have form := List.all_eq_true.mp Mma.sitesFormed _ hf
    simp only [Mma.formed,Bool.and_eq_true,beq_iff_eq] at form
    have here := form.1.1.1.1.1
    rw [pc,site] at here
    cases here; cases known
    have late := (zero (.inl (by omega))) t k live
    obtain ⟨op,at_,can⟩ := Mma.multiply v (late.1 (by omega) (by omega)) live good hf pc.symm (valued args (y := .reg e) (by simp))
    rw [pc,site] at at_
    cases at_
    exact done can
  all_goals exact absurd placed easy

end Lachesis.Gemm.Defined
