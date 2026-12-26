import Proofs.Kit.Ordinary
import Kernels.GemmFp4.Track
import Proofs.Kit.Launch
import Proofs.Kit.Admits

/-! # A launch of the host

What the contract gives, clause by clause, and with it every thread's role, numbers and first state. -/
namespace Lachesis.GemmFp4
open Front Static
open Flow (Term Valuation State)

abbrev Thread (ℓ : KLaunch) := Fin ℓ.nctas × Fin ℓ.nthreads
variable {ℓ : KLaunch}

/-- A thread's CTA in its pair, its cluster and its role; `win`: its lane is the one its warp's elections pick. -/
def rank (t : Thread ℓ) : Nat := t.1.val % 2
def pair (t : Thread ℓ) : Nat := t.1.val / 2
def kind (t : Thread ℓ) : Nat := if t.2.val / 32 = 4 ∨ t.2.val / 32 = 5 then t.2.val / 32 else if t.2.val / 32 = 0 then 0 else 1
def role (t : Thread ℓ) (win : Bool) : Role := ⟨rank t,kind t,win⟩

namespace Contract
variable (h : Contract ℓ text.program)
include h

theorem threads : ℓ.nthreads = 192 := by rw [KLaunch.nthreads,h.block]; rfl

theorem grid_eq : ℓ.grid = (2,1,crowd ℓ) := by obtain ⟨m,_,g⟩ := h.grid; rw [crowd,g]

theorem ctas : ℓ.nctas = 2 * crowd ℓ := by rw [KLaunch.nctas,h.grid_eq]; simp [PTX.vol]

theorem crowd_le : crowd ℓ ≤ count ℓ := by
  obtain ⟨m,_,g⟩ := h.grid; rw [crowd,g]; exact min_le_left _ _

omit h in
theorem crowd_small (ha : ℓ.Admits text.program) : crowd ℓ < 2^17 := by have := ha.grid.2.2; unfold crowd; omega

set_option maxRecDepth 8000 in
theorem small : K ℓ < 2^31 ∧ N ℓ < 2^31 ∧ count ℓ < 2^24 := by
  obtain ⟨m0,m1,n0,n8,k0,_⟩ := h.sizes
  obtain ⟨a,_,c⟩ := h.fits
  unfold memory at a c
  have k : 513 * (K ℓ / 2) ≤ 275040 * 2^20 := (Nat.mul_le_mul_right _ m0).trans a
  have n : 513 * N ℓ ≤ M ℓ * N ℓ := Nat.mul_le_mul_right _ m0
  have mn : M ℓ * N ℓ ≤ 137520 * 2^20 := by rw [Nat.mul_assoc] at c; omega
  refine ⟨by omega,by omega,?_⟩
  unfold count high wide tiles
  by_cases one : N ℓ ≤ 256
  · simp only [show (N ℓ + 256 - 1) / 256 = 1 by omega,Nat.mul_one]; omega
  have a' : (M ℓ + 256 - 1) / 256 * 256 ≤ 2 * M ℓ := by omega
  have b' : (N ℓ + 256 - 1) / 256 * 256 ≤ 2 * N ℓ := by omega
  have := Nat.mul_le_mul a' b'
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 2] at this
  omega

theorem pair_lt (t : Thread ℓ) : pair t < crowd ℓ := by
  have := t.1.isLt; have := h.ctas; unfold pair; omega

omit h in
theorem kind_role (t : Thread ℓ) (win : Bool) : (role t win).Ok := by
  refine ⟨Nat.mod_lt _ (by decide),?_⟩
  simp only [role,kind,List.mem_cons,List.not_mem_nil,or_false]
  split_ifs <;> omega

theorem ranges (ha : ℓ.Admits text.program) (t : Thread ℓ) (win : Bool) : Ranges ℓ (role t win) t.2.val (pair t) where
  hK := ⟨h.sizes.2.2.2.2.1,h.small.1⟩
  hM := ⟨h.sizes.1,h.sizes.2.1⟩
  hN := ⟨h.sizes.2.2.1,h.small.2.1⟩
  few := h.small.2.2
  crowds := crowd_small ha
  place := ⟨h.pair_lt t,(h.pair_lt t).trans_le h.crowd_le⟩
  thread := by have := t.2.isLt; have := h.threads; omega
  role := kind_role t win
  own := by
    have := t.2.isLt; have := h.threads
    simp only [role,kind]
    split_ifs <;> first | omega | simp_all

theorem rank_eq (t : Thread ℓ) : ℓ.clusters.rank t.1 = rank t := by
  simp [Clusters.rank,Clusters.place,h.grid_eq,h.cluster,rank,pos,linearIndex]
  omega

theorem window (t : Thread ℓ) : ((ℓ.prog text.program).env t).window = rank t * PTX.ctaSharedWindow :=
  congrArg (· * PTX.ctaSharedWindow) (h.rank_eq t)

omit h in
set_option maxRecDepth 100000 in
theorem sregs : text.program.sregs = [.tid .x,.ctaid .x,.clusterCtarank,.ctaid .z,.clusterNctarank,.nctaid .y,.nctaid .x,.nctaid .z] := by
  by_reduction

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
/-- A thread starts with the numbers of its role. -/
theorem start (t : Thread ℓ) (win : Bool) :
    Cut.On ⟨0,(role t win).start⟩ (rho ℓ (role t win).rank (role t win).w t.2.val (pair t) 0 0) ((ℓ.prog text.program).env t).start := by
  refine ⟨rfl,FitsFields.holds ?_⟩
  have reg (d : Nat) : ((ℓ.prog text.program).env t).start.regs d = (text.program.sregs[d]?).map
      (sregOf ℓ.clusters ℓ.block ℓ.gridid t.1 ((ℓ.prog text.program).env t)) := rfl
  have tid : t.2.val < 192 := by have := t.2.isLt; have := h.threads; omega
  intro d v m
  simp only [Role.start,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at m
  rw [reg,sregs]
  rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    refine ⟨_,rfl,Flow.fits_term.mpr ?_⟩
  · change _ = (pos ℓ.block t.2.val).1
    simp [h.block,pos,Term.eval,rho,Nat.mod_eq_of_lt tid]
  · change _ = (pos ℓ.grid t.1.val).1
    simp [h.grid_eq,pos,Term.eval,role,rank]
  · exact (h.rank_eq t).symm
  · change _ = (pos ℓ.grid t.1.val).2.2
    simp [h.grid_eq,pos,Term.eval,rho,pair]
  · change _ = PTX.vol ℓ.cluster
    rw [h.cluster]; rfl
  · change _ = ℓ.grid.2.1
    rw [h.grid_eq]; rfl
  · change _ = ℓ.grid.1
    rw [h.grid_eq]; rfl
  · rfl

end Contract
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

open Static

/-- The list of lines for a thread and one fixed election result. -/
noncomputable def tape (t : Thread ℓ) (win : Bool) : List Slot :=
  ((role t win).nest ℓ t.2.val (pair t)).tape

/-- Until the first incorrect reply, each reached line is the one in the symbolic run. -/
theorem follows (h : Contract ℓ text.program) (ha : ℓ.Admits text.program) (t : Thread ℓ) (win : Bool)
    {rs : List (StepOut Loc)} (x : Flow.Tape ((ℓ.prog text.program).env t) rs) :
    Follows x 0 (tape t win) fun s => s.pc = text.program.body.length :=
  (h.ranges ha t win).follows x rfl (h.window t).symm (by rw [x.start]; exact h.start t win)

def Answer {e : Env Nat Loc} {rs : List (StepOut Loc)} (x : Flow.Tape e rs) (n : Nat) (c : Slot) : Prop :=
  ∀ i, c.op.bind (made · c.ρ (x.st n)) = some i →
      (∃ r z, Flow.Took e (x.st n) i r z) ∧
      ∀ r, rs[n]? = some r → r.fails = false ∧
        Static.Results c.ρ (x.st n) (x.st (n+1)) i.dsts (replies i.dsts c.reply)

/-- On a prefix of an issued history, each reached call has a step. If taken, it succeeds
and leaves the promised values. This includes the call just past the prefix. -/
def Answers (start : Nat) (t : Thread ℓ) (win : Bool) {rs : List (StepOut Loc)} (x : Flow.Tape ((ℓ.prog text.program).env t) rs) : Prop :=
  ∀ n, start ≤ n → n ≤ rs.length → ∀ c, (tape t win)[n]? = some c →
    (∀ m < n, ∀ a, (tape t win)[m]? = some a → a.Good x m) →
    c.At ((ℓ.prog text.program).env t) (x.st n) →
    Answer x n c

private theorem at_slot {e : Env Nat Loc} {rs : List (StepOut Loc)} {x : Flow.Tape e rs}
    {c : Slot} {n : Nat} (at_ : c.At e (x.st n))
    (reply : Answer x n c) :
    (∃ r z, Valid e (x.st n) r z) ∧ (n < rs.length → c.Good x n) := by
  have h := at_.2
  cases op : c.op with
  | none =>
    simp only [op] at h
    refine ⟨h.1,fun hn => ?_⟩
    have read := List.getElem?_eq_getElem hn
    exact ⟨_,read,x.step read,by rw [h.2 _ _ (x.step read)]; rfl,by simp [op]⟩
  | some j =>
    simp only [op] at h
    obtain ⟨_,i,_,made_i,equiv⟩ := h
    have eq : c.op.bind (made · c.ρ (x.st n)) = some i := by rw [op]; exact made_i
    obtain ⟨⟨r,z,took⟩,res⟩ := reply i eq
    refine ⟨⟨r,z,(equiv _ _).2 took⟩,fun hn => ?_⟩
    have read := List.getElem?_eq_getElem hn
    refine ⟨_,read,x.step read,(res _ read).1,fun k hk => ?_⟩
    rw [Option.some.inj (hk.symm.trans eq)]
    exact (res _ read).2

theorem slot_steps (h : Contract ℓ text.program) (ha : ℓ.Admits text.program) (t : Thread ℓ) (win : Bool)
    {rs : List (StepOut Loc)} (x : Flow.Tape ((ℓ.prog text.program).env t) rs) (answer : Answers 0 t win x) :
    ∀ m ≤ rs.length, ∀ a : Slot, (tape t win)[m]? = some a →
      (∃ r z, Valid ((ℓ.prog text.program).env t) (x.st m) r z) ∧ (m < rs.length → a.Good x m) := by
  have path := follows h ha t win x
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm a hit
    have prev := fun i (hi : i < m) b hb => (ih i hi (hi.le.trans hm) b hb).2 (hi.trans_le hm)
    have at_ := path.1 m a hit (fun i hi b hb => by rw [Nat.zero_add]; exact prev i hi b hb)
    rw [Nat.zero_add] at at_
    exact at_slot at_ (answer m (Nat.zero_le _) hm a hit prev at_)

/-- These same call checks rule out both a failed record and a stuck end, even when
the issued history continues beyond the prefix. -/
theorem thread_checked (h : Contract ℓ text.program) (ha : ℓ.Admits text.program) (t : Thread ℓ) (win : Bool)
    {rs : List (StepOut Loc)} (x : Flow.Tape ((ℓ.prog text.program).env t) rs) (answer : Answers 0 t win x) :
    rs.length ≤ (tape t win).length ∧ ¬Prog.Halt ((ℓ.prog text.program).env t) rs (x.st rs.length) := by
  have path := follows h ha t win x
  have step := slot_steps h ha t win x answer
  have done (le : (tape t win).length ≤ rs.length) :
      Exited ((ℓ.prog text.program).env t) (x.st (tape t win).length) := by
    have last := path.2 fun m a hit => by
      rw [Nat.zero_add]
      have hm := (List.getElem?_eq_some_iff.mp hit).1.trans_le le
      exact (step m hm.le a hit).2 hm
    rw [Nat.zero_add] at last
    exact List.getElem?_eq_none (show text.program.body.length ≤ _ from last.ge)
  have bound : rs.length ≤ (tape t win).length := by
    by_contra! lt
    have v := x.step (List.getElem?_eq_getElem lt)
    have past := done lt.le
    unfold Exited at past
    rw [Valid,past] at v
    exact v
  refine ⟨bound,?_⟩
  rintro (stuck | ⟨r,mem,fail⟩)
  · rcases bound.eq_or_lt with eq|lt
    · apply stuck.1
      exact eq.symm ▸ done eq.ge
    obtain ⟨r,z,v⟩ := (step _ le_rfl _ (List.getElem?_eq_getElem lt)).1
    exact stuck.2 r z v
  · obtain ⟨m,read⟩ := List.mem_iff_getElem?.mp mem
    have hm := (List.getElem?_eq_some_iff.mp read).1
    obtain ⟨r',read',_,ok,_⟩ := (step m hm.le _ (List.getElem?_eq_getElem (hm.trans_le bound))).2 hm
    obtain rfl := Option.some.inj (read.symm.trans read')
    simp [ok] at fail

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.thread_checked
