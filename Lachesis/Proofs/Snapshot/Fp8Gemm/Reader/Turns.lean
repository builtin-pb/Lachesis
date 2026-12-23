import Proofs.Snapshot.Fp8Gemm.Reader.Move
import Proofs.Snapshot.Fp8Gemm.Reader.Consume
import Proofs.Snapshot.Shared.Project.Visits

/-! # The exact ordered response visits of a worker -/
namespace Lachesis.Gemm.Reader

open Project Flow Front Scheduler

variable {ℓ : KLaunch} {u t a b c i j n raw : Nat} {rs : List (StepOut Loc)}
  (d : Client) (h : Host ℓ program a b c)
  (x : Trace (ℓ.env program u t) rs) (start : x.st 0 = (ℓ.env program u t).start)

local notation "S" => sites d
local notation "E" => ℓ.env program u t
local notation "R" => ℓ.clusters.rank u

noncomputable def answer (p : Nat) := if p ≤ rs.length then x.answer (p+8) (S).raw else 0
noncomputable def keep (p : Nat) := (answer d x p).testBit 64

def Good (m k : Nat) :=
  k ≤ rs.length → Entry (S).header (cursor S m) (x.st k)

def Done (k : Nat) := k ≤ rs.length → (x.st k).pc = (S).branch+1

structure Turn (m i p j : Nat) : Prop where
  active : Good d x m i
  prior : x.Passage i p (S).header (S).probe
  whereAt : ∀ k, p ≤ k → k < p+23 → k ≤ rs.length → (x.st k).pc = (S).probe+(k-p)
  events : x.Replay p (readAt S E R m (answer d x p))
  later : ∃ q, j = q+1 ∧ x.Passage (p+23) q ((S).probe+23) (S).branch

include h start in
theorem next (inv : Good d x n i) : ∃ p j, i ≤ p ∧ p < j ∧ Turn d x n i p j ∧
    if keep d x p then Good d x (n+1) j else Done d x j := by
  obtain ⟨p,pre,first⟩ := seek d x start inv
  have pass := checked d
  simp only [checks,Bool.and_eq_true] at pass
  have straight := pass.1.1.1.1.2
  obtain ⟨_,whereAt⟩ := x.stretch start (fun le => (first le).1) straight
  have block : x.Replay p (readAt S E R n (answer d x p)) ∧ (p+23 ≤ rs.length →
      Entry ((S).probe+23) (sampled S n (keep d x p)) (x.st (p+23))) := by
    rcases le_or_gt p rs.length with le | lt
    · exact consume d h x (first le) (ite_eq_left le)
    exact ⟨Trace.Replay.vacuous x lt,by intro; omega⟩
  obtain ⟨q,post,branch⟩ := resume d x start block.2
  refine ⟨p,q+1,pre.le,by have := post.le; omega,
    ⟨inv,pre,whereAt,block.1,q,rfl,post⟩,?_⟩
  unfold Good Done
  split <;> intro live <;> simpa only [*,Bool.false_eq_true,↓reduceIte] using branch live

structure Session (p n : Nat) (head site : Nat → Nat) : Prop where
  entry : (x.st p).pc = (S).first
  reached : p ≤ rs.length
  setup : x.Passage p (head 0) (S).first (S).header
  visits : Visits (head 0) n head site (keep d x) (Turn d x) (Done d x)

include h start in
theorem session (pc : (x.st i).pc = (S).first) (le : i ≤ rs.length) :
    ∃ n head site, Session d x i n head site := by
  obtain ⟨j,setup,good⟩ := enter d x start (i := i) fun _ => pc
  have finite (p : Nat) (more : keep d x p) : p < rs.length+1 := by
    by_contra! bad
    unfold keep answer at more
    rw [ite_eq_right (show ¬p ≤ rs.length by omega)] at more
    contradiction
  obtain ⟨n,head,site,all⟩ := recover (Good := Good d x) (base := j) good finite
    (fun _ _ => next d h x start)
  rw [← all.first] at setup
  exact ⟨n,head,site,pc,le,setup,all.first.symm ▸ all⟩

end Lachesis.Gemm.Reader
