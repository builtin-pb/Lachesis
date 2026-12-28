import Kernels.FA4SplitContext.CombineLocal
import Kernels.FA4SplitContext.CombinePath

/-! # Other records before the first CTA arrival

Before the arrival, shared writes other than the one log word per
thread are confined to the vector ring.
-/

namespace Lachesis.FA4SplitContext.Combine.Shared
open Front Flow Exec Prepare
open Dispatch (Record Location)
variable {S : Launches} {c : Call} {t : S.Thread} {p a : Launched}
  {b j k m n pc : Nat} {x : Entry Location} {r : Record} {src dst : List Location}

structure Cold (t : S.Thread) (r : Record) : Prop where
  short : r.own.length < 4
  own : ∀ b, Ev.acc b ∈ r.own.flatten → b.op.writes → ∀ u i, addr u i ∉ b.fp
  unit : ∀ b ∈ r.unit.flatten, b.op.writes → ∃ n, b.fp = stage t n

def Quiet (t : S.Thread) (x : Entry Location) : Prop :=
  ∀ ⦃m r⦄, x.shape m r → Cold t r

private theorem read_quiet : Quiet t (read pc src k) := by
  rintro _ _ ⟨_,rfl⟩
  exact ⟨(by simp [StepOut.fail,syncEvs,copiedBytes]),by simp [Op.writes],by simp⟩

private theorem pair_quiet : Quiet t (twins pc src dst k n) := by
  rintro _ _ ⟨_,_,rfl⟩
  refine ⟨(by simp [StepOut.fail,syncEvs,copiedBytes]),?_,by simp⟩
  intro b mem
  simp at mem
  rcases mem with rfl|rfl <;> simp [Op.writes]

theorem offered_quiet {v} : Quiet t (offered (S.prog.env t) pc n v) := by
  rintro _ _ ⟨_,_,_,_,h⟩
  rcases h with rfl|⟨rfl,_⟩|⟨rfl,_⟩ <;>
    refine ⟨(by simp [StepOut.fail,syncEvs,copiedBytes]),?_,by simp [StepOut.fail]⟩
  all_goals
    intro b mem
    simp [StepOut.fail,syncEvs,meetEv] at mem <;>
      cases mem <;> subst_vars <;> simp [Op.writes,addr,History.meet]

theorem exchange_quiet {v} : Quiet t (exchange (S.prog.env t) pc v) := offered_quiet

theorem options_quiet {v test} : Quiet t (options (S.prog.env t) pc test v) := by
  rintro _ _ ⟨_,_,s⟩
  exact offered_quiet s

open CScan
private theorem start_quiet : Quiet t start := by
  rintro _ _ rfl
  exact ⟨(by simp [StepOut.fail,syncEvs,copiedBytes]),by simp,by simp⟩

private theorem grid_quiet : Quiet t CScan.grid := by
  rintro _ _ rfl
  exact ⟨(by simp [StepOut.fail,syncEvs,copiedBytes]),by simp,by simp⟩

private theorem exit_quiet : Quiet t exitEvent := by
  rintro _ _ rfl
  exact ⟨(by simp [StepOut.fail,syncEvs,copiedBytes]),by simp,by simp⟩

private theorem common_quiet : ∀ x ∈ prefixScan t c p a, Quiet t x := by
  have fetch_quiet : ∀ x ∈ fetch c (S.prog.env t).lane 29 (CScan.word c p.ℓ (S.prog.env t).lane) c.q,
      Quiet t x := by
    unfold fetch
    split <;> simp [read_quiet]
  simp only [prefixScan,args,param,CScan.pair,CScan.first,readQ,Tile.rounds,List.forall_mem_cons,
    List.forall_mem_append,start_quiet,read_quiet,pair_quiet,exchange_quiet,fetch_quiet,
    List.not_mem_nil,false_implies,implies_true,true_and,and_true]
  exact fetch_quiet

theorem front_quiet : ∀ x ∈ front t c p a b, Quiet t x := by
  have prior_quiet : ∀ x ∈ prior (S.prog.env t) c b, Quiet t x := by
    unfold prior
    split <;> simp [exchange_quiet]
  simp only [front,CScan.choices,reads,List.forall_mem_cons,List.forall_mem_append,common_quiet,
    prior_quiet,exchange_quiet,read_quiet,grid_quiet,List.not_mem_nil,
    false_implies,implies_true,true_and,and_true]
  exact ⟨common_quiet,prior_quiet⟩

theorem back_quiet : ∀ x ∈ back t c p a, Quiet t x := by
  simp only [back,List.forall_mem_cons,List.forall_mem_append,common_quiet,
    exit_quiet,List.not_mem_nil,false_implies,implies_true,true_and,and_true]
  exact common_quiet

private theorem copy_quiet : Quiet t (transfer pc src (stage t k)) := by
  rintro _ _ ⟨_,rfl⟩
  refine ⟨(by simp [StepOut.fail,syncEvs,copiedBytes]),by simp [copiedBytes],?_⟩
  intro b mem wr
  simp [copiedBytes] at mem
  rcases mem with rfl|rfl
  · cases wr
  exact ⟨k,rfl⟩

private theorem commit_quiet : Quiet t (commit pc) := by
  rintro _ _ rfl
  exact ⟨(by simp [StepOut.fail,syncEvs,copiedBytes]),by simp,by simp⟩

private theorem drain_quiet : Quiet t (drain pc k) := by
  rintro _ _ rfl
  exact ⟨(by simp [StepOut.fail,syncEvs,copiedBytes]),by simp,by simp⟩

theorem prefetch_quiet (src : Nat → List Location) (d : Nat) :
    ∀ x ∈ commit 185 :: first_groups d src (stage t), Quiet t x := by
  simp only [first_groups,candidate]
  split_ifs <;> simp [copy_quiet,commit_quiet,drain_quiet]

end Lachesis.FA4SplitContext.Combine.Shared
