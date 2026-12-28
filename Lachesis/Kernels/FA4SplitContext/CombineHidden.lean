import Kernels.FA4SplitContext.CombineSharedPost

/-! # No ordinary CTA loads in the scan and prefetch prologue -/

namespace Lachesis.FA4SplitContext.Combine.Shared
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {t : S.Thread} {p a : Launched}
  {b j k m n pc : Nat} {x : Entry Location} {r : Record} {src dst : List Location}

def Hidden (x : Entry Location) : Prop :=
  ∀ ⦃m r⦄, x.shape m r → ∀ fp v, Ev.acc ⟨fp,.read .weak .ret v⟩ ∈ r.own.flatten →
    ∀ x j, addr x j ∉ fp

namespace Hidden

private theorem read (no : ∀ x i, addr x i ∉ src) : Hidden (Prepare.read pc src k) := by
  rintro _ _ ⟨_,rfl⟩ fp v hit
  simp at hit
  exact hit.1.symm ▸ no

private theorem arg {o i} : Hidden (CScan.param t a pc i o n) :=
  read (by simp [paramBytes,addr])

private theorem pair {i} : Hidden (CScan.pair t a pc i) := by
  rintro _ _ ⟨_,_,rfl⟩ fp v hit
  simp at hit
  rcases hit with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [paramBytes,addr]

private theorem source {o x} {u : Launched} : Hidden (Prepare.read pc (Combine.source c u.ℓ x o n) k) :=
  read fun _ _ => not_array

private theorem offered {v} : Hidden (Prepare.offered (S.prog.env t) pc n v) := by
  rintro _ _ ⟨_,_,_,_,rfl|⟨rfl,_⟩|⟨rfl,_⟩⟩ <;> simp [StepOut.fail,syncEvs,meetEv]

private theorem exchange {v} : Hidden (Prepare.exchange (S.prog.env t) pc v) := offered

private theorem options {v test} : Hidden (Combine.options (S.prog.env t) pc test v) := by
  rintro _ _ ⟨_,_,s⟩
  exact offered s

theorem bar : Hidden (barrier (S.prog.env t) pc) := by
  rintro _ _ ⟨_,_,_,_,rfl|⟨rfl,_⟩⟩ <;> simp [StepOut.fail,syncEvs,meetEv,barEvs]

private theorem start : Hidden CScan.start := by rintro _ _ rfl; simp
private theorem grid : Hidden CScan.grid := by rintro _ _ rfl; simp
private theorem exit : Hidden exitEvent := by rintro _ _ rfl; simp
theorem copy : Hidden (transfer pc src dst) := by rintro _ _ ⟨_,rfl⟩; simp [copiedBytes]
theorem close : Hidden (commit pc) := by rintro _ _ rfl; simp
theorem wait : Hidden (drain pc n) := by rintro _ _ rfl; simp
theorem write : Hidden (Prepare.write pc dst k) := by rintro _ _ rfl; simp
theorem store {test} : Hidden (Combine.store pc dst test) := by rintro _ _ ⟨_,_,rfl⟩; simp

open CScan

private theorem common : ∀ x ∈ prefixScan t c p a, Hidden x := by
  have fetched : ∀ x ∈ fetch c (S.prog.env t).lane 29 (CScan.word c p.ℓ (S.prog.env t).lane) c.q,
      Hidden x := by
    unfold fetch
    split <;> simp [CScan.word,source]
  simp only [prefixScan,args,CScan.first,readQ,Tile.rounds,List.forall_mem_cons,
    List.forall_mem_append,start,arg,pair,exchange,List.not_mem_nil,false_implies,implies_true,
    true_and,and_true]
  exact fetched

theorem idle : ∀ x ∈ back t c p a, Hidden x := by
  exact List.forall_mem_append.mpr ⟨common,fun _ h => (List.mem_singleton.mp h).symm ▸ exit⟩

theorem early : ∀ x ∈ Combine.early t c p a b, Hidden x := by
  have prior_ok : ∀ x ∈ CScan.prior (S.prog.env t) c b, Hidden x := by
    unfold CScan.prior
    split <;> simp [exchange]
  refine List.forall_mem_append.mpr ⟨?_,?_⟩
  · simp only [front,CScan.choices,reads,CScan.word,List.forall_mem_cons,List.forall_mem_append,
      exchange,source,grid,List.not_mem_nil,false_implies,implies_true,true_and,and_true]
    exact ⟨common,prior_ok⟩
  simp only [beginning,logs,first_groups,candidate]
  split_ifs <;> simp [copy,close,wait,write]

theorem reduction {v s log} : ∀ x ∈ series t log v s, Hidden x := by
  simp [series,peakRounds,integerRounds,sumRounds,exchange,options]

end Hidden
end Lachesis.FA4SplitContext.Combine.Shared
