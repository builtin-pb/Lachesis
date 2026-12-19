import Proofs.Router.Decisions
import Proofs.Router.Best
import Proofs.Router.Padding

/-!
# What each token produces

The premises for numerical ranking refer to the words actually
published in this CTA. The output and the butterfly weight formula
are unconditional, including for padding winners.
-/

namespace Lachesis.Router

open Front

/-- The two scores per expert, eight rounded sums, winning groups,
expert list and weights of a single token. The three score arrays are
witnessed by the lane stores in the execution. The output arrays are
observed at the end of coherence, byte for byte. -/
structure Result (ℓ : KLaunch) (runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc))
    {E : Type} (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)
    (c : Fin ℓ.nctas) (sigmoid score sums : Nat → Nat) (groups ids : List Nat)
    (weights : Fin 32 → Nat) : Prop where
  inputs : ∀ i < 256, ExpertScore ℓ runs c i (sigmoid i) (score i)
  sums_written : ∀ g < 8, PublishedWord (ℓ := ℓ) runs c (512+g) (sums g)
  pairs : ∀ g < 8, Key.PairRounds score g (pairSteps (wire (ℓ := ℓ) runs c g)) ∧
    GroupSum (wire (ℓ := ℓ) runs c g) (sums g)
  shortlist : Key.GroupRounds sums (groupSteps (wire (ℓ := ℓ) runs c 0))
  experts : Key.ExpertRounds score groups (expertSteps (wire (ℓ := ℓ) runs c 0))
  groups_chosen : groups = Key.indices (groupSteps (wire (ℓ := ℓ) runs c 0))
  ids_chosen : ids = Key.indices (expertSteps (wire (ℓ := ℓ) runs c 0))
  group_bounds : groups.length = 4 ∧ ∀ i ∈ groups, i ≤ 8
  expert_groups : ids.length = 8 ∧ ∀ i ∈ ids, i/32 ∈ groups
  /-- The only out-of-range case is eight copies of 256. It occurs
  exactly when all eight group sums have negative NaN bit patterns. -/
  padding : ((∃ g < 8, sums g ≤ 0xff800000) ∧ (∀ i ∈ groups, i < 8) ∧
      ∀ i ∈ ids, i < 256) ∨
    ((∀ g < 8, 0xff800000 < sums g) ∧ groups = List.replicate 4 8 ∧
      ids = List.replicate 8 256)
  outputs : Outputs ℓ G c ids weights
  calculation : WarpWeights ℓ (picked (fun i => if i < 256 then sigmoid i else score (i-256)) ids)
    weights
  ranking : Key.FiniteScores 256 score → Key.FiniteScores 8 sums →
    Ranked ℓ sigmoid score sums groups ids weights

variable {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {c : Fin ℓ.nctas}

theorem Token.result (b : Token (ℓ := ℓ) d runs G c) :
    ∃ t gs ids w, Result ℓ runs G c b.sigmoid b.score t gs ids w := by
  choose! t ht using fun (g : Nat) (hg : g < 8) => b.sum hg
  have hgs := b.groupRounds (t := t) (fun g hg => (ht g hg).2)
  have hids := b.expertRounds
  obtain ⟨l₄,h₄,l₈,h₈⟩ := Key.ranges hgs hids
  obtain ⟨w,hout,hw⟩ := b.outputs
  have hp (g : Nat) (hg : g < 8) := And.intro (b.pairRounds hg) (ht g hg).1
  refine ⟨t,_,_,w,(fun _ hi => b.scores hi),(fun g hg => (ht g hg).2),hp,hgs,hids,
    rfl,rfl,⟨l₄,h₄⟩,⟨l₈,h₈⟩,Key.padding hgs hids (fun g hg => (ht g hg).2.1),hout,hw,?_⟩
  exact ranked (pairs := fun g => pairSteps (wire (ℓ := ℓ) runs c g))
    hp hgs hids hw

/-- At the boundary between the main kernel and the permutation
pipeline all histogram and offset words, including the appended
experts' words, are zero (deepseek:165–175). -/
theorem cleared (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (done : (ℓ.prog d).Complete runs) (hr : (ℓ.prog d).Runs runs)
    (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted)
    (hp : ptr ℓ .counts ≠ 0) (i : Nat) (hi : i < elements ℓ .counts) :
    FinalValue ℓ G .counts 4 (4*i) 0 := by
  let stride := 256*ℓ.grid.1
  let r := i%stride
  have hgrid := hc.admits.x_pos.1
  have hrem : r < 256*ℓ.grid.1 := Nat.mod_lt _ (by unfold stride; omega)
  let c : Fin ℓ.nctas := ⟨r/256,by rw [hc.nctas]; omega⟩
  obtain ⟨b⟩ := collect hd hc hr he ha done c
  let tid := r%256
  have htid : tid < 256 := Nat.mod_lt _ (by decide)
  have index : Count.word (b.lane tid) (i/stride) = i := by
    rw [Count.word,b.cta,b.tid _ htid]
    change 256*(r/256)+r%256+i/stride*stride = i
    rw [Nat.div_add_mod,Nat.mul_comm (i/stride),Nat.add_comm]
    exact Nat.div_add_mod i stride
  have hz := (thread hc (b.lane tid)).2.1 hp (i/stride) (by rwa [index])
  rw [index] at hz
  exact hz.final hr he ha b.trace (b.tape tid)

/-- Every complete admitted execution gives the result for each token. -/
theorem functional (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (done : (ℓ.prog d).Complete runs) (hr : (ℓ.prog d).Runs runs)
    (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted) (c : Fin ℓ.nctas) :
    ∃ v s t gs ids w, Result ℓ runs G c v s t gs ids w := by
  obtain ⟨b⟩ := collect hd hc hr he ha done c
  exact ⟨b.sigmoid,b.score,b.result⟩

#print axioms cleared
#print axioms functional

end Lachesis.Router
