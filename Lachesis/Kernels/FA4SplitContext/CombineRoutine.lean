import Kernels.FA4SplitContext.CombineRun
import Kernels.FA4SplitContext.CombineBetween

/-! # Instructions other than the final two global stores -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i k b off n pc : Nat}
  {es : List (Entry Location)} {x : Entry Location}

inductive Routine (t : S.Thread) (c : Call) (p a : Launched) : Entry Location → Prop where
  | start : Routine t c p a CScan.start
  | grid : Routine t c p a CScan.grid
  | finish : Routine t c p a exitEvent
  | param {pc j o n : Nat} (decl : combine.program.params[j]? = some (argVar combine.program j)) :
      Routine t c p a (CScan.param t a pc j o n)
  | pair {pc j : Nat} (decl : combine.program.params[j]? = some (argVar combine.program j)) :
      Routine t c p a (CScan.pair t a pc j)
  | query {pc j : Nat} (le : j ≤ c.batch) :
      Routine t c p a (read pc (CScan.word c p.ℓ j) (c.q j))
  | count {b : Nat} (hb : b < c.batch) :
      Routine t c p a (read 148 (source c p.ℓ .counts (4*b) 4) (c.count b))
  | shfl {pc : Nat} {v} : Routine t c p a (exchange (S.prog.env t) pc v)
  | varied {pc : Nat} {test v} : Routine t c p a (options (S.prog.env t) pc test v)
  | sync {pc : Nat} (valid : pc = 243 ∨ pc = 323) : Routine t c p a (barrier (S.prog.env t) pc)
  | fetch {pc : Nat} {src dst} : Routine t c p a (transfer pc src dst)
  | close {pc : Nat} : Routine t c p a (commit pc)
  | wait {pc k : Nat} : Routine t c p a (drain pc k)
  | single {pc off v : Nat} : Routine t c p a (read pc (localBytes t off 4) v)
  | double {pc off v w : Nat} : Routine t c p a
      (twins pc (localBytes t off 8) (localBytes t (off+8) 8) v w)
  | scalar {pc off v : Nat} : Routine t c p a (write pc (localBytes t off 4) v)
  | result {pc off : Nat} {test} : Routine t c p a (store pc (localBytes t off 4) test)

namespace Routine
open CScan

theorem args_ok : ∀ x ∈ args t a, Routine t c p a x := by
  simp only [args,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  repeat' first | apply And.intro | exact .param rfl | exact .pair rfl

theorem common : ∀ x ∈ prefixScan t c p a, Routine t c p a x := by
  have fetched : ∀ x ∈ Prepare.fetch c (S.prog.env t).lane 29
      (CScan.word c p.ℓ (S.prog.env t).lane) c.q, Routine t c p a x := by
    unfold Prepare.fetch
    split
    · rintro _ h; cases List.mem_singleton.mp h; exact .query (by assumption)
    simp
  simp only [prefixScan,CScan.first,readQ,Tile.rounds,List.forall_mem_cons,
    List.forall_mem_append,List.not_mem_nil,false_implies,implies_true,shfl,start,true_and,and_true]
  exact ⟨args_ok,fetched⟩

theorem front_ok (hb : b < c.batch) : ∀ x ∈ front t c p a b, Routine t c p a x := by
  have before : ∀ x ∈ CScan.prior (S.prog.env t) c b, Routine t c p a x := by
    unfold CScan.prior
    split <;> simp [shfl]
  simp only [front,CScan.choices,reads,List.forall_mem_cons,List.forall_mem_append,
    shfl,grid,List.not_mem_nil,false_implies,implies_true,true_and,and_true]
  exact ⟨common,before,.count hb,.query hb.le,.query hb⟩

theorem back_ok : ∀ x ∈ back t c p a, Routine t c p a x := by
  exact List.forall_mem_append.mpr ⟨common,fun _ h => (List.mem_singleton.mp h).symm ▸ finish⟩

theorem early_ok (hb : b < c.batch) : ∀ x ∈ early t c p a b, Routine t c p a x := by
  refine List.forall_mem_append.mpr ⟨front_ok hb,?_⟩
  simp only [beginning,logs,first_groups,candidate]
  split_ifs <;> simp [fetch,close,wait,scalar]

theorem series_ok {v s log} : ∀ x ∈ series t log v s, Routine t c p a x := by
  simp [series,peakRounds,integerRounds,sumRounds,shfl,varied]

end Routine
end Lachesis.FA4SplitContext.Combine
