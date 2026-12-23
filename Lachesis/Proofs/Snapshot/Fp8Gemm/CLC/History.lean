import Proofs.Kit.Barriers.Dispatch.Stream
import Proofs.Kit.Barriers.Dispatch.Traversal
import Proofs.Snapshot.Fp8Gemm.CLC.Prior

/-! # The common cluster response sequence, including stalled prefixes -/
namespace Lachesis.Gemm.CLC
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {r : Fin 4} {l : Fin 32}
  {x : Actor} {i j : Nat}
variable {h : Host ℓ program a b c} (v : View h runs G) (u : Fin ℓ.nctas)
  {e : E} {w : Key}
local notation "B" => fun x => v.book (place h u x)
local notation "S" => fun l => place h u (manager l)
open Flow.Barriers.Mailbox

def answered (i value : Nat) := offered v u i value ∧ ∃ r e, deposits v u r i e

theorem read_answer (sch : (ℓ.prog program).Scheduled runs)
    (p : reading v u x i e) : answered v u i ((B x).raw i) := by
  refine ⟨seen v u sch p,?_⟩
  rw [← turn_index i] at p ⊢
  obtain ⟨d,post,_⟩ := source v u p
  exact ⟨_,d,post⟩

/-- Successful requests are real. A failure can stand in for a
request that has yet to issue. -/
structure Responses (stream : Stream) : Prop where
  cap : stream.extra ≤ ℓ.nctas
  active : ∀ i, i < stream.extra → answered v u i (stream.payload i)
  correct : ∀ {i raw}, answered v u i raw → i ≤ stream.extra ∧ stream.payload i = raw

theorem count {stream : Stream} (sch : (ℓ.prog program).Scheduled runs)
    (active : ∀ i, i < stream.extra → answered v u i (stream.payload i)) :
    stream.extra ≤ ℓ.nctas := by
  let seat : Nat ↪ Thread ℓ × Nat :=
    ⟨fun i => (S 0, begin v u 0 i+26),
      fun i j eq => (pos_inc _ _).injective (Nat.add_right_cancel (Prod.mk.inj eq).2)⟩
  have possible (r c : Nat) (yes : (ℓ.prog program).answer r = some (some c)) :
      c ∈ Finset.range ℓ.nctas := by
    obtain ⟨coord,rfl⟩ := answer_inside (K := ℓ.clusters) yes
    exact Finset.mem_range.mpr coord.linear.1
  rw [← Finset.card_range stream.extra,← Finset.card_map seat]
  conv_rhs => rw [← Finset.card_range ℓ.nctas]
  apply sch.cancels_card possible
  intro pair live
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp live
  have ok := Finset.mem_range.mp hi
  have msg := (active i ok).1
  obtain ⟨c,yes⟩ := Option.isSome_iff_exists.mp (sch.1 _ _ _ _ msg)
  cases c with
  | none => exact False.elim (no_cancel (K := ℓ.clusters) ((stream.more i).mpr ok) yes)
  | some c => exact ⟨c,stream.payload i,0,msg,yes⟩

theorem responses (sch : (ℓ.prog program).Scheduled runs) :
    ∃ stream, Responses v u stream := by
  have stop (raw) : ¬ answered v u ((B (manager 0)).last+1) raw :=
    fun ⟨_,_,_,h⟩ => Nat.not_succ_le_self _ h.1
  have earlier {i j w} (more : answered v u j w) (lt : i < j) :
      ∃ raw, answered v u i raw ∧ raw.testBit clcSuccess := by
    obtain ⟨_,_,_,data⟩ := more
    obtain ⟨_,read,_,ok⟩ := earlier_success v u sch data lt
    exact ⟨_,read_answer v u sch read,ok⟩
  obtain ⟨stream,_,active,correct⟩ := Stream.recover (answered v u) _
    (fun a b => unambiguous v u a.1 b.1) earlier stop
  exact ⟨stream,count v u sch active,active,correct⟩

end Lachesis.Gemm.CLC
