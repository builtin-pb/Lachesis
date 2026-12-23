import Proofs.Snapshot.Fp8Gemm.CLC.Events
import Proofs.Snapshot.Fp8Gemm.CLC.Operand

/-! # The two directions of the credit dependency -/
namespace Lachesis.Gemm.CLC
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {r : Fin 4} {l : Fin 32}
  {x y : Actor} {n i k : Nat}
variable {h : Host ℓ program a b c} (v : View h runs G) (u : Fin ℓ.nctas)
  {e f q : E} {s : Fin 2} {w : Key} {z : Member}
local notation "T" => place h u
local notation "B" => fun x => v.book (place h u x)
local notation "S" => fun l => place h u (manager l)

/-- Each credit post follows the same reader's own full wait. -/
theorem returned_after (p : returnAt v u x (turn s n) e) :
    ∃ q, consume v u x (turn s n) q ∧ G.Before q e := by
  have lt : (B x).wake (turn s n) < (B x).ack (turn s n) := by
    unfold Journal.ack Journal.release; omega
  obtain ⟨q,hq,hb⟩ := (credit_pays v u p).after lt (reader_wait v u p.1 p.2.1)
  exact ⟨q,⟨p.1,p.2.1,hq⟩,hb⟩

theorem reclaimed {off m : Nat} {b : Int} {ls : List Loc} (pays : Pays v u e (S l) (begin v u l (turn s n)+off) ls m b)
    (after : 15 < off) (enabled : turn s n ≤ (B (manager l)).last) :
    ∃ q, reclaim v u l (turn s n) q ∧ G.Before q e := by
  have le : turn s n ≤ (B (manager l)).last+2 := by omega
  have lt : checkAt v u l (turn s n) < begin v u l (turn s n)+off := by
    simp only [checkAt,ite_eq_left enabled]
    omega
  obtain ⟨q,hq,hb⟩ := pays.after lt (credit_wait v u le)
  exact ⟨q,⟨le,hq⟩,hb⟩

theorem armed_after (p : prepare v u r (turn s n) e) :
    ∃ q, reclaim v u (armer r) (turn s n) q ∧ G.Before q e :=
  reclaimed v u (.own (local_to h u _) p.2 (armed_event v u p).choose_spec) (by decide) p.1

theorem completed_after (p : notify v u r (turn s n) e) :
    ∃ q, reclaim v u 0 (turn s n) q ∧ G.Before q e := by
  obtain ⟨f,raw,b,atF,hf,he⟩ := reply_event v u p
  exact reclaimed v u (.unit (local_to h u _) p.2 atF hf he (.inl (by rw [Exec.tcgen05,hf]; rfl))) (by decide) p.1

/-- A refill forces the last read of every reader, including readers in
other CTAs. Use a reader from this destination for the reuse proof. -/
theorem through_reader (p : (ledger v u).Post (.full r,s) (n+1) z e) (hx : x ∈ readers) :
    (ledger v u).Pull G (consume v u x (turn s n)) e := by
  refine .via (u := (.returns,s)) (k := n) (i := .reader x) ?_ ((recipient _).mpr hx) ?_
  · cases z with
    | arm =>
      obtain ⟨q,hq,b⟩ := armed_after v u (r := r) (s := s) (n := n+1) p.2
      exact .direct (reuse v u hq) b
    | completion =>
      obtain ⟨q,hq,b⟩ := completed_after v u (r := r) (s := s) (n := n+1) p.2
      exact .direct (reuse v u hq) b
    | reader => exact False.elim p.2
  intro y post
  obtain ⟨q,hq,b⟩ := returned_after v u (x := x) (s := s) (n := n) post.2
  exact .direct hq b

theorem guard (p : (ledger v u).Post w (n+1) z e) :
    (ledger v u).Pull G ((ledger v u).Ask w (n+1)) e := by
  rcases w with ⟨ch,s⟩
  cases ch with
  | full r =>
    exact (through_reader v u p (loader_reads r 0)).map fun _ q => request v u q
  | returns =>
    cases z with
    | arm | completion => exact False.elim p.2
    | reader x =>
      obtain ⟨q,hq,b⟩ := returned_after v u (x := x) (s := s) (n := n+1) p.2
      refine .via (.direct (request v u hq) b) (i := .completion)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) ?_
      intro y post
      obtain ⟨p,hp,d⟩ := completed_after v u (r := x.1.1) (s := s) (n := n+1) post.2
      exact .direct (reuse v u hp) d

end Lachesis.Gemm.CLC
