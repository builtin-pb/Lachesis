import Proofs.Snapshot.Fp8Gemm.Permit.Rows
import Proofs.Snapshot.Fp8Gemm.Account

/-! # A single consumer holds each participant's next deposit -/
namespace Lachesis.Gemm.Permit
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {l : Fin 32}
  {y : Actor} {n i k : Nat}
open CLC (turn cell slot_turn turn_index turn_inj advance)
variable {h : Host ℓ program a b c} (v : View h runs G) (u : Fin ℓ.nctas)
  {e q : E} {m : Nat} {s : Fin 2} {d : Side} {w : Key}
local notation "T" => place h u

@[simp] theorem invol (d) : other (other d) = d := by cases d <;> rfl

theorem pays (p : pay v u d l (turn s n) e) :
    Pays v u e (T (writer d l)) (post v u d l (turn s n)) (location ℓ u (d,s)) 1 0 :=
  .own (local_to h u _) p.2 (event v u p).choose_spec

theorem after (p : pay v u d l (turn s n) e) :
    ∃ q, read v u d l (turn s n) q ∧ G.Before q e := by
  have lt : probe v u d l (turn s n) < post v u d l (turn s n) := by
    unfold probe post; split_ifs <;> omega
  obtain ⟨q,hq,hb⟩ := (pays v u p).after lt (waiting v u p.1)
  exact ⟨q,⟨p.1,hq⟩,hb⟩

theorem protectedBy (p : (ledger v u).Post (d,s) n l e) :
    (ledger v u).Pull G ((ledger v u).Ask (other d,s) (n+due (other d))) e := by
  obtain ⟨q,hq,hb⟩ := after v u (d := d) (n := n) (s := s) (l := l) p.2
  exact .direct (asked v u (l := l) (by rwa [invol])) hb

/-- Both directions of the lap use one incidence proof. The last read
can be chosen for any particular consumer, even if the issuing and
consuming lanes are different. -/
theorem cross {a : Fin 32} (p : (ledger v u).Post (d,s) (n+due d) a e) (l : Fin 32) :
    (ledger v u).Pull G (read v u (other d) l (turn s n)) e := by
  refine .via (u := (other d,s)) (k := n) (i := l) ?_ (Finset.mem_univ _) ?_
  · have eq : n+due d + due (other d) = n+1 := by cases d <;> rfl
    exact eq ▸ protectedBy v u p
  intro y post
  obtain ⟨q,hq,b⟩ := after v u (d := other d) (s := s) (n := n) (l := l) post.2
  exact .direct hq b

theorem guard (p : (ledger v u).Post w (n+1) l e) :
    (ledger v u).Pull G ((ledger v u).Ask w (n+1)) e := by
  rcases w with ⟨d,s⟩
  cases d
  · exact (cross v u (n := n) p l).map fun _ read => asked v u read
  exact (cross v u (n := n+1) p l).map fun _ read => asked v u read

theorem ask (q₀ : (ledger v u).Ask w n q) : ∃ t k, v.name q = .own t k 1 0 ∧
    Query (runs t) k (location ℓ u w) (n%2 == 0) ∧ ∀ m, n = m+2 → ∃ p, (ledger v u).Ask w (m+1) p ∧ G.po p q := by
  rcases w with ⟨d,s⟩
  obtain ⟨l,m,rfl,le,atQ⟩ := q₀
  have now := waiting v u (d := other d) (l := l) (s := s) (n := m) le
  rw [invol] at now
  refine ⟨_,_,atQ,now,fun k eq => ?_⟩
  have small : due d ≤ 1 := by cases d <;> decide
  change m+due d = k+2 at eq
  cases m with
  | zero => omega
  | succ m =>
    have lt : turn s m < turn s (m+1) := by rw [CLC.advance]; omega
    have old := lt.le.trans le
    have prior := Nat.add_lt_add_right (grows v u (other d) l lt)
      (if other d = .offer then 7 else 6)
    obtain ⟨a,atA,order⟩ := v.index.query_order atQ now prior (waiting v u old)
    exact ⟨a,⟨l,m,by change k+1 = m+due d; omega,old,atA⟩,order⟩

end Lachesis.Gemm.Permit
