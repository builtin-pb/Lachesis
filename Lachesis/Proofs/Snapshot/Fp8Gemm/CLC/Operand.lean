import Proofs.Snapshot.Fp8Gemm.CLC.Waits

/-! # Every repeated parity check follows a check of the intervening phase -/
namespace Lachesis.Gemm.CLC
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {l : Fin 32}
  {x : Actor} {n i k : Nat}
variable {h : Host ℓ program a b c} (v : View h runs G) (u : Fin ℓ.nctas)
  {q : E} {m : Nat} {s : Fin 2} {w : Key}

theorem ask (asked : (ledger v u).Ask w n q) : ∃ t k, v.name q = .own t k 1 0 ∧
    Query (runs t) k (location ℓ u w) (n%2 == 0) ∧ ∀ m, n = m+2 → ∃ p, (ledger v u).Ask w (m+1) p ∧ G.po p q := by
  rcases w with ⟨ch,s⟩
  cases ch
  · obtain ⟨m,x,rfl,rfl,hx,hi,atQ⟩ := asked
    refine ⟨_,_,atQ,reader_wait v u hx hi,fun n eq => ?_⟩
    obtain rfl : m = n+1 := by omega
    have lt : turn s n < turn s (n+1) := by rw [advance]; omega
    have old := lt.le.trans hi
    have earlier := ((v.lane u hx).strict lt hi).1
    obtain ⟨p,pos,po⟩ := v.index.query_order atQ (reader_wait v u hx hi)
      earlier (reader_wait v u hx old)
    exact ⟨p,request v u ⟨hx,old,pos⟩,po⟩
  obtain ⟨l,hi,atQ⟩ := asked
  refine ⟨_,_,atQ,credit_wait v u hi,?_⟩
  rintro n rfl
  have lt : turn s (n+1) < turn s (n+2) := by simp only [turn]; omega
  have old := lt.le.trans hi
  obtain ⟨p,pos,po⟩ := v.index.query_order atQ (credit_wait v u hi)
    (check_increases v u l lt hi) (credit_wait v u old)
  exact ⟨p,reuse v u ⟨old,pos⟩,po⟩

end Lachesis.Gemm.CLC
