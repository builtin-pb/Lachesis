import Proofs.Snapshot.Shared.Protocol.Cluster
import Proofs.Snapshot.Fp8Gemm.Bytes
import Proofs.Snapshot.Fp8Gemm.CLC.Receive
import Proofs.Snapshot.Fp8Gemm.CLC.Accounting
import Proofs.Snapshot.Fp8Gemm.CLC.Packet

/-! # Seeing each destination's own asynchronous response -/
namespace Lachesis.Gemm.CLC
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {r : Fin 4} {l : Fin 32}
  {x y : Actor} {n : Nat}
variable {h : Host ℓ program a b c} (v : View h runs G) (u : Fin ℓ.nctas)
  {e f q : E} {m : Nat} {s : Fin 2} {z : Member}

theorem delivered (p : consume v u x (turn s m) q) (earlier : n ≤ m) :
    ∃ e z, Packet v u x.1.1 s n e z ∧ G.BasePath z q ∧
      ∀ y, G.CausalPo q y → G.proxy y = .generic → G.Cause e y := by
  classical
  obtain ⟨lower,all⟩ := (matched v u).acquired (request v u p)
  obtain ⟨z,hz,path⟩ := all n (lt_of_le_of_lt earlier lower) .completion
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨e,packet⟩ := packet_of_notify v u (r := x.1.1) (s := s) (n := n) hz.2
  obtain ⟨f,raw,b,_,_,issue,put,done⟩ := packet.issued
  obtain ⟨_,read⟩ := woke v u p
  have dest : G.ctaOf z = G.ctaOf q := by
    rw [v.cta_own read]
    exact v.cta_unit (n := 7) (r := ℓ.clusters.cta u x.1.1)
      (off := 208+8*s.val) issue done
  obtain ⟨strong,obs,before⟩ := path.landed done read dest
  have acq : G.acq q := by rw [Exec.acq,Exec.acc?,read]; rfl
  have rel : G.rel z := by rw [Exec.rel,Exec.acc?,done]; rfl
  refine ⟨e,z,packet,before,?_⟩
  have pair := Copy.unit_completes issue rfl put rfl done rfl
  intro y past generic
  apply Exec.bulk_publishes v.admitted pair.1 _ _ pair.2 rel obs strong read acq past generic
  · rw [Exec.fp,put]
    intro l hl
    rw [(v.at_byte hl).1]
    decide
  · intro a ok
    simp [Exec.operand?,Exec.acc?,put,Op.operand?]

end Lachesis.Gemm.CLC
