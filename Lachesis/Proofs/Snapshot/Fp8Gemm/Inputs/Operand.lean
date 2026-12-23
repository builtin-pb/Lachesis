import Proofs.Snapshot.Fp8Gemm.Inputs.Refill

/-! # The election and the wait order an operand between its fill and all refills -/
namespace Lachesis.Gemm.Inputs
open Front Project Flow Scheduler Reader Traffic Prologue Iterations

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {l : Fin 32}
  {y : Actor} {n i j k : Nat}

  {h : Host ℓ program a b c} {v : View h runs G} {win : Nat → Nat → Fin 32}
  {p : Fin 2} {s : Fin 8} {m : Nat} {e f q : E} {d : Input}

variable {w : Key} {z : Seat}

variable {D : Box} {o : Nat} {g : E}

variable {kind : Fence}

/-- Local obligation for a shared operand of an issued operation.
The descriptor proof assigns a box and an offset to each byte. -/
structure UseByte (v : View h runs G) (u : Fin ℓ.nctas) (win : Nat → Nat → Fin 32)
    (D : Box) (n o : Nat) (y : E) : Prop where
  inside : o < 8192
  hit : G.In y (D.atByte ℓ u o)
  use : ∃ (t : Thread ℓ) (worker : Mma.Worker v win t), ∃ pc k i j b op fp value,
    Sender u win (lead D.pair) t ∧ 901 < pc ∧ pc < 997 ∧
    worker.At pc (turn D.slot n) k ∧ v.name y = .unit t k i j ∧
    G.ev b = .own t (t,k) 0 (.issue op) ∧ op.committed ∧
    G.ev y = .unit b ⟨fp,.read .weak (.feed .src) value⟩ ∧
    ∀ l ∈ fp, G.space l = .shared ∧ G.home l = ℓ.clusters.cta u D.receiver

namespace UseByte

variable (used : UseByte v u win D n o e)
include used

theorem access : G.Reads e ∧ ¬G.Writes e ∧ ¬G.IsInit e ∧ ¬G.IsNc e ∧
    Protocol.SharedAccess G (ℓ.clusters.cta u D.receiver) e := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,issue,op,ev,fp⟩ := used.use
  exact ⟨by rw [Exec.Reads,Exec.acc?,ev]; rfl,by simp [Exec.Writes,ev,Exec.acc?,Op.writes],
    by simp [Exec.IsInit,ev],by simp [Exec.IsNc,ev],
    Protocol.shared_access issue (by simp [AsyncOp.asyncProxy,AsyncOp.tcgen05,op]) ev rfl used.hit fp⟩

theorem received (team : Workers v u win) (le : m ≤ n) (b : Fill v u win D m o f) :
    G.Cause f e := by
  obtain ⟨t,w,pc,k,i,j,c,op,_,_,src,low,_,hit,pos,issue,kind,ev,_⟩ := used.use
  obtain ⟨q,g,acq,⟨_,fence⟩,after,before⟩ := consumed (fence:=.tcAfter) src hit pos issue low (.inl rfl)
  obtain ⟨wr,_,shared,z,pay,done⟩ := b.effect
  have seen := acq.receive (D:=D) team le pay
  obtain ⟨_,_,_,read⟩ := acq.read
  have path := Exec.path_after fence after before
    (by simp [Exec.tcgen05,issue,AsyncOp.tcgen05,kind]) (Exec.allocator_read read)
  exact shared.before used.access.2.2.2.2 (by rintro rfl; exact used.access.2.1 wr)
    (done.reach.path (seen.trans path)) (by rw [Exec.issueOf,ev])

theorem released (team : Workers v u win) (lt : n < m) (b : Fill v u win D m o f) :
    G.Cause e f := by
  obtain ⟨t,w,pc,k,i,j,c,op,_,_,src,_,high,hit,_,issue,kind,ev,_⟩ := used.use
  obtain ⟨_,q,next,gate,link,order⟩ := b.refill
  obtain ⟨t',k',w',y,z,_,_,src',later,_,issued,signal,pay⟩ := gate.freed (D:=D) team lt
  have toSignal : G.issueOf z = some y := by rw [Exec.issueOf,signal]
  have path := (gate.accept team pay lt issued signal).2
  cases src.same (h:=h) src' (.inr rfl) w.role w'.role
  have earlier : k < k' := by
    by_contra! before
    have mono := hit.image.mono later.lo before hit.hi hit.live
    rw [later.pc,hit.pc] at mono
    omega
  have supplied : G.Issued e c op :=
    ⟨by rw [Exec.issueOf,ev],by rw [Exec.asyncOp,issue]⟩
  obtain ⟨wr,_,shared,_⟩ := b.effect
  have body := used.access.2.2.2.2
  have done := supplied.reported body.mem kind (v.index.part.events.order issue issued (.inl earlier))
    (by rw [Exec.asyncOp,issued]) toSignal
  exact body.before shared (by rintro rfl; exact used.access.2.1 wr)
    (done.reach.path (path.trans order)) link

end UseByte

end Lachesis.Gemm.Inputs
