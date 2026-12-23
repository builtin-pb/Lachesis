import Proofs.Snapshot.Fp8Gemm.Reader.Probe
import Proofs.Snapshot.Fp8Gemm.Route
import Proofs.Snapshot.Shared.Project.Effects

/-! # A response segment is enabled independently of its answer -/
namespace Lachesis.Gemm.Reader

open Project Flow Front Scheduler

variable {ℓ : KLaunch} {u t a b c i n raw : Nat} {rs : List (StepOut Loc)}
  (d : Client) (h : Host ℓ program a b c)
  (x : Trace (ℓ.env program u t) rs) (start : x.st 0 = (ℓ.env program u t).start)

local notation "S" => sites d
local notation "E" => ℓ.env program u t
local notation "R" => ℓ.clusters.rank u

include h

theorem legal (n raw : Nat) :
    (exchange S R n raw (raw.testBit 64)).All (Request.Legal E) := by
  have ack (k : Nat) : (repay R n k).All (Request.Legal E) := by
    refine ⟨trivial,trivial,h.mapa (h.rank_lt u) (by decide) ?_,
      ⟨⟨bytes (ℓ.clusters.cta u 0) (Scheduler.word 224 n) 8,?_⟩,⟨⟨1,by decide⟩,rfl⟩⟩,trivial⟩
    · unfold Scheduler.word slot; omega
    exact h.barrier layout (.there 0 (by decide)) (by unfold Scheduler.word slot; omega)
      (by unfold Scheduler.word; omega)
  have query := h.barrier (u := u) (t := t) (off := Scheduler.word 208 n) layout .here
    (by unfold Scheduler.word slot; omega) (by unfold Scheduler.word; omega)
  have payloadAt := h.scalar (u := u) (t := t) (off := payload n) (k := 16) layout .here
    (by unfold payload slot; omega) (by decide) (by unfold payload; omega)
  unfold exchange
  refine ⟨⟨_,query⟩,⟨_,payloadAt⟩,rfl,?_⟩
  split
  · rename_i yes
    exact ⟨yes,yes,yes,ack _⟩
  exact ack _

def readAt (s : Sites) (e : Env Nat Loc) (r n raw : Nat) :=
  laws e (exchange s r n raw (raw.testBit 64))

omit h in
theorem length {s : Sites} {r : Nat} : (readAt s E r n raw).length = 23 := by
  unfold readAt
  cases raw.testBit 64 <;> rfl

omit h in
theorem chosen (value : raw = x.answer (i+8) (S).raw) :
    x.Chosen i (exchange S R n raw (raw.testBit 64)) := by
  cases hs : raw.testBit 64 <;>
    simp [exchange,repay,arrive,Trace.Chosen,Trace.pick,value]

theorem consume (inv : Entry (S).probe (cursor S n) (x.st i))
    (value : raw = x.answer (i+8) (S).raw) :
    x.Replay i (readAt S E R n raw) ∧ (i+23 ≤ rs.length →
      Entry ((S).probe+23) (sampled S n (raw.testBit 64)) (x.st (i+23))) := by
  obtain ⟨calls,pc,fields⟩ := exact_steps d (h.rank_lt u) n raw (raw.testBit 64)
  have path := Block.run (p := sample S R (raw.testBit 64)) (e := E) rfl
    (fun _ => rfl) (verified d (h.rank_lt u) _) calls pc fields (legal d h _ _) inv
  obtain ⟨replayed,last⟩ := x.read path (chosen d x value)
  change i + (readAt S E R n raw).length ≤ _ →
    Entry _ _ (x.st (i + (readAt S E R n raw).length)) at last
  rw [length] at last
  exact ⟨replayed,last⟩

end Lachesis.Gemm.Reader
