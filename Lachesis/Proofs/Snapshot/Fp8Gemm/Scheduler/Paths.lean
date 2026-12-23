import Proofs.Snapshot.Fp8Gemm.Scheduler.Legal
import Proofs.Snapshot.Shared.Project.Turns

/-! # The control points of the scheduling warp

Each theorem covers all witnesses, including ones that stop inside
the block. The response used by a turn is read from the actual
post-state of the load.
-/

namespace Lachesis.Gemm.Scheduler

open Front Project Flow

def span (d : Duty) := if d.leads then 66 else 62

def readAt (d : Duty) := if d.leads then 41 else 37

def Start (l : Nat) (s : State) : Prop :=
  s.pc = 718 ∧ s.fault = false ∧ s.regs 132 = some l

def header (l n : Nat) := Entry 726 (state l n)
def closing (l n : Nat) := Entry 792 (state l n)

def round (e : Env Nat Loc) (l n raw : Nat) :=
  laws e (request (duty l) l n raw (raw.testBit 64))

def opening (e : Env Nat Loc) := laws e (.done 8)

theorem length (e : Env Nat Loc) (l n raw : Nat) :
    (round e l n raw).length = span (duty l) := by
  unfold round
  cases duty l <;> cases raw.testBit 64 <;> rfl

variable {e : Env Nat Loc} {rs : List (StepOut Loc)} {p l n raw : Nat}

theorem chosen (x : Trace e rs) (ha : raw = x.answer (p+readAt (duty l)) 647) :
    x.Chosen p (request (duty l) l n raw (raw.testBit 64)) := by
  cases hs : raw.testBit 64 <;> cases hd : duty l <;>
    simp [request,Duty.leads,Duty.arm,receive,acknowledge,arrive,
      Trace.Chosen,Trace.pick] <;> simpa [hd,readAt,Duty.leads] using ha

set_option maxRecDepth 32000 in
theorem exit_line : program.body[1853]? = some (none, .exit) := by by_reduction

variable {ℓ : KLaunch} {a b c u t : Nat} (h : Host ℓ program a b c)
    (root : ℓ.clusters.rank u = 0) (x : Trace (ℓ.env program u t) rs)

include root in
theorem window_eq : (ℓ.env program u t).window = 0 := by
  change ℓ.clusters.rank u * PTX.ctaSharedWindow = 0
  rw [root,Nat.zero_mul]

include root in
theorem prologue (lt : l < 32) (start : Start l (x.st p)) :
    x.Replay p (opening (ℓ.env program u t)) ∧
    (p+8 ≤ rs.length → header l 0 (x.st (p+8))) := by
  have first : Entry initial.pc (values (inputs l 0 0) initial.inputs) (x.st p) :=
    ⟨start.1,start.2.1,start.2.2,trivial⟩
  have path := Block.run (p := initial) (e := ℓ.env program u t) (w := .done 8)
    (pc := 726) (window_eq root).symm (fun _ => rfl) enter rfl rfl (entry_fields lt) trivial first
  exact x.read path trivial

include h root in
theorem iteration (lt : l < 32) (start : header l n (x.st p))
    (ha : raw = x.answer (p+readAt (duty l)) 647) :
    x.Replay p (round (ℓ.env program u t) l n raw) ∧
      (p+span (duty l) ≤ rs.length →
        (if raw.testBit 64 then header l (n+1) else closing l (n+1))
          (x.st (p+span (duty l)))) := by
  have path := Block.run (p := body (duty l) (raw.testBit 64))
    (e := ℓ.env program u t) (window_eq root).symm (selector lt n raw)
    (step _ _) (calls _ _ _ _) (next _ _) (next_fields _ _ _ _)
    (legal h root _ _ _) start
  have out := x.read path (chosen x ha)
  rw [show laws (ℓ.env program u t) (request (duty l) l n raw (raw.testBit 64)) =
    round (ℓ.env program u t) l n raw from rfl,length] at out
  cases he : raw.testBit 64 <;> simp only [he,Bool.false_eq_true,↓reduceIte] at out ⊢ <;> exact out

include h root in
theorem epilogue (start : p ≤ rs.length → closing l n (x.st p)) :
    x.Replay p (laws (ℓ.env program u t) (trailing n)) ∧ x.Stop (p+16) := by
  have drain_ok (le : p ≤ rs.length) :
      x.Replay p (laws (ℓ.env program u t) (trailing n)) ∧
      (p+16 ≤ rs.length → Entry 1853 [] (x.st (p+16))) := by
    obtain ⟨hp,hf,_,_,credit',slot',_⟩ := start le
    have first : Entry drain.pc (values (inputs l n 0) drain.inputs) (x.st p) :=
      ⟨hp,hf,credit',slot',trivial⟩
    have path := Block.run (p := drain) (e := ℓ.env program u t) (pc := 1853) (vs := [])
      (window_eq root).symm (fun _ => rfl) leave (terminal l n 0) rfl rfl (legal_end h root _) first
    exact x.read path ⟨trivial,trivial,trivial⟩
  refine ⟨?_,x.stop ?_⟩
  · rcases le_or_gt p rs.length with le | gt
    · exact (drain_ok le).1
    exact Trace.Replay.vacuous x gt
  intro reached
  obtain ⟨pc,hf,_⟩ := (drain_ok (by omega)).2 reached
  exact ⟨by rw [pc]; exact exit_line,hf⟩

end Lachesis.Gemm.Scheduler
