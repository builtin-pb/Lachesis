import Kernels.FA4SplitContext.CombineFull
import Kernels.FA4SplitContext.CombineMemory

/-! # The live combine continuation, C216–637

Once a block has found its request, this plan works for any replies.
A zero trip count is possible even when the scheduler's count is positive.
Both paths wait for the initial fills before the CTA can leave.
-/

namespace Lachesis.FA4SplitContext
open Front Flow

namespace Combine
open Prepare

def Replies.ending {S : Launches} (R : Replies) (c : Call) (k : KLaunch) (t : S.Thread)
    (r h d : Nat) :=
  let B := R.loop c k t r h
  let n := R.trips d
  pipeline B n ++ closing B n (outputBytes c k t.2.2.val r h 0) (outputBytes c k t.2.2.val r h 4)

def Replies.suffix {S : Launches} (R : Replies) (c : Call) (k : KLaunch) (t : S.Thread)
    (b d start : Nat) :=
  let u := start+t.2.2.val/32
  let r := c.q b + u%c.nq b
  let h := u/c.nq b
  beginning c k b d start t ++
    (reduction t c k r h (R.padded d) R.max R.sums ++ R.ending c k t r h d)

end Combine

namespace History
open Combine Prepare
variable {c : Call} {S : Launches} {p f a : Launched} (H : History c S p f a)
  {t : S.Thread} {m d r h b start : Nat} (ht : t.1.val = 2)
include H ht

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1400000 in
theorem combine_end (hr : r < c.queries) (hh : h < 16) (hd : 1 ≤ d) (cap : d ≤ c.splits)
    (R : Replies) :
    Walk (S.prog.env t) 513 325 m ((311,lastSplit (R.padded d) 0)::to_barrier c t.2.2.val 1024 r h)
      (R.ending c p.ℓ t r h d) := by
  have code := H.combine_text ht
  have V := H.combine_ready ht hr hh hd cap R
  obtain ⟨fit,mem⟩ := H.combine_output ht t.2.2.val hr hh
  refine Combine.entry (n:=508) code V.vectors.small (Combine.choices (R.pad d))
    (greatest_vote (R.pad d)) rfl ?_ ?_
  · intro pred empty
    obtain ⟨j,hj,eq⟩ := (greatest_vote (R.pad d)).selected 0 (by decide)
    have no : lastSplit (R.padded d) 0 = 0xffffffff :=
      eq.trans ((Combine.choices (R.pad d) j hj).resolve_right (fun h => empty j hj h.1))
    have zero : R.trips d = 0 := by rw [Replies.trips,no]; rfl
    simp only [Replies.ending,zero]
    refine Go.mono (n:=12) ?_ (by decide)
    refine Go.sel ?_ (drain_output (n:=0) (B:=R.loop c p.ℓ t r h) (x:=0) (y:=0)
      (visits:=0) code hh fit mem (by rw [Rounded,if_pos rfl]; exact ⟨rfl,rfl⟩))
    repeat' first | exact trivial | refine ⟨rfl,?_⟩
  · intro visits pos lim last _
    have small := V.vectors.small
    have count : R.trips d = visits := by rw [Replies.trips,last,a_add]; omega
    rw [← count] at pos last ⊢
    refine Go.sel ?_ (run_pipeline (n:=16) code V pos ?_)
    · repeat' first | exact trivial | refine ⟨rfl,?_⟩ | refine ⟨congrArg some last,?_⟩
    intro x y acc
    refine convert_output (n:=12) code pos acc ?_
    intro a b ok
    exact drain_output (n:=0) code hh fit mem ok

theorem combine_suffix (hb : b < c.batch) (hd : 1 ≤ d) (cap : d ≤ c.splits)
    (span : start+7 < 16*c.nq b) (R : Replies) :
    Walk (S.prog.env t) 668 169 m (before_logs c b t.2.2.val 1024 d start)
      (R.suffix c p.ℓ t b d start) := by
  refine H.prefill (n:=595) ht hb hd cap span ?_
  intro u h r hh hr
  exact H.combine_reduction ht hr hh (R.padded d) R.max R.sums (R.fit d) (R.pad d)
    (H.combine_end ht hr hh hd cap R)

#print axioms Lachesis.FA4SplitContext.History.combine_suffix

end History
end Lachesis.FA4SplitContext
