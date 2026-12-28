import Kernels.FA4SplitContext.MatrixFollowOffer

/-! # The peer offer belongs to a tensor instruction

The startup broadcasts permit quiet meeting records. A tensor load
or store instead has a unit even when the meeting refuses the offer.
Thus both lanes have reached the end of setup. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {s z : State} {r : Record}
  {i j k m n q pc : Nat} {o : Offer} {ins : Offers}

namespace Follow
variable {l : Location} {op : Instr Reg}

private def transfer : Instr Reg → Bool
  | .tcLd .. | .tcSt .. => true
  | _ => false

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem cases_ok : (List.range 5309).all (fun p =>
    !running p || (independent (lineAt p).2 || transfer (lineAt p).2)) = true := by
  decide +kernel

private theorem work {u : Told} {v : Pick}
    (line : transfer op)
    (did : Instr.step (S.prog.env t) s u v op = some (r,z)) : r.unit ≠ [] := by
  have issue {b us w a} (h : tcIssue (S.prog.env t) s op a u v b us w = some (r,z)) :
      r.unit ≠ [] := by
    obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp
  unfold transfer at line
  split at line
  · simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at did
    obtain ⟨_,_,_,_,did⟩ := did
    exact issue did
  · simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at did
    obtain ⟨_,_,_,_,_,_,did⟩ := did
    exact issue did
  contradiction

theorem entered (H : History c S p f a) (ht : t.1.val = 1)
    (load : Load r) (step : Next (S.prog.env t) s r z) (meet : Warp.MeetR r l o ins) :
    running o.site ∧ ¬stop (lineAt o.site) ∧ transfer (lineAt o.site).2 := by
  obtain ⟨same,s',u,v,r',z',units,did⟩ := issued H ht step meet
  rw [← same]
  have lt : s.pc < 5309 := by
    have top := (decoded_step H ht step).1
    by_contra high
    have : s.pc = 5309 ∨ s.pc = 5310 := by omega
    rcases this with h|h <;> rw [h] at did <;> cases did <;>
      obtain ⟨us,hu,_⟩ := load <;> rw [← units] at hu <;> contradiction
  have run := load.active (origin H ht lt step)
  have tr : transfer (lineAt s.pc).2 := by
    have ok := List.all_eq_true.mp cases_ok s.pc (List.mem_range.mpr lt)
    rw [run,Bool.not_true,Bool.false_or] at ok
    refine (Bool.or_eq_true_iff.mp ok).resolve_left ?_
    intro simple
    have clear := independent_step H ht simple did
    obtain ⟨us,hu,x,i,j,val,mem⟩ := load
    rw [← units] at hu
    exact clear.unit _ hu _ mem _ (.head _) x i j rfl
  refine ⟨run,?_,tr⟩
  intro bad
  have line : lineAt s.pc = (none,.tcWait false) := by
    unfold stop at bad
    split at bad <;> first | assumption | contradiction
  rw [line] at tr
  contradiction

theorem noisy (H : History c S p f a) (ht : t.1.val = 1)
    (same : transfer (lineAt o.site).2)
    (hr : (H.runs t)[i]? = some r) (meet : Warp.MeetR r l o ins) : ¬Seed.Quiet r := by
  obtain ⟨_,run⟩ := H.issued.1 t
  obtain ⟨_,_,_,step,_⟩ := Dispatch.issues_at run hr
  obtain ⟨eq,s',u,v,r',z',units,did⟩ := issued H ht step meet
  rw [eq] at did
  exact fun quiet => work same did (units.trans quiet.1)

end Follow
end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Follow.entered
