import Kernels.FA4SplitContext.SoftCounts

/-! # An after-fence lies between setup and every tensor commit

PC 1685 is the unconditional after-fence of the first QK group. No
branch enters the region through the last commit from outside. -/
namespace Lachesis.FA4SplitContext.Tile.Low
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {r : Record} {i j n : Nat}

def Fenced (H : History c S p f a) (t : S.Thread) (i : Nat) :=
  ∃ j < i, ∃ e, H.X.ev e = .own t (t,j) 0 (.fence .tcAfter)

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 65536 in
private theorem entry : (List.range 5311).all (fun pc =>
    armed pc || Nat.beq pc 1685 ||
      (Combine.Control.targets pc 5311 (lineAt pc).2).all (fun q => !armed q)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem fence (ht : t.1.val=1) (eq : s.pc=1685)
    (step : Next (S.prog.env t) s r z) (vis : H.Visible t i r) : Fenced H t (i+1) := by
  have line : (S.prog.env t).code[s.pc]? = some (none,.fence .tcAfter) := by
    rw [eq]
    exact (text H ht).code rfl
  have can : Can (S.prog.env t) s (.fence .tcAfter) := ⟨.all,.all,_,_,rfl⟩
  obtain ⟨u,v,did⟩ := took line rfl (Combine.Control.real step (can.valid line rfl))
  cases did
  exact ⟨i,by omega,vis (k:=0) (j:=0) rfl⟩

theorem fenced (ht : t.1.val=1) (run : Corr.Route H t i s n z)
    (prev : armed s.pc → Fenced H t i) (ok : armed z.pc) : Fenced H t (i+n) := by
  induction run with
  | done => exact prev ok
  | @step i s n z y r step vis _ ih =>
    rw [show i+(n+1)=i+1+n by omega]
    refine ih ?_ ok
    intro enter
    obtain ⟨lt,_,mem,_⟩ := decoded_step H ht step
    have h := List.all_eq_true.mp entry s.pc (List.mem_range.mpr lt)
    simp only [Bool.or_eq_true,Nat.beq_eq] at h
    rcases h with (h|h)|h
    · obtain ⟨j,hj,q⟩ := prev h
      exact ⟨j,by omega,q⟩
    · exact fence ht h step vis
    have no := List.all_eq_true.mp h _ mem
    simp [enter] at no

end Lachesis.FA4SplitContext.Tile.Low
#print axioms Lachesis.FA4SplitContext.Tile.Low.fenced
