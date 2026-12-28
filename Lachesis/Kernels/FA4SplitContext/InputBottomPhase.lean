import Kernels.FA4SplitContext.InputLow

/-! # Identifying an update before reasoning about the barrier's phase -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Flow Exec
open Corr.Fix.Output (atByte)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {x j : Nat} {w : H.E}

private theorem changes (upd : H.X.mbUpdate w) : H.X.Reads w ∧ H.X.Writes w := by
  unfold mbUpdate upd? at upd
  cases eq : H.X.acc? w with
  | none => simp [eq] at upd
  | some op =>
    obtain ⟨p,op⟩ := op
    cases op <;> simp [eq] at upd
    constructor
    · rw [Exec.Reads,eq]; rfl
    unfold Writes
    split
    · trivial
    rw [eq]
    rfl

theorem bottom_phase (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (U : H.Units)
    (hi : j<316) (hit : H.X.In w (atByte x j)) (upd : H.X.mbUpdate w) :
    ∃ o, Low.slot o ∧ Low.Sender H x o w := by
  obtain ⟨rd,wr⟩ := changes upd
  cases zone : Bottom.keep (1024+j) with
  | false => exact ((Bottom.store F D G R U hi zone wr rd.not_init hit).written.2 rd).elim
  | true =>
    obtain ⟨_,o,ok,place⟩ := Bottom.occupied (x:=x) hi zone
    rcases Low.write F ok wr rd.not_init place hit with fresh|send
    · obtain ⟨_,_,_,_,ev⟩ := fresh
      rw [Exec.Reads,acc?,ev] at rd
      cases rd
    exact ⟨o,ok,send⟩

end Lachesis.FA4SplitContext.Tile.Input
#print axioms Lachesis.FA4SplitContext.Tile.Input.bottom_phase
