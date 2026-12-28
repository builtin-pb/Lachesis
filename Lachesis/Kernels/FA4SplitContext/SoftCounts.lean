import Kernels.FA4SplitContext.SoftSitesLow
import Kernels.FA4SplitContext.CorrWarp

/-! # The six return sites each send a single credit -/
namespace Lachesis.FA4SplitContext.Tile.Low
open Front Flow
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {i n pc : Nat}

def ones : List Live :=
  [⟨3197,3557,3558,fun _ => 1⟩,⟨3602,3794,3796,fun _ => 1⟩,⟨4004,4026,4028,fun _ => 1⟩,
   ⟨4011,4035,4040,fun _ => 1⟩,⟨4663,4641,4649,fun _ => 1⟩]

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 65536 in
private theorem closed : Live.Closed ones := by
  have ok : (List.range 5309).all (fun pc => Live.check ones pc (lineAt pc).2) = true := by
    decide +kernel
  exact fun pc hp => List.all_eq_true.mp ok pc (List.mem_range.mpr hp)

set_option maxRecDepth 16384 in
private theorem born : ∀ d ∈ ones, d.hi ≤ 5309 ∧ Live.birth ones 0 d := by
  have all : ones.all (fun d => Nat.ble d.hi 5309 && Live.birth ones 0 d) = true := by
    decide +kernel
  intro d hd
  have ok := List.all_eq_true.mp all d hd
  exact ⟨Nat.ble_eq.mp (Bool.and_eq_true_iff.mp ok).1,(Bool.and_eq_true_iff.mp ok).2⟩

theorem one_along (ht : t.1.val = 1) (initial : s.pc = 31)
    (run : Corr.Route H t i s n z) : Live.Known ones 0 z := by
  have init : Live.Known ones 0 s := by
    intro d hd act
    have start : ones.all (fun d => !d.on 31) := by decide
    have no := List.all_eq_true.mp start d hd
    rw [initial] at act
    simp [act] at no
  have reg : body s.pc := by rw [initial]; rfl
  clear initial
  induction run with
  | done => exact init
  | step h _ _ ih =>
    exact ih (Live.propagate H ht closed born reg init h) (inside H ht h reg)

theorem bounds (hit : correction pc) : 3321 ≤ pc ∧ pc < 5307 := by
  have ok : corrections.all (fun i => Nat.ble 3321 i && Nat.blt i 5307) := by decide
  have good := List.all_eq_true.mp ok pc (List.contains_iff_mem.mp hit)
  simpa using good

noncomputable def unitCredit (pc : Nat) (op : Instr Reg) : Bool :=
  match op with
  | .arrive _ _ _ _ k tx =>
    decide (opd 0 (Live.bank ones pc 0) k = some 1) &&
    decide (opd 0 (Live.bank ones pc 0) tx = some 0)
  | _ => false

set_option maxRecDepth 16384 in
theorem credits (hit : correction pc) : unitCredit pc (lineAt pc).2 := by
  have ok : corrections.all (fun i => unitCredit i (lineAt i).2) := by decide +kernel
  exact List.all_eq_true.mp ok _ (List.contains_iff_mem.mp hit)

end Lachesis.FA4SplitContext.Tile.Low
#print axioms Lachesis.FA4SplitContext.Tile.Low.one_along
