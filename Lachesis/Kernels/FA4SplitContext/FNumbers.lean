import Kernels.FA4SplitContext.FClass

/-! # Only the stores and bulk copies can write shared data

The first 316 bytes contain the barriers and grant word. The full
and empty mailbox barriers are another 16 bytes at 2368. -/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow

def control (x n : Nat) : Bool :=
  Nat.ble (x+n) 1340 || (Nat.ble 3392 x && Nat.ble (x+n) 3408)

def flagAt (pc n : Nat) (a : Src Reg) : Bool :=
  match a with
  | .disp r 32 (.ofNat j) =>
    decide (Band.region r = some .flag) && Nat.ble (Band.hi .flag+j+n) 1340 &&
      SoftRegs.rows.any fun d => Nat.beq d.reg r && d.on pc
  | _ => false

noncomputable def controlAt (pc n : Nat) (d : Src Reg) : Bool :=
  (fixedAt pc d).any (control · n) || flagAt pc n d ||
    (List.range 16).all fun x => (ringAt pc x d).any (control · n)

noncomputable def dataSite (pc : Nat) (op : Instr Reg) : Bool :=
  independent op || match op with
  | .mbInit d _ | .arrive _ (.sp .shared) _ d .. | .commit d none => controlAt pc 8 d
  | .waitLoop _ .cta _ _ .parity .. | .ld .weak (.sp .shared) .. | .st .weak (.sp .shared) .. => true
  | .alloc d _ => controlAt pc 4 d
  | .mma .f16 _ _ _ _ _ _ _ none _ => true
  | .cpBulk (.sp .shared) (.sp .global) _ _ (.tile _) (some mb) none false =>
    controlAt pc 8 mb
  | _ => false

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6300000 in
theorem all_data :
    (List.range 5309).all (fun pc => dataSite pc (lineAt pc).2) = true := by
  decide +kernel

theorem control_at {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
    {s : State} {t : S.Thread} {d : Src Reg} {n : Nat}
    (H : History c S p f a) (ht : t.1.val = 1) (regs : Addresses s)
    (h : controlAt s.pc n d) :
    ∃ b, s.val (S.prog.env t) d = some b ∧ control b n := by
  simp only [controlAt,Bool.or_eq_true] at h
  rcases h with (base|soft)|ring
  · cases eq : fixedAt s.pc d with
    | none => rw [eq] at base; contradiction
    | some y =>
      rw [eq] at base
      exact ⟨y,fixed_at H ht regs eq,base⟩
  · obtain ⟨x,hx,known⟩ := regs.soft
    unfold flagAt at soft
    split at soft
    · rename_i r j
      simp only [Bool.and_eq_true,decide_eq_true_eq,Nat.ble_eq,List.any_eq_true,Nat.beq_eq] at soft
      obtain ⟨⟨eq,small⟩,d,hd,rfl,active⟩ := soft
      have bound := SoftRegs.bands hx _ hd
      simp only [Band.ok,eq,Bool.and_eq_true,Nat.ble_eq] at bound
      refine ⟨d.value x + j,?_,Bool.or_eq_true_iff.mpr (.inl (Nat.ble_eq.mpr (by omega)))⟩
      rw [TState.val,known _ hd active]
      exact congrArg some (ofInt_add (w:=32) (a:=d.value x) (j:=(j : Int)) (by simp) (by omega))
    contradiction
  exact ring_at H ht regs ring

end Lachesis.FA4SplitContext.Tile
#print axioms Lachesis.FA4SplitContext.Tile.all_data
