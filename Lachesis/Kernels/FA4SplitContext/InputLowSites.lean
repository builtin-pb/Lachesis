import Kernels.FA4SplitContext.CorrLowCheck
import Kernels.FA4SplitContext.SoftSitesLow

/-! # The mbarrier slots, gaps, and handle in the first 316 bytes

Test barrier targets against the two occupied arrays and the high
mailboxes. Ordinary loads and stores start at the statistics or higher
except for the matrix warp's four-byte handle load. -/
namespace Lachesis.FA4SplitContext.Tile.Input.Bottom
open Front Flow Corr.Fix.Overlay
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {s : State} {t : S.Thread} {d : Src Reg}

def keep (a : Nat) :=
  Nat.blt a 1248 || (Nat.ble 1280 a && Nat.blt a 1296) || Nat.ble 1340 a

def whole (a : Nat) :=
  Nat.ble (a+8) 1248 || (Nat.ble 1280 a && Nat.ble (a+8) 1296) || Nat.ble 1340 a

def dataAt (pc : Nat) (a : Src Reg) :=
  match a with
  | .disp r 32 (.ofNat j) =>
    match Band.region r with
    | none => false
    | some b =>
      Nat.ble 1340 (Band.lo b+j) && Nat.blt (Band.hi b+j) (2^32) &&
      ((SoftRegs.rows ++ Epilogue.rows).any fun d => Nat.beq d.reg r && d.on pc)
  | _ => false

noncomputable def highAt (pc : Nat) (a : Src Reg) :=
  (fixedAt pc a).any (Nat.ble 1340) || dataAt pc a

noncomputable def check (pc : Nat) : Instr Reg → Bool
  | .mbInit d _ | .waitLoop _ .cta _ d .parity .. | .arrive _ (.sp .shared) _ d ..
  | .commit d none
  | .cpBulk (.sp .shared) (.sp .global) _ _ (.tile _) (some d) none false =>
    separated whole pc d
  | .ld .weak (.sp .shared) _ _ d => Nat.beq pc 1364 || highAt pc d
  | .st .weak (.sp .shared) _ d _ => highAt pc d
  | .alloc .. => Nat.beq pc 1362
  | _ => true

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem checked :
    (List.range 5309).all (fun pc => check pc (lineAt pc).2) = true := by
  decide +kernel

theorem highAddress (H : History c S p f a) (ht : t.1.val=1) (regs : Addresses s)
    (h : highAt s.pc d) : ∃ b, s.val (S.prog.env t) d = some b ∧ 1340 ≤ b := by
  rcases Bool.or_eq_true_iff.mp h with base|data
  · cases eq : fixedAt s.pc d with
    | none => rw [eq] at base; contradiction
    | some y =>
      rw [eq] at base
      exact ⟨_,fixed_at H ht regs eq,Nat.ble_eq.mp base⟩
  unfold dataAt at data
  split at data
  · rename_i r j
    cases eq : Band.region r with
    | none => rw [eq] at data; contradiction
    | some b =>
      rw [eq] at data
      simp only [Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,List.any_eq_true,Nat.beq_eq] at data
      obtain ⟨⟨lo,hi⟩,d,hd,rfl,active⟩ := data
      obtain ⟨x,kn,ok⟩ : ∃ x, s.regs d.reg=some (d.value x) ∧ Band.ok d x := by
        rcases List.mem_append.mp hd with soft|out
        · obtain ⟨x,hx,v⟩ := regs.soft
          exact ⟨x,v d soft active,SoftRegs.bands hx _ soft⟩
        obtain ⟨x,hx,v⟩ := regs.out
        exact ⟨x,v d out active,Epilogue.bands hx _ out⟩
      simp only [Band.ok,eq,Bool.and_eq_true,Nat.ble_eq] at ok
      refine ⟨d.value x + j,?_,by omega⟩
      rw [TState.val,kn]
      exact congrArg some (ofInt_add (w:=32) (a:=d.value x) (j:=(j : Int)) (by simp) (by omega))
  contradiction

end Lachesis.FA4SplitContext.Tile.Input.Bottom
#print axioms Lachesis.FA4SplitContext.Tile.Input.Bottom.checked
