import Kernels.FA4SplitContext.InputLowSites
import Kernels.FA4SplitContext.CorrWriterStep

/-! # The 32 padding bytes after the four payload words

The mailbox ends at byte address 3424. The lowest bulk destination
is 3456 even after swizzling. Check both ends of every ordinary
load and store against this gap, including the lane-dependent bases. -/
namespace Lachesis.FA4SplitContext.Tile.Input.Padding
open Front Flow
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {s : State} {t : S.Thread} {d : Src Reg} {n : Nat}

def clear (low high n : Nat) := Nat.ble (high+n) 3424 || Nat.ble 3456 low

private def offset (pc n : Nat) (d : Src Reg) :=
  match d with
  | .disp r 32 (.ofNat j) =>
    match Band.region r with
    | none => false
    | some b =>
      clear (Band.lo b+j) (Band.hi b+j) n && Nat.blt (Band.hi b+j) (2^32) &&
      (SoftRegs.rows ++ Epilogue.rows).any fun u => Nat.beq u.reg r && u.on pc
  | _ => false

noncomputable def valid (pc n : Nat) (d : Src Reg) :=
  (fixedAt pc d).any (fun x => clear x x n) || offset pc n d

noncomputable def safe (pc : Nat) : Instr Reg → Bool
  | .waitLoop _ .cta _ d .parity .. => controlAt pc 8 d
  | .ld .weak (.sp .shared) k ds d => valid pc (k*ds.length) d
  | .st .weak (.sp .shared) k d xs => valid pc (k*xs.length) d
  | _ => true

set_option maxRecDepth 65536 in
set_option maxHeartbeats 9500000 in
theorem checked : (List.range 5309).all (fun pc => safe pc (lineAt pc).2) := by
  decide +kernel

theorem address (H : History c S p f a) (ht : t.1.val=1) (regs : Addresses s)
    (h : valid s.pc n d) : ∃ b, s.val (S.prog.env t) d=some b ∧ clear b b n := by
  rcases Bool.or_eq_true_iff.mp h with base|band
  · cases eq : fixedAt s.pc d with
    | none => rw [eq] at base; contradiction
    | some y => rw [eq] at base; exact ⟨_,fixed_at H ht regs eq,base⟩
  unfold offset at band
  split at band
  · rename_i r j
    cases eq : Band.region r with
    | none => rw [eq] at band; contradiction
    | some b =>
      rw [eq] at band
      simp only [Bool.and_eq_true,Nat.blt_eq,List.any_eq_true,Nat.beq_eq] at band
      obtain ⟨⟨ok,limit⟩,u,hu,rfl,on⟩ := band
      obtain ⟨x,v,range⟩ : ∃ x, s.regs u.reg=some (u.value x) ∧ Band.ok u x := by
        rcases List.mem_append.mp hu with soft|out
        · obtain ⟨x,hx,kn⟩ := regs.soft
          exact ⟨x,kn u soft on,SoftRegs.bands hx _ soft⟩
        obtain ⟨x,hx,kn⟩ := regs.out
        exact ⟨x,kn u out on,Epilogue.bands hx _ out⟩
      simp only [Band.ok,eq,Bool.and_eq_true,Nat.ble_eq] at range
      refine ⟨u.value x+j,?_,?_⟩
      · rw [TState.val,v]
        exact congrArg some (ofInt_add (w:=32) (a:=u.value x) (j:=(j : Int)) (by simp) (by omega))
      simp only [clear,Bool.or_eq_true,Nat.ble_eq] at ok ⊢
      omega
  contradiction

theorem disjoint {k m addr : Nat} {fps : List (List Location)} {fp : List Location}
    (H : History c S p f a) (ht : t.1.val=1)
    (ref : (S.prog.env t).elems (.sp .shared) k m addr = some fps)
    (good : clear addr addr (k*m)) (mem : fp ∈ fps)
    {x j} (lo : 2400 ≤ j) (hi : j < 2432) :
    Corr.Fix.Output.atByte x j ∉ fp := by
  intro hit
  obtain ⟨_,_,raw⟩ := Option.bind_eq_some_iff.mp ref
  obtain ⟨i,idx,bytes⟩ := mapM_mem raw _ mem
  obtain ⟨o,h,loc⟩ := mapM_mem bytes _ hit
  have lt := List.mem_range.mp h
  have len := Nat.mul_le_mul_right k (show i+1 ≤ m from List.mem_range.mp idx)
  rw [Nat.succ_mul,Nat.mul_comm m] at len
  obtain ⟨_,_,eq⟩ := window H ht (.inl rfl) loc
  simp [Corr.Fix.Output.atByte] at eq
  simp only [clear,Bool.or_eq_true,Nat.ble_eq] at good
  omega

end Lachesis.FA4SplitContext.Tile.Input.Padding
#print axioms Lachesis.FA4SplitContext.Tile.Input.Padding.checked
