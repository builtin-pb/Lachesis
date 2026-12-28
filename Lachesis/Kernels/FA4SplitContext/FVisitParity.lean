import Kernels.FA4SplitContext.FVisitControl
import Kernels.FA4SplitContext.FRotate

/-! # The five parity registers

The release increments the ordinal. The machine changes its bit a
little later, after a second wait and an election in the loader.
The interval between those operations is represented by `delay`.
-/
namespace Lachesis.FA4SplitContext.Tile.Visit
open Front Flow
open Dispatch (Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {n w : Nat}

def bits : List Live :=
  [⟨303,358,365,id⟩,⟨850,973,977,fun _ => 0⟩,⟨854,977,1319,id⟩,
   ⟨1358,1577,2159,id⟩,⟨1855,2375,3315,id⟩,⟨3152,3510,5306,id⟩]

def bit (pc n : Nat) := (n + if delay pc then 1 else 0)%2
def bump (pc n : Nat) := if last.contains pc then n+1 else n

set_option maxRecDepth 65536
set_option maxHeartbeats 6400000

private theorem steady : (List.range 5309).all (fun pc =>
    toggle.contains pc || Live.check bits pc (lineAt pc).2) = true := by decide +kernel

private theorem born : bits.all (fun d => Nat.ble d.hi 5309 &&
    !delay (d.lo-1) && Live.birth bits 0 d &&
    (List.range 16).all (fun w => !allowed w true (region (d.lo-1)))) = true := by
  decide +kernel

private theorem toggleOK : toggle.all (fun pc => !last.contains pc &&
    (List.range 2).all (fun x => Live.rotates bits pc x ((x+1)%2))) = true := by
  decide +kernel

theorem bits_seed (pc : s.pc = 31) : Live.Known bits (bit s.pc 0) s := by
  intro d hd active
  rw [pc] at active
  have no : bits.all (fun b => !b.on 31) = true := by decide +kernel
  have bad := List.all_eq_true.mp no d hd
  rw [active] at bad
  contradiction

theorem used (pc n : Nat) :
    decide (0 < bump pc n) = (last.contains pc || decide (0 < n)) := by
  unfold bump
  split <;> simp_all

theorem bits_step (H : History c S p f a) (ht : t.1.val = 1)
    (step : Next (S.prog.env t) s r z) (b : body s.pc) (le : s.pc < 5309) (lt : z.pc < 5309)
    (hw : w < 16) (ok : allowed w (decide (0 < n)) (region s.pc))
    (k : Live.Known bits (bit s.pc n) s) :
    Live.Known bits (bit z.pc (bump s.pc n)) z := by
  obtain ⟨_,initial,final⟩ := motion H ht step le lt
  have cap (d) (hd : d ∈ bits) : d.hi ≤ 5309 := by
    have data := List.all_eq_true.mp born _ hd
    simp only [Bool.and_eq_true,Nat.ble_eq] at data
    exact data.1.1.1
  by_cases rot : toggle.contains s.pc
  · have cert := List.all_eq_true.mp toggleOK s.pc (by simpa using rot)
    obtain ⟨h,update⟩ := Bool.and_eq_true_iff.mp cert
    have neq : last.contains s.pc = false := by rwa [Bool.not_eq_true'] at h
    have lo : 31 ≤ s.pc := by
      simp only [body,Nat.ble_eq,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq] at b
      omega
    have test := List.all_eq_true.mp update (bit s.pc n) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    have eq : bit z.pc (bump s.pc n) = (bit s.pc n + 1)%2 := by
      rw [bit,final,bump,bit]
      simp only [rot,neq,delay,Bool.false_or,Bool.true_or,Bool.not_true,Bool.and_false,Bool.false_eq_true,↓reduceIte]
      omega
    rw [eq]
    exact (Live.rotate H ht test cap lo k step).2
  have eq : bit z.pc (bump s.pc n) = bit s.pc n := by
    rw [bit,final,bump,bit]
    by_cases g : last.contains s.pc
    · simp only [g,initial g,Bool.true_or,Bool.false_eq_true,↓reduceIte]
      omega
    simp only [if_neg g, Bool.eq_false_iff.mpr g, Bool.eq_false_iff.mpr rot,Bool.not_false,Bool.and_true,Bool.false_or,Bool.false_eq_true,↓reduceIte]
  rw [eq]
  have cert := List.all_eq_true.mp steady _ (List.mem_range.mpr le)
  refine Live.keep H ht ((Bool.or_eq_true_iff.mp cert).resolve_left rot) ?_ b k step
  intro d hd
  refine ⟨cap _ hd,fun start => ?_⟩
  have data := List.all_eq_true.mp born _ hd
  simp only [Bool.and_eq_true,start,Nat.add_sub_cancel,Bool.not_eq_true'] at data
  have zero : n = 0 := by
    by_contra ne
    have no := List.all_eq_true.mp data.2 _ (List.mem_range.mpr hw)
    simp [show 0 < n by omega] at ok
    simp [ok] at no
  simp only [bit,zero,data.1.1.2,Bool.false_eq_true,↓reduceIte]
  exact data.1.2

end Lachesis.FA4SplitContext.Tile.Visit
