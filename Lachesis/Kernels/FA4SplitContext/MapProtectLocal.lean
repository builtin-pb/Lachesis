import Kernels.FA4SplitContext.MapProtectWrite
import Kernels.FA4SplitContext.CScanLocal
import Kernels.FA4SplitContext.FWindow
import Kernels.FA4SplitContext.FBarClear

/-! # Forward instruction footprints, independent of all earlier data
Track the two possible global write opcodes beside the atom, and the
unique opcode that can create a fresh mbarrier. A unit, even on an
untrusted suffix, can modify only local storage. -/
namespace Lachesis.FA4SplitContext.Tile.Effect
open Front Flow Exec
open Dispatch (Location Record)
open CScan (localLoc)
variable {S : Launches} {t : S.Thread} {c : FA4SplitContext.Call} {p f a : Launched}
  {s z : State} {r : Record} {i : Instr Reg} {l : Location}
  {mask n al : Nat}

def external : Instr Reg → Bool
  | .atom .. => true
  | i => MapProtect.modifies i

def fresh : Instr Reg → Bool
  | .mbInit .. => true
  | _ => false

def Own (S : Launches) (i : Instr Reg) (st : List (List (Ev Location))) : Prop :=
  ∀ b, Ev.acc b ∈ st.flatten →
    (∀ cap, b.op = .fresh cap → fresh i) ∧
    (b.op.writes → ∀ l ∈ b.fp, localLoc S l ∨ external i)

def OK (S : Launches) (i : Instr Reg) (r : Record) : Prop :=
  Own S i r.own ∧ ∀ us ∈ r.unit, ∀ b ∈ us, b.op.writes → ∀ l ∈ b.fp, localLoc S l

theorem OK.failed (h : OK S i r) : OK S i r.fail := by
  simpa [OK,Own,StepOut.fail] using h

theorem OK.nil : OK S i ⟨[],[]⟩ := by simp [OK,Own]

theorem meet (t : S.Thread) (m n : Nat) :
    localLoc S ((S.prog.env t).meet m n) := by
  rw [History.meet]
  intro h
  have e := (Launches.space_byte t.1 (.meet t.2.1.val (t.2.2.val/32) m n)).symm.trans h
  cases e

theorem bar (t : S.Thread) (b : BarId) :
    localLoc S ((S.prog.env t).bar b) := by
  have eq : (S.prog.env t).bar b = (some t.1.val,.bar t.2.1.val b) := by
    rw [Launches.env_own,Launches.late]
    split <;> rfl
  rw [eq]
  intro h
  have e := (Launches.space_byte t.1 (.bar t.2.1.val b)).symm.trans h
  cases e

theorem allocation (h : (S.prog.env t).alloc = some l) : localLoc S l := by
  have eq : (S.prog.env t).alloc = (S.launches[t.1].ℓ.env S.launches[t.1].d
        t.2.1.val t.2.2.val).alloc.map (some t.1.val,·) := by
    rw [Launches.env_own,Launches.late]
    split <;> rfl
  rw [eq] at h
  obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨x,y,rfl⟩ := KLaunch.env_alloc hl
  intro bad
  have e := (Launches.space_byte t.1 (.alloc x y)).symm.trans bad
  cases e

theorem wg (h : (S.prog.env t).wg = some l) : localLoc S l := by
  have eq : (S.prog.env t).wg = some (some t.1.val,.wg t.2.1.val (t.2.2.val/128)) := by
    rw [Launches.env_own,Launches.late]
    split <;> rfl
  cases eq.symm.trans h
  intro bad
  have e := (Launches.space_byte t.1 (.wg t.2.1.val (t.2.2.val/128))).symm.trans bad
  cases e

theorem tmem (loc : (S.prog.env t).locate (.sp .tmem) al n = some l) : localLoc S l := by
  rw [History.locate] at loc
  obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp loc
  simp only [KLaunch.locate,Vars.locateIn] at hl
  split at hl
  · cases hl
    intro bad
    have e := (Launches.space_byte t.1 (.cell t.2.1.val (tmemLane n) (tmemCol n))).symm.trans bad
    cases e
  contradiction

theorem span {a m c} {ls : List Location} (mem : (S.prog.env t).span a m c = some ls)
    (hl : l ∈ ls) : localLoc S l := by
  unfold Env.span at mem
  obtain ⟨_,_,loc⟩ := mapM_mem mem l hl
  exact tmem loc

theorem cells {sh pk k a h} {ls : List Location}
    (mem : (S.prog.env t).tcCells sh pk k a h = some ls)
    (hl : l ∈ ls) : localLoc S l := by
  unfold Env.tcCells at mem
  obtain ⟨_,_,loc⟩ := mapM_mem mem l hl
  split at loc
  · exact tmem loc
  contradiction

variable (H : History c S p f a) (ht : t.1.val = 1)
include H ht

theorem shared {w : Win} (hw : w = .sp .shared ∨ w = .cluster)
    (loc : (S.prog.env t).locate w al n = some l) : localLoc S l := by
  obtain ⟨off,_,rfl⟩ := window H ht hw loc
  intro bad
  rw [← ht] at bad
  have e := (Launches.space_byte t.1 (.byte "__dynamic_shmem__0" (some (t.2.1.val,none)) off)).symm.trans bad
  cases e

theorem bytes {w : Win} {k : Nat} {ls : List Location}
    (hw : w = .sp .shared ∨ w = .cluster)
    (mem : (S.prog.env t).bytes w al k n = some ls) :
    ∀ l ∈ ls, localLoc S l := by
  intro l hl
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hl
  exact shared H ht hw ((Env.bytes_get mem).2 j l hj)

end Lachesis.FA4SplitContext.Tile.Effect
