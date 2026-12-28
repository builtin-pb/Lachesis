import Kernels.FA4SplitContext.MatrixAbsent
import Kernels.FA4SplitContext.MatrixStanding

/-! # Tensor memory origins

One-cell tensor reads are lane loads. The only synchronous writes are
the grant and free, and units that write cells store numbers. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {u : Told} {v : Pick}
  {i k pc x addr n al : Nat} {d : Src Reg} {op : Instr Reg} {y : Ev Location}

def Reserve (op : Op Empty .thread) : Prop :=
  ∃ b n v, op = .rmw .weak (.alloc b n) none v

def Drop (op : Op Empty .thread) : Prop :=
  ∃ side addr n v, op = .rmw .weak (.dealloc side addr n) none v

def running (pc : Nat) :=
  (Nat.ble 2407 pc && Nat.ble pc 2861) || (Nat.ble 2967 pc && Nat.ble pc 3198) ||
  (Nat.ble 3581 pc && Nat.ble pc 3790) || (Nat.ble 3813 pc && Nat.ble pc 4022) ||
  (Nat.ble 4046 pc && Nat.ble pc 4440) || (Nat.ble 4655 pc && Nat.ble pc 5047)

def Hot (pc : Nat) := running pc ∧ (Gate.region pc = 7 ∨ Gate.region pc = 10)

def CellList (ls : List Location) := ∀ l ∈ ls, ∃ x i j, l = (some 1,Loc.cell x i j)

structure Origin (x pc : Nat) (r : Record) : Prop where
  own : ∀ st ∈ r.own, ∀ a, Ev.acc a ∈ st → ∀ c i j,
    (some 1,Loc.cell c i j) ∈ a.fp →
    CellList a.fp ∧ (Reserve a.op ∨ (Drop a.op ∧ x = c ∧ pc = 2162))
  unit : ∀ us ∈ r.unit, ∀ b ∈ us, ∀ c i j,
    (some 1,Loc.cell c i j) ∈ b.fp →
    (b.op.writes → ∃ v, b.op = .write .weak v) ∧
    (∀ v, b = ⟨[(some 1,Loc.cell c i j)],.read .weak (.feed .tmem) v⟩ →
      x = c ∧ i < 128 ∧ j < 512 ∧ Hot pc ∧
      r.own[0]? = some [.issue .tcLd])

theorem Origin.none (h : Absent r) : Origin x pc r := by
  constructor
  · intro st hs a ha c i j mem
    exact (h.own st hs a ha _ mem c i j rfl).elim
  intro us hu b hb c i j mem
  exact (h.unit us hu b hb _ mem c i j rfl).elim

theorem Origin.fail (h : Origin x pc r) : Origin x pc r.fail := by
  constructor
  · intro st hs a ha c i j mem
    rcases List.mem_append.mp hs with hs|hs
    · exact h.own st hs a ha c i j mem
    obtain rfl := List.mem_singleton.mp hs
    simp at ha
  intro us hu b hb c i j mem
  obtain ⟨wr,rd⟩ := h.unit us hu b hb c i j mem
  refine ⟨wr,?_⟩
  intro v hv
  obtain ⟨e,l,m,n,go⟩ := rd v hv
  refine ⟨e,l,m,n,?_⟩
  rw [StepOut.fail,List.getElem?_append_left (List.getElem?_eq_some_iff.mp go).1,go]

theorem located {i j : Nat}
    (loc : (S.prog.env t).locate (.sp .tmem) 1 n = some (some 1,Loc.cell x i j)) :
    t.2.1.val = x ∧ i < 128 ∧ j < 512 := by
  rw [History.locate] at loc
  obtain ⟨l,h,e⟩ := Option.map_eq_some_iff.mp loc
  simp only [KLaunch.locate,Vars.locateIn] at h
  split at h
  · rename_i lim
    cases h
    cases (Prod.mk.inj e).2
    exact ⟨rfl,lim.1,lim.2⟩
  contradiction

end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.located
