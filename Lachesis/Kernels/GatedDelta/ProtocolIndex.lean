import Kernels.GatedDelta.ProtocolScript

/-! # Positions of marked records

Strict rank comparison is equivalent to comparing positions, even with
silent steps and several occurrences of one static instruction. -/

namespace Lachesis.GatedDelta.Protocol
open Front

variable {k : KLaunch} {c w lane : Nat} {elect : Bool}
    {i j a b : Nat} {s t : Tick}
    {α : Type} {mark : α → Option MbOp} {xs : List α} {x : α} {op : MbOp}

private theorem indices (atA : xs[a]? = some x) (tick : mark x = some op) (lt : a < b) :
    ((xs.take a).filterMap mark).length < ((xs.take b).filterMap mark).length := by
  induction xs generalizing a b with
  | nil => simp at atA
  | cons y ys ih =>
    cases b with
    | zero => omega
    | succ b =>
      cases a with
      | zero => cases atA; simp [tick]
      | succ a =>
        have h := ih (a := a) (b := b) atA (by omega)
        cases e : mark y <;> simp [e,h]

theorem AtTick.order (ha : AtTick k c w lane elect mark xs a i s)
    (hb : AtTick k c w lane elect mark xs b j t) (hl : lane < 32) :
    a < b ↔ Earlier i s j t := by
  rw [← script_lt hl ha.spot hb.spot]
  obtain ⟨_,atA,tickA⟩ := ha.item
  obtain ⟨_,atB,tickB⟩ := hb.item
  refine ⟨indices atA tickA, fun h => ?_⟩
  rcases lt_trichotomy a b with lt | rfl | gt
  · exact lt
  · exact (Nat.lt_irrefl _ h).elim
  · exact (Nat.not_lt_of_ge (indices atB tickB gt).le h).elim

theorem AtTick.one (ha : AtTick k c w lane elect mark xs a i s)
    (hb : AtTick k c w lane elect mark xs b i s) (hl : lane < 32) : a = b :=
  le_antisymm (le_of_not_gt ((hb.order ha hl).not.mpr (Earlier.irrefl _ _)))
    (le_of_not_gt ((ha.order hb hl).not.mpr (Earlier.irrefl _ _)))

theorem AtTick.unique (ha : AtTick k c w lane elect mark xs a i s)
    (hb : AtTick k c w lane elect mark xs a j t) : i = j ∧ s = t :=
  Prod.mk.inj (Option.some.inj (ha.spot.symm.trans hb.spot))

/-- Locate each operation of a completed trace. -/
theorem tick_complete (eq : xs.filterMap mark = trace k c w lane elect)
    (mem : listed k c w lane elect i t) : ∃ a, AtTick k c w lane elect mark xs a i t := by
  obtain ⟨n,hn⟩ := List.mem_iff_getElem?.mp (on_script.mpr mem)
  have code : (xs.filterMap mark)[n]? = some (t.op i (GatedDelta.prior k c i)) := by
    rw [eq,script_map,List.getElem?_map,hn]; rfl
  obtain ⟨a,_,y,e,m,l⟩ := from_mark code
  exact ⟨a,⟨y,e,m⟩,by rwa [l]⟩

end Lachesis.GatedDelta.Protocol
