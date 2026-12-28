import Kernels.SpeculativeTree.FinePhaseAllow
import Kernels.SpeculativeTree.FineFront
import Kernels.SpeculativeTree.ChunkPermit

/-! # Replies at the selected chunk -/

namespace Lachesis.SpeculativeTree.Fine
open Front
open FinalShared (dynName scalarName read)
open CoarseStage (best pref crossing)
open Chunk (weights base arrayIndex fourRead tokens)
variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  {x : Batch} {c y : Nat}

/-- The four-byte scalar load reads its phase's value for that object and offset.
Parameters and vector instructions have different frames. -/
def scalarAllow (expected : String → Nat → Option Nat) (r : Record) :=
  match r.own with
  | [[.acc ⟨(_, .byte name (some _) off) :: _,.read .weak .ret v⟩]] =>
    ∀ a, expected name off = some a → v = Val.num a
  | _ => True

theorem scalarOK {expected : String → Nat → Option Nat} {name : String} {off a : Nat}
    (h : expected name off = some a) (v : Val) :
    scalarAllow expected (read (S:=S) t name off v) ↔ v = .num a := by
  change (∀ b, expected name off = some b → v = .num b) ↔ _
  simp [h]

theorem scalarParam (expected : String → Nat → Option Nat) (p : Var) (v : Nat) :
    scalarAllow expected (argumentRead (S:=S) t.1 p 0 p.size (.num v)) := by
  generalize p.size = m
  cases m <;> simp [scalarAllow,argumentRead,paramBytes,List.range_succ_eq_map]

def selectValues (x : Batch) (b c y : Nat) (name : String) (off : Nat) : Option Nat :=
  if name = scalarName 2 ∧ off = 0 then some ((crossing x b).getD (2^32-1))
  else if name = scalarName 1 ∧ off = 0 then some (pref x b c)
  else if name = scalarName 0 ∧ off = 0 then some y
  else if name = dynName ∧ off = 2052 then some (best x b c)
  else none

def reduceSites (x : Batch) (b c w pc : Nat) :=
  if pc < 389 then some fun l => subtotal (weights x b) c ((pc-363)/4) (32*w+l)
  else none

def frontLoad (x : Batch) (t : S.Thread) (c y : Nat) (r : Record) :=
  let b := t.2.1.val
  let u := t.2.2.val
  match r.own with
  | [[_,_,_,_]] =>
    ∀ a, a = Tensor.target ∨ a = Tensor.draft → ∀ f,
      r = fourRead (S:=S) x t a (arrayIndex x b c u) f → ∀ i < 4, f i = tokens x b c u a i
  | _ => scalarAllow (selectValues x b c y) r

def frontAllow (x : Batch) (t : S.Thread) (c y : Nat) :=
  checkOffers (reduceSites x t.2.1.val c (t.2.2.val/32)) (frontLoad (S:=S) x t c y)

theorem selectedOK : SelectedWord (S:=S) x t (frontAllow (S:=S) x t c y) := by
  intro v
  exact scalarOK (expected:=selectValues x t.2.1.val c y) (t:=t) (name:=scalarName 2)
    (off:=0) rfl v

theorem frontOK (H : History S programs n calls) (ht : t.1.val%3 = 2)
    (hc : c < (calls (t.1.val/3)).chunks) :
    let x := calls (t.1.val/3)
    FrontReads (S:=S) x t c y (frontAllow (S:=S) x t c y) := by
  intro x
  let expected := selectValues x t.2.1.val c y
  refine ⟨selectedOK,fun p v => scalarParam (t:=t) expected p v,?_,?_,?_⟩
  · let b := t.2.1.val
    let u := t.2.2.val
    intro active a ha f
    have ⟨hb,hu⟩ := (H.thread_lt t).2.2 ht
    change (∀ a', a' = Tensor.target ∨ a' = Tensor.draft → ∀ g,
      fourRead (S:=S) x t a (arrayIndex x b c u) f =
        fourRead (S:=S) x t a' (arrayIndex x b c u) g →
          ∀ i < 4, g i = tokens x b c u a' i) ↔ _
    constructor
    · exact fun h => h a ha f rfl
    intro h a' ha' g e i hi
    obtain ⟨rfl,eq⟩ := Chunk.four_inj H ha ha'
      (Chunk.index_lt (H.inputs t.1) hb hc hu active ha)
      (Chunk.index_lt (H.inputs t.1) hb hc hu active ha') e
    exact (eq i hi).symm.trans (h i hi)
  · exact ⟨fun v => scalarOK (expected:=expected) (t:=t) (name:=scalarName 1) (off:=0) rfl v,
      fun v => scalarOK (expected:=expected) (t:=t) (name:=dynName) (off:=2052) rfl v,
      fun v => scalarOK (expected:=expected) (t:=t) (name:=scalarName 0) (off:=0) rfl v⟩
  · exact ⟨fun k hk => checkedOffers (by interval_cases k <;> rfl),checkedBar rfl⟩

end Lachesis.SpeculativeTree.Fine
