import Proofs.Kit.Matrix.Cells

/-!
# Shared operands of a multiply

The address enumeration is the one in `Env.mmaReads`. A descriptor can be checked independently of the launching CTA. Once its addresses are resolved, pair the two operand footprints with their model tags and, when accumulating, append the output cells as the final operand.
-/

namespace Lachesis

def Desc.offsets (dc : Desc) (k : MmaKind) (tr : Bool) (m : Nat) : List Nat :=
  (List.range m).flatMap fun r => (List.range (k.k * k.bits / 8 / k.bytes)).flatMap fun j =>
    (List.range k.bytes).map fun b => dc.address tr k.bytes r j + b

/-- The bytes of a descriptor's elements, those of any columns among them. -/
theorem Desc.offsets_sub {dc : Desc} {k : MmaKind} {tr : Bool} {m : Nat} (P : Nat → Bool) :
    ((List.range m).flatMap fun r => ((List.range (k.k * k.bits / 8 / k.bytes)).filter P).flatMap fun j =>
      (List.range k.bytes).map fun b => dc.address tr k.bytes r j + b) ⊆ dc.offsets k tr m := by
  intro a h
  simp only [Desc.offsets, List.mem_flatMap, List.mem_filter] at h ⊢
  obtain ⟨r, hr, j, ⟨hj, _⟩, h⟩ := h
  exact ⟨r, hr, j, hj, h⟩

namespace Front

variable {R L : Type} {env : Env R L} {x : Mma} {as bs ds : List L}

/-- The mutable address spaces here start at zero within each CTA's window. -/
def shared_operand (env : Env R L) (k : MmaKind) (u : Nat) (tr : Bool) (m : Nat) (fp : List L) : Prop :=
  ∃ dc, Desc.of u = some dc ∧ (dc.offsets k tr m).mapM (env.locate (.sp .shared) 1) = some fp

def inputFP (aTmem acc : Bool) (as bs ds : List L) : List (List L × AsyncOperand) :=
  (as, if aTmem then .tmem else .src) :: (bs,.src) :: (if acc then [(ds,.acc)] else [])

/-- An A in Tensor Memory of 128 rows on one CTA is read in every lane, as `Env.span` lists them. -/
theorem lanes_all (hm : x.m = 128) :
    (if x.splitD 1 then List.range tmemLanes else (List.range x.m).map x.dRow) = List.range tmemLanes := by
  split
  · rfl
  · rw [hm, show x.dRow = id by funext r; simp [Mma.dRow, hm], List.map_id]

/-- A in Tensor Memory occupies D's row lanes. For a split D this
reduces to the full 128 × 8 span, including both halves. -/
theorem mmaReads_at (hw : env.window = 0) (hsc : x.scales = none) (hk : x.kind.block = none)
    (ha : if x.aTmem then
            let lanes := if x.splitD 1 then List.range tmemLanes else (List.range x.m).map x.dRow
            (lanes.flatMap fun r => (List.range 8).map (tmemAt x.a r)).mapM (env.locate (.sp .tmem) 1) = some as
          else shared_operand env x.kind x.a x.transA x.m as)
    (hb : shared_operand env x.kind x.b x.transB x.n bs)
    (hd : env.mmaCells x = some ds) (hne : ds ≠ []) :
    env.mmaReads x = some (inputFP x.aTmem x.accumulate as bs ds) := by
  obtain ⟨db,eb,hb⟩ := hb
  have hn : ds.isEmpty = false := by cases ds <;> simp_all only [ne_eq, not_true_eq_false, List.isEmpty_cons]
  unfold Desc.offsets at hb
  simp only [Env.mmaReads, MmaKind.filled hk, List.getElem?_cons_zero, List.length_singleton, Nat.div_one, Side.own, hw,
    Nat.zero_add, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, eb, Option.bind_some, hb, Option.map_some,
    hd, hn, hsc, Bool.false_eq_true, ↓reduceIte]
  cases h : x.aTmem with
  | false =>
    rw [h, ite_eq_right (by decide : ¬ false = true)] at ha
    obtain ⟨da,ea,ha⟩ := ha
    unfold Desc.offsets at ha
    rw [ea, Option.bind_some, ha]
    cases x.accumulate <;> rfl
  | true =>
    rw [h, ite_eq_left rfl] at ha
    rw [ha, Option.bind_some, mapM_some_self]
    cases x.accumulate <;> rfl

end Front

end Lachesis
