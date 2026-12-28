import Kernels.GatedDelta.ProductCells
import Proofs.Kit.Matrix.Operands

/-! # The two matrix operands and optional accumulator -/

namespace Lachesis.GatedDelta.Slice
open Front

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {x : Slice}

private theorem trivial_map {α : Type} : ∀ xs : List α, xs.mapM some = some xs
  | [] => rfl
  | a::xs => by rw [List.mapM_cons,trivial_map xs]; rfl

private theorem operands {e : Env Reg Loc} {u : Mma} {A B D : List Loc}
    (hk : u.kind = .f16) (ha : u.atype = 1) (hb : u.btype = 1)
    (hsc : u.scales = none) (hm : u.aTmem = true → u.m = 128)
    (hA : if u.aTmem then e.span u.a tmemLanes 8 = some A else panel e u.a u.transA u.m = some A)
    (hB : panel e u.b u.transB u.n = some B)
    (hD : e.mmaCells u some 1 0 = some D) (hne : D.isEmpty = false) :
    e.mmaReads u [.own] 0 = some ([(A, if u.aTmem then .tmem else .src), (B, .src)] ++
      if u.accumulate then [(D, .acc)] else []) := by
  unfold panel at hA hB; unfold Env.span at hA
  unfold Env.mmaReads
  cases ht : u.aTmem <;>
    simp only [List.getElem?_cons_zero,ht,hsc,hk,ha,hb, Option.bind_eq_bind, Option.bind_some,
      List.length_singleton, Nat.div_one, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      List.mapM_cons, List.mapM_nil, Option.pure_def, hD, hne,
      show MmaKind.f16.k * 16 / 8 / 2 = 16 from rfl,
      show MmaKind.f16.k * 16 / 32 = 8 from rfl, show MmaKind.f16.bytes = 2 from rfl,
      show MmaKind.f16.bits = 16 from rfl, show MmaKind.f16.width 1 = 16 from rfl] at hA ⊢ <;>
    simp only [hA,hB,ht,fun h => lanes_all (x := u) (hm h),Option.map_some,Option.bind_some,trivial_map] <;>
    cases u.accumulate <;> rfl

theorem Fits.read (hf : x.Fits) (h : Setup k d) :
    (env k d t).mmaReads x.op [.own] 0 = some (x.reads t.1) := by
  refine operands rfl (by unfold op; cases x.shape <;> rfl)
    (by unfold op; cases x.shape <;> rfl) rfl
    (by unfold op fromTensor; cases x.shape <;> first | exact fun _ => rfl | exact fun h => nomatch h) ?_ ?_ hf.write (nonempty x _)
  · have ha := hf.2.1
    unfold op aCells a
    cases ht : x.fromTensor <;> simp only [ht,Bool.false_eq_true,↓reduceIte] at ha ⊢
    · have hs : x.shape = .square := by simpa [fromTensor] using ht
      rw [hs]
      exact panel_at h ha.1 ha.2 rfl
    · exact locate_span k d t.1 t.2 (Nat.le_refl _) ha
  · exact panel_at h hf.2.2.1 hf.2.2.2 (by unfold op; cases x.shape <;> rfl)

end Lachesis.GatedDelta.Slice
#print axioms Lachesis.GatedDelta.Slice.Fits.read
