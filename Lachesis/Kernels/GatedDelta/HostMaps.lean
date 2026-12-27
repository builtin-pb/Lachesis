import Kernels.GatedDelta.Code
import Kernels.GatedDelta.HostArith
import Mathlib.Tactic.FinCases

/-! # The four workspace descriptors

Use the contract's own maps, indexed in their parameter order. An edit of any field except the token count preserves the whole map. Even before identifying the loaded end, the output's new count lies in the representable interval.
-/

namespace Lachesis.GatedDelta
open Front

/-- Index in the four maps, in parameter order. -/
def tensor (j : Fin 4) : Arr := [Arr.q, .key, .v, .out][j.val]
def mapParam (j : Fin 4) : Nat := [5, 7, 9, 13][j.val]
def view (k : KLaunch) (j : Fin 4) (n : Nat) : Tmap := (maps k n)[j.val].2

theorem view_mem (k : KLaunch) (j : Fin 4) (n : Nat) :
    (paramGeneric + slotSize * (mapParam j + 1), view k j n) ∈ maps k n := by
  have h := List.getElem_mem (l := maps k n) (n := j.val) (by exact j.isLt)
  fin_cases j <;> exact h

theorem view_width {k : KLaunch} {j : Fin 4} {n : Nat} {ax : Axis}
    (ha : (view k j n).axes.head? = some ax) : ax.stride = 2 := by
  have h : (view k j n).axes.head? = some ⟨128, 2, 64, 1⟩ := by fin_cases j <;> rfl
  rw [h] at ha
  cases ha
  rfl

theorem view_base (k : KLaunch) (j : Fin 4) (n : Nat) : (view k j n).base = (tensor j).addr k := by
  fin_cases j <;> rfl

theorem view_align (k : KLaunch) (j : Fin 4) (n : Nat) : (view k j n).align = 16 := by
  fin_cases j <;> rfl

/-- Operands of the ten field replacements in program order. -/
def fields (k : KLaunch) (j : Fin 4) (n : Nat) : List (MapField × Nat) :=
  [(.address, (tensor j).addr k), (.dim 0, 128), (.dim 1, n),
   (.stride 0, if j.val < 2 then 4096 else 8192), (.dim 2, if j.val < 2 then 16 else 2),
   (.stride 1, 256), (.dim 3, if j.val < 2 then 1 else 16),
   (.stride 2, if j.val < 2 then 0 else 512), (.dim 4, 1), (.stride 3, 0)]

theorem view_set {k : KLaunch} {j : Fin 4} {old n v : Nat} {f : MapField}
    (hv : (f, v) ∈ fields k j n) (hn : n < 2 ^ 32) :
    (view k j old).set f v = some (view k j (if f = .dim 1 then n else old)) := by
  simp only [fields, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hv
  rcases hv with h | h | h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h
  · have ha : (tensor j).addr k < 2 ^ 64 := by
      unfold Arr.addr
      exact Nat.mod_lt _ (by decide)
    rw [Tmap.set, Nat.mod_eq_of_lt ha]
    fin_cases j <;> rfl
  · have hp : (view k j old).pack = 1 := by fin_cases j <;> rfl
    simp only [Tmap.set, ↓reduceIte, hp, one_dvd, Nat.div_one]
    fin_cases j <;> rfl
  · rw [Tmap.set, Nat.mod_eq_of_lt hn]
    simp only [show ¬(1 : Nat) = 0 by decide, ↓reduceIte, one_dvd, Nat.div_one]
    fin_cases j <;> rfl
  all_goals simp [Tmap.set]; fin_cases j <;> rfl

namespace Setup
variable {k : KLaunch} {d : KDecoded} (s : Setup k d)
include s

theorem view_reads (t : Thread k) (j : Fin 4) {n : Nat} (hn : 0 < n) (ht : n ≤ T k) :
    (env k d t).Reads (view k j n) := by
  obtain _ | n := n
  · omega
  · exact s.host.encoded n ht (paramGeneric + slotSize * (mapParam j + 1), view k j (n+1)) (view_mem k j (n+1))

theorem view_alloc (t : Thread k) (j : Fin 4) (n : Nat) :
    ((env k d t).locate (.sp .global) (view k j n).align (view k j n).base).isSome := by
  have hm := s.admits.maps _ (s.host.maps.symm ▸ view_mem k j (T k))
  have h := hm.2.2
  dsimp only at h
  rw [s.global, view_base, view_align]
  rwa [view_base, view_align] at h

/-- The host bits for each map are the whole corresponding parameter. -/
theorem view_initial (j : Fin 4) : k.mapOf (k.arg (mapParam j)) = some (view k j (T k)) := by
  have hm := s.admits.maps _ (s.host.maps.symm ▸ view_mem k j (T k))
  obtain ⟨q, n, hmem, hl, hh, hmap⟩ := hm.2.1
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hmem
  rw [List.getElem_zip] at he
  have hq : d.params[i]? = some q := by
    rw [List.getElem?_eq_getElem (h := (by rw [List.length_zip] at hi; omega : i < d.params.length))]
    exact congrArg some (congrArg Prod.fst he)
  have ha : n = k.arg i := by
    simp only [KLaunch.arg, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (h := (by rw [List.length_zip] at hi; omega : i < k.args.length)), Option.getD_some]
    exact (congrArg Prod.snd he).symm
  rw [s.params] at hq
  have hi' : i < 31 := (List.getElem?_eq_some_iff.1 hq).1
  obtain ⟨hqbase, -, -, hqsize⟩ := par_shape i hi' q hq
  dsimp only [slotSize] at hl hh hmap
  have hidx : i = mapParam j := by omega
  subst i
  have hsz : q.size = 128 := by
    fin_cases j <;> cases hq <;> rfl
  have hs : (k.arg (mapParam j)).field 0 128 = k.arg (mapParam j) := by
    rw [← hsz]
    exact KLaunch.field_arg s.admits (s.params.symm ▸ hq)
  rw [ha, show paramGeneric + 2 ^ 18 * (mapParam j + 1) - paramGeneric - q.base = 0 by omega] at hmap
  have hp : (2 : Nat)^1024 = 256^128 := by rw [show (256 : Nat) = 2^8 by decide, ← pow_mul]
  rw [Nat.field, pow_zero] at hs
  rwa [bits, Nat.mul_zero, pow_zero, hp, hs] at hmap

/-- The clamp on the output's end is valid even if a load has an arbitrary 32-bit value. -/
theorem clamp {a b n : Nat} (ea : b = AluOp.apply (.max 32 true) [a, 1])
    (eb : n = AluOp.apply (.min 32 true) [b, T k]) :
    0 < n ∧ n ≤ T k ∧ (0 < a → a ≤ T k → n = a) := by
  have := s.host.batch
  have := s.batch_le
  have := s.total_le
  have ha : b = if toInt 32 a < 1 then 1 else a % 2 ^ 32 := by
    rw [ea]
    simp [AluOp.apply, Cmp.on, Cmp.test, show toInt 32 1 = 1 by decide]
  have hb : n = if toInt 32 (T k) < toInt 32 b then T k % 2 ^ 32 else b % 2 ^ 32 := by
    rw [eb]
    simp [AluOp.apply, Cmp.on, Cmp.test]
  have ha1 : 0 < b ∧ b < 2 ^ 31 := by
    unfold toInt at ha
    split_ifs at ha <;> omega
  rw [signed_nat (by omega), signed_nat ha1.2, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hb
  refine ⟨by split at hb <;> omega, by split at hb <;> omega, ?_⟩
  intro h1 h2
  rw [signed_nat (by omega), Nat.mod_eq_of_lt (by omega)] at ha
  split_ifs at ha hb <;> omega

end Setup
end Lachesis.GatedDelta
