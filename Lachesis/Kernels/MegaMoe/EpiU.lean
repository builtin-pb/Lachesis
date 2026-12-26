import Kernels.MegaMoe.EpiT3
import Kernels.MegaMoe.UnitV
import Kernels.MegaMoe.TaskV
import Kernels.MegaMoe.Trap
import Kernels.MegaMoe.Free

/-! # What reads and writes a byte of the block's shared array

`sm_special` says it of writes; here is the other half, the reads of copies and of the matrix unit, and both together. -/

namespace Lachesis.MegaMoe.Epi
open Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t : Thread k} {ρ : Valuation} {s s' : State} {r : Rec}

/-- **A copy reads its source**, or a map in the device's memory. -/
theorem bulk_rd (h : Setup k d C) (N : Nx (env k d t) ρ s r s') (hv : Valid (env k d t) s r s') {dw sw : Win} {dst src : Src Nat} {sz : Span Nat} {mb : Option (Src Nat)} (hl : line s.pc = (none, .cpBulk dw sw dst src sz mb none false)) {un : List (Access Loc Nat .unit)} (hun : un ∈ r.unit) {b : Access Loc Nat .unit} (hb : b ∈ un) (hw : b.op.writes = false) {c o : Nat} (hm : sm c o ∈ b.fp) :
    ∃ vd vs M ps, s.val (env k d t) dst = some vd ∧ s.val (env k d t) src = some vs ∧ (env k d t).copies s dw sw vd vs M sz = some ps ∧ (M = (env k d t).tmap (if sw = .sp .global then vs else vd) ∨ (env k d t).tmap (if sw = .sp .global then vs else vd) = none ∧ ∃ l, (env k d t).bytes (.sp .global) 128 128 (if sw = .sp .global then vs else vd) = some l) ∧
      ∃ p ∈ ps, ∃ a, p.1 = some a ∧ (env k d t).locate sw 1 a = some (sm c o) := by
  obtain ⟨told, pick, h1⟩ := N.step_of hl hv
  simp only [Instr.step] at h1
  replace h1 := bind_iff.1 h1; obtain ⟨vd, hvd, h1⟩ := h1
  replace h1 := bind_iff.1 h1; obtain ⟨vs, hvs, h1⟩ := h1
  replace h1 := bind_iff.1 h1; obtain ⟨vm, hvm, h1⟩ := h1
  replace h1 := bind_iff.1 h1; obtain ⟨_, -, h1⟩ := h1
  replace h1 := bind_iff.1 h1; obtain ⟨_, -, h1⟩ := h1
  replace h1 := bind_iff.1 h1; obtain ⟨_, -, h1⟩ := h1
  replace h1 := bind_iff.1 h1; obtain ⟨lm, hlm, h1⟩ := h1
  replace h1 := bind_iff.1 h1; obtain ⟨cm, hcm, h1⟩ := h1
  obtain rfl : none = cm := Option.some.inj hcm
  clear hcm
  replace h1 := bind_iff.1 h1; obtain ⟨_, -, h1⟩ := h1
  have h1 := (Prod.mk.inj (Option.some.inj h1)).1
  suffices hS : ∃ M ps, (env k d t).copies s dw sw vd vs M sz = some ps ∧ (M = (env k d t).tmap (if sw = .sp .global then vs else vd) ∨ (env k d t).tmap (if sw = .sp .global then vs else vd) = none ∧ ∃ l, (env k d t).bytes (.sp .global) 128 128 (if sw = .sp .global then vs else vd) = some l) ∧
      ∃ p ∈ ps, ∃ a, p.1 = some a ∧ (env k d t).locate sw 1 a = some (sm c o) by
    obtain ⟨M, ps, a1, a2, a3⟩ := hS; exact ⟨vd, vs, M, ps, hvd, hvs, a1, a2, a3⟩
  obtain ⟨A, hA⟩ : ∃ A, A = if sw = .sp .global then vs else vd := ⟨_, rfl⟩
  rw [← hA] at h1 hlm ⊢
  clear hA
  obtain ⟨M, hM⟩ : ∃ M : Option Tmap, M = (if lm.isSome then (match told.unit 0 0 with | .num n => (env k d t).mapOf n | _ => none) else (env k d t).tmap A) := ⟨_, rfl⟩
  have hlm' : ∀ l ∈ lm, (env k d t).bytes (.sp .global) 128 128 A = some l := by
    intro l hll
    rcases ite_split hlm with ⟨h2, hlm⟩ | ⟨-, hlm⟩
    · cases h3 : (env k d t).bytes (.sp .global) 128 128 A with
      | none => rw [h3] at hlm; cases hlm
      | some l' => rw [h3] at hlm; cases hlm; cases hll; rfl
    · cases hlm; cases hll
  have hM' : M = (env k d t).tmap A ∨ (env k d t).tmap A = none ∧ ∃ l, (env k d t).bytes (.sp .global) 128 128 A = some l := by
    rcases ite_split hlm with ⟨h2, hlm⟩ | ⟨-, hlm⟩
    · rw [Bool.and_eq_true] at h2
      refine .inr ⟨by simpa using h2.2, ?_⟩
      cases h3 : (env k d t).bytes (.sp .global) 128 128 A with
      | none => rw [h3] at hlm; cases hlm
      | some l => exact ⟨l, rfl⟩
    · cases hlm; exact .inl hM
  have h1u := ite_unit h1
  have hrm : ∀ b' ∈ lm.toList.map fun l => (⟨l, .read .weak (.feed (.map A)) (told.unit 0 0)⟩ : Access Loc Nat .unit), sm c o ∉ b'.fp := fun b' hb' hx => by
    obtain ⟨l, h2, rfl⟩ := List.mem_map.1 hb'
    obtain ⟨j, -, h3⟩ := mem_bytes (hlm' l (Option.mem_toList.1 h2)) hx
    exact h.global_ne t h3
  suffices hS : ∃ ps, (env k d t).copies s dw sw vd vs M sz = some ps ∧ ∃ p ∈ ps, ∃ a, p.1 = some a ∧ (env k d t).locate sw 1 a = some (sm c o) by
    obtain ⟨ps, a1, a2⟩ := hS; exact ⟨M, ps, a1, hM', a2⟩
  have hu : ∃ X, r.unit = Option.getD X (((env k d t).dests dw none).map fun _ => lm.toList.map fun l => (⟨l, .read .weak (.feed (.map A)) (told.unit 0 0)⟩ : Access Loc Nat .unit)) ∧
      ∀ us, X = some us → ∀ un ∈ us, ∀ b ∈ un, b.op.writes = false → sm c o ∈ b.fp → ∃ ps, (env k d t).copies s dw sw vd vs M sz = some ps ∧ ∃ p ∈ ps, ∃ a, p.1 = some a ∧ (env k d t).locate sw 1 a = some (sm c o) := by
    refine ⟨_, h1u.symm, fun us hus un hun b hb hbw hl => ?_⟩
    replace hus := bind_iff.1 hus; obtain ⟨ps, hps, hus⟩ := hus
    have hps : (env k d t).copies s dw sw vd vs M sz = some ps := by rw [hM]; exact hps
    replace hus := bind_iff.1 hus; obtain ⟨ls, hls, hus⟩ := hus
    simp only [Env.dests, List.zipIdx_cons, List.zipIdx_nil, List.mapM_cons, List.mapM_nil] at hus
    replace hus := bind_iff.1 hus; obtain ⟨u, hu, hus⟩ := hus
    replace hus := bind_iff.1 hus; obtain ⟨_, hn, hus⟩ := hus
    cases hn; cases hus
    obtain rfl := List.mem_singleton.1 hun
    replace hu := bind_iff.1 hu; obtain ⟨ld, h7, hu⟩ := hu
    replace hu := bind_iff.1 hu; obtain ⟨lf, h8, hu⟩ := hu
    replace hu := bind_iff.1 hu; obtain ⟨sg, h9, hu⟩ := hu
    cases hu
    simp only [List.mem_append] at hb
    rcases hb with ((hb | hb) | hb) | hb
    · exact absurd hl (hrm _ hb)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · obtain ⟨a, h4, h5⟩ := mapM_mem hls _ hl
        obtain ⟨p, h6, h10⟩ := List.mem_filterMap.1 h4
        refine ⟨ps, hps, p, ?_, a, h10, h5⟩
        have h6 := h6; simp at h6; exact h6.1
      · cases hbw
    · cases sg with
      | none => cases hb
      | some x =>
        obtain rfl := List.mem_singleton.1 hb
        cases hvm' : mb with
        | none => rw [hvm'] at hvm; cases hvm; cases h9
        | some mq =>
          rw [hvm'] at hvm
          simp only [Option.mapM_some, Option.bind_eq_bind, Option.map_eq_map, Option.map_eq_some_iff] at hvm
          obtain ⟨m, hm1, rfl⟩ := hvm
          simp only [Option.mapM_some, Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, ite_false, Option.pure_def] at h9
          cases hq : (env k d t).mbar dw m with
          | none => rw [hq] at h9; cases h9
          | some l1 => rw [hq] at h9; cases h9; cases hbw
    · split at hb
      · cases hb
      · obtain rfl := List.mem_singleton.1 hb; cases hbw
  obtain ⟨X, hX, hw2⟩ := hu
  rw [hX] at hun
  cases X with
  | some us => exact hw2 us rfl un hun b hb hw hm
  | none =>
    simp only [Option.getD_none, List.mem_map] at hun
    obtain ⟨_, -, rfl⟩ := hun
    exact absurd hm (hrm _ hb)

/-- The descriptors' rows lie between the epilogue's stores and its magnitudes. -/
def rowsMid (v m : Nat) : Bool := match Desc.of v with
  | some dc => (List.range m).all fun r => (List.range 32).all fun q => Nat.ble (1024 + 37888) (dc.address false 1 r q) && Nat.blt (dc.address false 1 r q) (1024 + 204288)
  | none => false
theorem rows_mid : ((aVals ++ bVals).all fun v => rowsMid v 128) = true := by decide +kernel
def cpMid (v : Nat) : Bool := match Desc.of v with
  | some dc => CpShape.s32x128b.words.all fun (r, j) => Nat.ble (1024 + 37888) (dc.address false 4 r j) && Nat.ble (dc.address false 4 r j + 4) (1024 + 204288)
  | none => false
theorem cps_mid : (cpVals.all cpMid) = true := by decide +kernel
end Lachesis.MegaMoe.Epi
