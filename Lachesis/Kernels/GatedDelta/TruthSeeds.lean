import Kernels.GatedDelta.TruthEdit

/-! # What a seed does -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

/-- The first of a seed's four words, counted in the map. -/
noncomputable def seedOff (p : Nat) : Nat := match stForm (line p) with | some (_, o) => o % 128 / 8 | none => 0

theorem seeds_map : seedLines.all (fun p => match stForm (line p) with | some (x, o) => Nat.beq x 2303 && Nat.beq (o / 128) (lineMap p) && Nat.beq (o % 32) 0 | none => false) = true := by decide +kernel
theorem seeds_all : (List.finRange 4).all (fun q => (List.range 16).all fun e => seedLines.any fun p => lineMap p == q && Nat.ble (seedOff p) e && Nat.blt e (seedOff p + 4)) = true := by decide +kernel

/-- Word `e` of the parameter of map `q`. -/
def seedWord (k : KLaunch) (q : Fin 4) (e : Nat) : Nat := (k.arg (mapParam q)).field (8 * e) 8

namespace History
variable {H : History k d} {t : Thread k} {n i : Nat} {r : Rec}

theorem seed_rec (hr : (H.runs t)[i]? = some r) (past : H.Past t i) (hp : (H.st t i).pc ∈ seedLines) :
    r.own = [(List.range 4).map fun j => .acc ⟨gl k (work k t.1 (lineMap (H.st t i).pc) + 8 * (seedOff (H.st t i).pc + j)) 8, .write .weak (seedWord k (lineMap (H.st t i).pc) (seedOff (H.st t i).pc + j))⟩] := by
  have s := H.setup
  have hn := (List.getElem?_eq_some_iff.1 hr).1.le
  have T := H.st_tape t
  have hlt := T.lt s hr
  have h1 := List.all_eq_true.1 seeds_form _ hp
  have h2 := List.all_eq_true.1 seeds_map _ hp
  split at h1
  swap
  · cases h1
  rename_i x o hf
  rw [hf] at h2
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h1 h2
  obtain ⟨xs, hl, hxs⟩ := stForm_is hf
  have hoff : seedOff (H.st t i).pc = o % 128 / 8 := by unfold seedOff; rw [hf]
  have b1 := s.work_bounds t.1.isLt (j := lineMap (H.st t i).pc) (lineMap _).isLt
  have b2 := s.below .work
  obtain ⟨⟨rfl, h3⟩, h4⟩ := h2
  have hx := (known_work hn past).get le_rfl rfl 2303 rfl (by rw [Bool.and_eq_true]; exact ⟨Nat.blt_eq.mpr hlt, h1.1.1.2⟩)
  have ea : work k t.1 0 + o = work k t.1 (lineMap (H.st t i).pc) + 8 * (o % 128 / 8) := by unfold work; omega
  have ha : (H.st t i).val (env k d t) (.disp 2303 64 (o : Nat)) = some (work k t.1 (lineMap (H.st t i).pc) + 8 * (o % 128 / 8)) := by
    rw [disp_val hx (by omega), ea]
  have hq : Fin.ofNat 4 (o / 128) = lineMap (H.st t i).pc := Fin.ext (by have := (lineMap (H.st t i).pc).isLt; simp only [Fin.ofNat]; omega)
  have hv : xs.mapM ((H.st t i).val (env k d t)) = some ((List.range 4).map fun j => seedWord k (lineMap (H.st t i).pc) (o % 128 / 8 + j)) := by
    have hg : ∀ j < 4, ∃ a, xs[j]? = some a ∧ (H.st t i).val (env k d t) a = some (seedWord k (lineMap (H.st t i).pc) (o % 128 / 8 + j)) := fun j hj => by
      obtain ⟨a, h5, h6⟩ := seed_reg hn past le_rfl hp hj hf hl
      exact ⟨a, h5, by rw [h6, hq]; rfl⟩
    match xs, hxs with
    | [a0, a1, a2, a3], _ =>
      obtain ⟨_, e0, v0⟩ := hg 0 (by omega); obtain ⟨_, e1, v1⟩ := hg 1 (by omega); obtain ⟨_, e2, v2⟩ := hg 2 (by omega); obtain ⟨_, e3, v3⟩ := hg 3 (by omega)
      cases e0; cases e1; cases e2; cases e3
      simp only [List.mapM_cons, List.mapM_nil, v0, v1, v2, v3]; rfl
  have he : (env k d t).elems (.sp .global) 8 xs.length (work k t.1 (lineMap (H.st t i).pc) + 8 * (o % 128 / 8)) = some ((List.range 4).map fun j => gl k (work k t.1 (lineMap (H.st t i).pc) + 8 * (o % 128 / 8 + j)) 8) := by
    have hb := s.buffer .work
    obtain ⟨_, hl', -⟩ := s.allocAt hb (a := work k t.1 (lineMap (H.st t i).pc) + 8 * (o % 128 / 8)) (al := 8 * 4) (by omega) (by omega) (by decide) (by omega)
    rw [hxs]
    simp only [Env.elems, s.global, hl', Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
    apply mapM_all
    intro j hj
    rw [List.mem_range] at hj
    rw [show work k t.1 (lineMap (H.st t i).pc) + 8 * (o % 128 / 8) + j * 8 = work k t.1 (lineMap (H.st t i).pc) + 8 * (o % 128 / 8 + j) by omega]
    exact (s.gl_get hb (w := 8) (by omega) (by omega)).1
  have hc := T.fetch s hr
  rw [hl] at hc
  obtain ⟨u, z, hst⟩ : ∃ u z, Instr.step (env k d t) (H.st t i) u z (.st .weak (.sp .global) 8 (.disp 2303 64 (o : Nat)) xs) = some (r, H.st t (i + 1)) := by
    rcases T.next hr with hv' | hn
    · exact Flow.took hc rfl hv'
    · exfalso
      have can : Can (env k d t) (H.st t i) (.st .weak (.sp .global) 8 (.disp 2303 64 (o : Nat)) xs) := by
        refine ⟨.all, .all, ?_⟩
        simp only [Instr.step, ha, hv, he, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; exact ⟨_, _, rfl⟩
      obtain ⟨_, _, hz⟩ := can.valid hc rfl
      exact hn.noStep.2 _ _ hz
  simp only [Instr.step, ha, hv, he, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
  obtain ⟨rfl, -⟩ := hst
  have hm : ∀ e, seedWord k (lineMap (H.st t i).pc) e < 18446744073709551616 := fun e => Nat.mod_lt _ (by decide)
  rw [hoff]
  simp [List.range_succ, hm]

end History
end Lachesis.GatedDelta
