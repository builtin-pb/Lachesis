import Kernels.MegaMoe.Still
import Kernels.MegaMoe.Tasks
import Proofs.Kit.Input

/-! # What the loads of parameters give -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- A load of parameter `j`'s `w` bytes from byte `o` into register `x`. -/
structure ParLd (p j o w x : Nat) : Prop where
  form : ∃ a, line p = (none, .ld .weak (.sp .param) w [x] a) ∧ isAt p a [] (fun _ _ _ _ => 2 ^ 18 * (j + 1) + o) = true
  low : 24 ≤ p ∧ 0 < w ∧ o % w = 0 ∧ ∃ v, pars[j]? = some v ∧ o + w ≤ v.size ∧ v.align % w = 0

theorem p117 : ParLd 117 3 0 8 103 := ⟨⟨_, rfl, by decide +kernel⟩, by decide, by decide, by decide, _, rfl, by decide, by decide⟩
theorem p248 : ParLd 248 2 0 4 173 := ⟨⟨_, rfl, by decide +kernel⟩, by decide, by decide, by decide, _, rfl, by decide, by decide⟩
theorem p300 : ParLd 300 3 584 4 214 := ⟨⟨_, rfl, by decide +kernel⟩, by decide, by decide, by decide, _, rfl, by decide, by decide⟩
theorem p312 : ParLd 312 3 584 4 222 := ⟨⟨_, rfl, by decide +kernel⟩, by decide, by decide, by decide, _, rfl, by decide, by decide⟩
theorem p876 : ParLd 876 1 0 8 664 := ⟨⟨_, rfl, by decide +kernel⟩, by decide, by decide, by decide, _, rfl, by decide, by decide⟩
theorem p5421 : ParLd 5421 3 584 4 4940 := ⟨⟨_, rfl, by decide +kernel⟩, by decide, by decide, by decide, _, rfl, by decide, by decide⟩
theorem p5427 : ParLd 5427 2 0 4 4945 := ⟨⟨_, rfl, by decide +kernel⟩, by decide, by decide, by decide, _, rfl, by decide, by decide⟩
theorem p5448 : ParLd 5448 0 0 8 4963 := ⟨⟨_, rfl, by decide +kernel⟩, by decide, by decide, by decide, _, rfl, by decide, by decide⟩

/-- **A parameter's load gives its number.** -/
theorem World.param {p j o w x : Nat} (P : ParLd p j o w x) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hd : W.Done t i) (hp : W.Past t i) (hpc : W.pc t i = p) : (W.st t (i + 1)).regs x = some ((k.arg j).field o w) := by
  obtain ⟨⟨a, hl, ha⟩, h24, h0, how, v, hv, hvs, hva⟩ := P
  have hr : (W.runs t)[i]? = some (W.runs t)[i] := List.getElem?_eq_getElem hi
  have N := W.nx hr
  have hl' : line (W.st t i).pc = _ := (congrArg line hpc).trans hl
  have e1 := val hi hp hpc h24 _ _ ha (fun _ => rfl)
  obtain ⟨-, hvn, -⟩ := par_get hv
  have hb : (env k d t).elems (.sp .param) w 1 (2 ^ 18 * (j + 1) + o) = some [(List.range w).map fun q => .byte v.name none (o + q)] := by
    have := W.set.par t v hv (o := o) (al := w * 1) (by omega) (by rw [Nat.mul_one]; exact how) (by rw [Nat.mul_one]; exact hva)
    simp only [Env.elems, this, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some, List.range_one, List.mapM_cons, List.mapM_nil]
    rw [mapM_all (g := fun q => .byte v.name none (o + q)) fun q hq => ?_]
    · rfl
    · rw [List.mem_range] at hq
      have := W.set.par t v hv (o := o + q) (al := 1) (by omega) (Nat.mod_one _) (Nat.mod_one _)
      rw [show 2 ^ 18 * (j + 1) + o + 0 * w + q = 2 ^ 18 * (j + 1) + (o + q) by omega, this, hvn]
  have hvd : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
    obtain ⟨q, hq⟩ : ∃ q, (Instr.ld .weak (.sp .param) w [x] a).step (env k d t) (W.st t i) ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all = some q := by
      simp only [Instr.step, loadStep, e1, Option.bind_eq_bind, Option.bind_some, List.length_singleton, hb, Option.pure_def]
      exact ⟨_, rfl⟩
    exact N.takes (N.valid_of hl' hq)
  obtain ⟨v1, ls, u, pk, h1, h2, h3, h4⟩ := N.rec_ld hl' hvd
  rw [e1] at h1; cases h1
  rw [List.length_singleton, hb] at h2; cases h2
  obtain ⟨e, he⟩ := hd ((own_of hr).2 (by rw [h3]; rfl) : ownAt W.runs t i 0 0 = some (.acc ⟨(List.range w).map fun q => .byte v.name none (o + q), .read .weak .ret (u 0)⟩))
  obtain ⟨y, h5, h6⟩ := load_of_inits W.he W.ha he (a := k.arg j / 256 ^ o) (fun q l hq => by
      rw [List.getElem?_map, Option.map_eq_some_iff] at hq
      obtain ⟨q', hq', rfl⟩ := hq
      obtain ⟨hq1, hq2⟩ := List.getElem?_eq_some_iff.1 hq'
      simp only [List.getElem_range] at hq2; subst hq2
      rw [KLaunch.init_arg W.set.admits (by rw [W.set.params]; exact W.set.par_names) (by rw [W.set.params]; exact hv), Nat.div_div_eq_div_mul, pow_add])
    (fun w' l hrf => by
      have hin := (W.ha.wf.rf_wf _ _ _ hrf).2.2.2
      simp only [Exec.In, Exec.fp, he] at hin
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 (show l ∈ (List.range w).map fun q => Loc.byte v.name none (o + q) from hin)
      exact par_init hrf)
  rw [h4]
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil, TState.adv, set_regs, ite_true, Option.some.injEq, h5, Val.loaded]
  rw [List.length_map, List.length_range] at h6
  rw [show 2 ^ (8 * w) = 256 ^ w by rw [pow_mul]; norm_num, h6]; rfl
end Lachesis.MegaMoe
