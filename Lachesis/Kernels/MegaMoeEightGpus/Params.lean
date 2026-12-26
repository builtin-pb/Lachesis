import Kernels.MegaMoeEightGpus.Still

/-! # What the loads of parameters give -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem init_par (k : Job) (hk : Setup k C) {j : Nat} {v : Var} (hv : pars[j]? = some v) (b : Nat) : k.prog.init (k.own (.byte v.name none b)) = .num (k.ℓ.arg j / 256 ^ b % 256) := by
  change ((some k.κ.val).bind (k.S.launches[·]?)).elim .leftover (fun g => g.ℓ.init g.d (.byte v.name none b)) = _
  rw [show (some k.κ.val).bind (k.S.launches[·]?) = some k.g from List.getElem?_eq_getElem k.κ.isLt]
  exact KLaunch.init_arg hk.admits (by rw [hk.alone.params]; exact hk.alone.par_names) (by rw [hk.alone.params]; exact hv) b

/-- **A load of `w` bytes of parameter `j` from byte `o` gives its number there**, whatever the address was made of. -/
theorem World.param_at {t : Thread k} {i p j o w x : Nat} {a : Src Nat} (hi : i < (W.runs t).length) (hd : W.Done t i) (hpc : W.pc t i = p) (hl : line p = (none, .ld .weak (.sp .param) w [x] a))
    (e1 : (W.st t i).val (env k t) a = some (2 ^ 18 * (j + 1) + o)) (h0 : 0 < w) (how : o % w = 0) {v : Var} (hv : pars[j]? = some v) (hvs : o + w ≤ v.size) (hva : v.align % w = 0) : (W.st t (i + 1)).regs x = some ((k.ℓ.arg j).field o w) := by
  have hr : (W.runs t)[i]? = some (W.runs t)[i] := List.getElem?_eq_getElem hi
  have N := W.nx hr
  have hl' : line (W.st t i).pc = _ := (congrArg line hpc).trans hl
  obtain ⟨-, hvn, -⟩ := par_get hv
  have hb : (env k t).elems (.sp .param) w 1 (2 ^ 18 * (j + 1) + o) = some [(List.range w).map fun q => k.own (.byte v.name none (o + q))] := by
    have := W.set.par t v hv (o := o) (al := w * 1) (by omega) (by rw [Nat.mul_one]; exact how) (by rw [Nat.mul_one]; exact hva)
    simp only [Env.elems, this, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some, List.range_one, List.mapM_cons, List.mapM_nil]
    rw [mapM_all (g := fun q => k.own (.byte v.name none (o + q))) fun q hq => ?_]
    · rfl
    · rw [List.mem_range] at hq
      have := W.set.par t v hv (o := o + q) (al := 1) (by omega) (Nat.mod_one _) (Nat.mod_one _)
      rw [show 2 ^ 18 * (j + 1) + o + 0 * w + q = 2 ^ 18 * (j + 1) + (o + q) by omega, this, hvn]
  have hvd : Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
    obtain ⟨q, hq⟩ : ∃ q, (Instr.ld .weak (.sp .param) w [x] a).step (env k t) (W.st t i) ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all = some q := by
      simp only [Instr.step, loadStep, e1, Option.bind_eq_bind, Option.bind_some, List.length_singleton, hb, Option.pure_def]
      exact ⟨_, rfl⟩
    exact N.takes (N.valid_of hl' hq)
  obtain ⟨v1, ls, u, pk, h1, h2, h3, h4⟩ := N.rec_ld hl' hvd
  rw [e1] at h1; cases h1
  rw [List.length_singleton, hb] at h2; cases h2
  obtain ⟨e, he⟩ := hd ((own_of hr).2 (by rw [h3]; rfl) : ownAt W.X.all t i 0 0 = some (.acc ⟨(List.range w).map fun q => k.own (.byte v.name none (o + q)), .read .weak .ret (u 0)⟩))
  have hfp : W.H.fp e = (List.range w).map fun q => k.own (.byte v.name none (o + q)) := fp_own_lone he fun l hl => by obtain ⟨q, -, rfl⟩ := List.mem_map.1 hl; infer_instance
  have ini : ∀ q l, ((List.range w).map fun q => k.own (.byte v.name none (o + q)))[q]? = some l → k.prog.init l = .num (k.ℓ.arg j / 256 ^ o / 256 ^ q % 256) := fun q l hq => by
    rw [List.getElem?_map, Option.map_eq_some_iff] at hq
    obtain ⟨q', hq', rfl⟩ := hq
    obtain ⟨hq1, hq2⟩ := List.getElem?_eq_some_iff.1 hq'
    simp only [List.getElem_range] at hq2; subst hq2
    rw [init_par k W.set hv, Nat.div_div_eq_div_mul, pow_add]
  obtain ⟨y, h5, h6⟩ := rv_of_inits W.ha (r := e) (by simp [Exec.Reads, Exec.acc?, he, Op.reads]) hfp (k.ℓ.arg j / 256 ^ o)
    (fun w' l hrf => by
      have hin := (W.ha.wf.rf_wf _ _ _ hrf).2.2.2
      simp only [Exec.In, hfp] at hin
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hin
      exact par_init hrf)
    (fun q l v' w' hq hw => by rw [W.he.initial_value hw]; exact ini q l hq)
    (fun l hl => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hl
      rw [W.he.space]
      change (((some k.κ.val).bind (k.S.launches[·]?)).elim Space.global fun g => g.d.V.spaceOf (.byte v.name none (o + q))).bits = 8
      rw [show (some k.κ.val).bind (k.S.launches[·]?) = some k.g from List.getElem?_eq_getElem k.κ.isLt]
      have hb := KLaunch.init_arg W.set.admits (by rw [W.set.alone.params]; exact W.set.alone.par_names) (i := j) (q := v) (by rw [W.set.alone.params]; exact hv) (o + q)
      exact init_num_bits k.ℓ k.g.d hb)
  have h5 : u 0 = .num y := by rw [← h5]; simp [Exec.rv, Exec.acc?, he, Op.rv?]
  rw [h4]
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil, TState.adv, set_regs, ite_true, Option.some.injEq, h5, Val.loaded]
  rw [List.length_map, List.length_range] at h6
  rw [show 2 ^ (8 * w) = 256 ^ w by rw [pow_mul]; norm_num, h6]; rfl

/-- A load of parameter `j`'s `w` bytes from byte `o` into register `x`. -/
structure ParLd (p j o w x : Nat) : Prop where
  form : ∃ a, line p = (none, .ld .weak (.sp .param) w [x] a) ∧ isAt p a [] (fun _ _ _ _ => 2 ^ 18 * (j + 1) + o) = true
  low : (24 ≤ p ∧ p < 6503) ∧ 0 < w ∧ o % w = 0 ∧ ∃ v, pars[j]? = some v ∧ o + w ≤ v.size ∧ v.align % w = 0

/-- The buffer's address, how many rows, and which rank this is, as each part of the text loads them. -/
theorem p117 : ParLd 117 3 0 8 103 := ⟨⟨_, rfl, by decide +kernel⟩, by decide, by decide, by decide, _, rfl, by decide, by decide⟩
theorem p286 : ParLd 286 2 0 4 186 := ⟨⟨_, rfl, by decide +kernel⟩, by decide, by decide, by decide, _, rfl, by decide, by decide⟩
theorem p323 : ParLd 323 3 584 4 214 := ⟨⟨_, rfl, by decide +kernel⟩, by decide, by decide, by decide, _, rfl, by decide, by decide⟩
theorem p444 : ParLd 444 3 584 4 316 := ⟨⟨_, rfl, by decide +kernel⟩, by decide, by decide, by decide, _, rfl, by decide, by decide⟩
theorem p860 : ParLd 860 1 0 8 648 := ⟨⟨_, rfl, by decide +kernel⟩, by decide, by decide, by decide, _, rfl, by decide, by decide⟩
theorem p1109 : ParLd 1109 2 0 4 825 := ⟨⟨_, rfl, by decide +kernel⟩, by decide, by decide, by decide, _, rfl, by decide, by decide⟩
theorem p3118 : ParLd 3118 2 0 4 2456 := ⟨⟨_, rfl, by decide +kernel⟩, by decide, by decide, by decide, _, rfl, by decide, by decide⟩
theorem p5207 : ParLd 5207 3 584 4 4620 := ⟨⟨_, rfl, by decide +kernel⟩, by decide, by decide, by decide, _, rfl, by decide, by decide⟩
theorem p5790 : ParLd 5790 3 584 4 5146 := ⟨⟨_, rfl, by decide +kernel⟩, by decide, by decide, by decide, _, rfl, by decide, by decide⟩
theorem p5800 : ParLd 5800 2 0 4 5155 := ⟨⟨_, rfl, by decide +kernel⟩, by decide, by decide, by decide, _, rfl, by decide, by decide⟩
theorem p5830 : ParLd 5830 0 0 8 5182 := ⟨⟨_, rfl, by decide +kernel⟩, by decide, by decide, by decide, _, rfl, by decide, by decide⟩

/-- **A parameter's load gives its number.** -/
theorem World.param {p j o w x : Nat} (P : ParLd p j o w x) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hd : W.Done t i) (hp : W.Past t i) (hpc : W.pc t i = p) : (W.st t (i + 1)).regs x = some ((k.ℓ.arg j).field o w) := by
  obtain ⟨⟨a, hl, ha⟩, h24, h0, how, v, hv, hvs, hva⟩ := P
  exact World.param_at hi hd hpc hl (val hi hp hpc h24 _ _ ha (fun _ => rfl)) h0 how hv hvs hva
end Lachesis.MegaMoeEightGpus
