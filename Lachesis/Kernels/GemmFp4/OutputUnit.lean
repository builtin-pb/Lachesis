import Kernels.GemmFp4.Real
import Proofs.Kit.Kit

/-! # Every store of a tile lands within the output

The map register at the bulk store holds the address of parameter 10. The other operands,
even the two tile coordinates, may have any value for which the store has a step. -/

namespace Lachesis.GemmFp4
open Front Warp Exist.PlacedMaps

set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

/- The register invariant used internally by PlacedMaps.of_mapsAt. Here it is the
particular map that matters, so we use the invariant before the existential conclusion. -/
section Fixed

variable {L : Type} {env : Env Nat L} {K : Nat → Option Nat} {C : List (Nat × Nat)} {s s' : TState Nat} {d : KDecoded}
  {ℓ : KLaunch} {t : Fin ℓ.nctas × Fin ℓ.nthreads}

private theorem lit_val (hf : ∀ r n, K r = some n → ∀ v, s.regs r = some v → v = n) {x : Src Nat} {n v : Nat}
    (hl : lit K x = some n) (hv : s.val env x = some v) : v = n := by
  cases x with
  | imm => simp_all [lit, TState.val]
  | reg r => exact hf r n hl v hv
  | disp r w k =>
    cases ha : K r with
    | none => simp [lit, ha] at hl
    | some a =>
      cases hb : s.regs r with
      | none => simp [TState.val, hb] at hv
      | some b =>
        simp [lit, ha, TState.val, hb] at hl hv
        rw [← hl, ← hv, hf r a ha b hb]
  | shared => simp [lit] at hl

private theorem lits_val (hf : ∀ r n, K r = some n → ∀ v, s.regs r = some v → v = n) :
    ∀ {xs : List (Src Nat)} {ns vs : List Nat}, xs.mapM (lit K) = some ns → xs.mapM (s.val env) = some vs → vs = ns
  | [], _, _, hl, hv => by simp_all
  | x :: xs, ns, vs, hl, hv => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hl hv
    obtain ⟨n, hn, ns', hns, rfl⟩ := hl
    obtain ⟨v, hv, vs', hvs, rfl⟩ := hv
    rw [lit_val hf hn hv, lits_val hf hns hvs]

/-- A step keeps each register `mapsAt` fixes at its value wherever it holds one. -/
private theorem fix_step {as : List Nat} (h : mapsAt C as d)
    (hf : ∀ r n, C.lookup r = some n → ∀ v, s.regs r = some v → v = n) {x : StepOut Loc}
    (hv : Valid ((ℓ.prog d).env t) s x s') :
    ∀ r n, C.lookup r = some n → ∀ v, s'.regs r = some v → v = n := by
  obtain ⟨g, i, hc, facts⟩ := stepFacts hv
  intro r n hk v hr
  by_cases hw : r ∈ Instr.dsts i
  swap
  · rw [facts.regs r hw] at hr
    exact hf r n hk v hr
  have hl := List.all_eq_true.mp (Bool.and_eq_true _ _ ▸ h).2 _ (List.mem_of_getElem? hc)
  simp only [Bool.and_eq_true, List.all_eq_true] at hl
  have hfv := hl.1 r hw
  rw [hk] at hfv
  simp only [Option.all_some, beq_iff_eq] at hfv
  cases i <;> simp only [fixedValue, reduceCtorEq] at hfv
  rename_i o d xs
  simp only [Instr.dsts, List.mem_singleton] at hw
  subst hw
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hfv
  obtain ⟨ns, hns, _, hg, rfl⟩ := hfv
  unfold Valid at hv
  rw [hc] at hv
  rcases post_of_step hv with ⟨-, _, _, hstep⟩ | ⟨-, -, rfl⟩
  · simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hstep
    obtain ⟨vs, hvs, _, hgv, -, rfl⟩ := hstep
    have hu : o.unspec ns = none := by
      by_contra hn
      simp [hn] at hg
    rw [lits_val hf hns hvs] at hgv
    simp only [TState.adv, TState.set, ite_true, Option.some.injEq] at hr
    subst hr
    simp only [Option.guard_eq_some', AluOp.gives, hu, beq_iff_eq] at hgv
    exact hgv.2
  · exact hf r _ hk v hr

/-- On a run, each register `mapsAt` fixes holds its value wherever it holds one. -/
private theorem fix_run {as : List Nat} (h : mapsAt C as d) :
    ∀ {rs : List (StepOut Loc)} {s₀ s : TState Nat},
      (∀ r n, C.lookup r = some n → ∀ v, s₀.regs r = some v → v = n) → Run ((ℓ.prog d).env t) s₀ rs s →
        ∀ r n, C.lookup r = some n → ∀ v, s.regs r = some v → v = n
  | [], _, _, hf, hr => by cases hr; exact hf
  | _ :: _, _, _, hf, ⟨_, hv, hr⟩ => fix_run h (fix_step h hf hv) hr


private theorem map_value (h : d = text.program) {rs : List (StepOut Loc)}
    (hr : Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start rs s)
    {x : Src Nat} {v : Nat} (hl : lit (mapRegs.lookup ·) x = some (param d 10))
    (read : s.val ((ℓ.prog d).env t) x = some v) : v = param d 10 := by
  have ok : mapsAt mapRegs ([2,4,6,8,10].map (param d)) d = true := by rw [h]; exact fixed
  refine lit_val (fix_run (t := t) ok (fun r n hk v hv => ?_) hr) hl read
  have hs := List.all_eq_true.mp (Bool.and_eq_true _ _ ▸ ok).1 r
  simp only [List.mem_range, beq_iff_eq] at hs
  have : ¬ r < d.sregs.length := fun hr => by simp [hs hr] at hk
  simp [Env.start, KLaunch.prog, KLaunch.env, threadEnv, List.getElem?_eq_none (Nat.le_of_not_lt this)] at hv

end Fixed

private theorem tile_out {M N base : Nat} {cs : List Int} {sh : Nat} {ps : List (Option Nat × Nat)}
    (hp : (output base M N).bytes cs sh = some ps) :
    ∀ p ∈ ps, ∀ n, p.1 = some n → base ≤ n ∧ n < base + 2 * M * N := by
  unfold Tmap.bytes at hp
  simp only [Option.bind_eq_bind] at hp
  obtain ⟨a0, ha, hp⟩ := Option.bind_eq_some_iff.1 hp
  obtain rfl : (⟨N, 2, 32, 1⟩ : Axis) = a0 := Option.some.inj ha
  obtain ⟨_, -, hp⟩ := Option.bind_eq_some_iff.1 hp
  obtain ⟨_, hg, hp⟩ := Option.bind_eq_some_iff.1 hp
  have hl := ((Option.guard_eq_some' _).1 hg).2.1
  cases hp
  intro p hp n hn
  obtain ⟨⟨q, i⟩, hq, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
  have hq := List.fst_mem_of_mem_zipIdx hq
  obtain ⟨j0, j1, rfl⟩ : ∃ j0 j1, q = [j0, j1] := by
    simp only [output, List.foldr_cons, List.foldr_nil, List.mem_flatMap, List.mem_map, List.mem_singleton] at hq
    obtain ⟨_, ⟨_, rfl, _, -, rfl⟩, _, -, rfl⟩ := hq
    exact ⟨_, _, rfl⟩
  obtain ⟨c0, c1, hcs⟩ : ∃ c0 c1, cs.modifyHead (· / ((output base M N).pack : Int)) = [c0, c1] := by
    have : (cs.modifyHead (· / ((output base M N).pack : Int))).length = 2 := hl
    match h2 : cs.modifyHead (· / ((output base M N).pack : Int)), this with
    | [c0, c1], _ => exact ⟨c0, c1, rfl⟩
  rw [hcs] at hn
  have hb := List.mem_range.1 hb
  change b < 2 at hb
  simp only [output, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, List.sum_cons, List.sum_nil] at hn
  split at hn
  · rename_i hr
    obtain rfl := Option.some.inj hn
    obtain ⟨⟨_,lt⟩,_,lt'⟩ := hr
    have bound := Nat.mul_le_mul_right N (show (c1 + (j1 * 1 : Nat) : Int).toNat + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at bound
    rw [Nat.mul_assoc 2, Nat.mul_left_comm _ 2]
    dsimp only
    omega
  · cases hn

variable {k : KLaunch} {d : KDecoded} {t : Fin k.nctas × Fin k.nthreads} {s : TState Reg}

/-- The bytes in every output store, before locating them in the host allocation. -/
private theorem copies_out {base M N : Nat} {cx cy : Src Reg} {dst src : Nat} {ps : List (Option Nat × Nat)} (hp : ((k.prog d).env t).copies s (.sp .global) (.sp .shared) dst src (some (output base M N)) (.tile [[cx, cy]]) = some ps) :
    ∀ p ∈ ps, base ≤ p.2 ∧ p.2 < base + 2 * M * N := by
  simp only [Env.copies, Option.bind_eq_bind, Option.bind_some] at hp
  obtain ⟨bs, hbs, hp⟩ := Option.bind_eq_some_iff.1 hp
  obtain ⟨_, -, hp⟩ := Option.bind_eq_some_iff.1 hp
  obtain ⟨_, -, hp⟩ := Option.bind_eq_some_iff.1 hp
  obtain ⟨qs, hqs, hp⟩ := Option.bind_eq_some_iff.1 hp
  cases hp
  obtain ⟨qs', hqs', rfl⟩ := Option.map_eq_some_iff.1 hqs
  intro p hp
  obtain ⟨⟨g, a⟩, hg, hp⟩ := List.mem_filterMap.1 hp
  obtain ⟨n, rfl, rfl⟩ := Option.map_eq_some_iff.1 hp
  obtain ⟨row, hr, hg⟩ := List.mem_flatten.1 hg
  obtain ⟨⟨cs, j⟩, -, hr⟩ := mapM_mem hqs' row hr
  exact tile_out hr _ hg n rfl


private theorem global_eq (h : d = text.program) (n : Nat) :
    ((k.prog d).env t).locate (.sp .global) 1 n = k.allocLoc 1 n := by
  have empty : d.V.vars.filter (·.space == .global) = [] := by subst d; decide +kernel
  change k.locate d t.1 t.2 (.sp .global) 1 n = _
  simp only [KLaunch.locate, Vars.locateIn, d.vars_locate _ (sp := .global) (by decide)]
  rw [Vars.locate, empty]
  rfl

theorem output_unit (h : d = text.program) (contract : Contract k d)
    {rs : List (StepOut Loc)} (hr : Run ((k.prog d).env t) ((k.prog d).env t).start rs s)
    {cx cy dst src : Src Reg} {told : Told} {pick : Pick} {r : StepOut Loc} {z : TState Reg}
    (key : lit (mapRegs.lookup ·) dst = some (param d 10))
    (hs : Instr.step ((k.prog d).env t) s told pick
      (.cpBulk (.sp .global) (.sp .shared) dst src (.tile [[cx,cy]]) none none false) = some (r,z))
    {u : List (Access Loc Nat .unit)} (hu : u ∈ r.unit) {b : Access Loc Nat .unit} (hb : b ∈ u)
    (write : b.op.writes) {l : Loc} (hl : l ∈ b.fp) :
    ∃ j < (written k d).2, k.allocLoc 1 ((written k d).1 + j) = some l := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hu
  obtain ⟨dv, av, _, _, lm, hdv, -, h1, h2, hlm, -, hx⟩ := bulk_unit hs hj
  cases h1; cases h2
  have hdv := map_value h hr key hdv
  subst dv
  have hmap : ((k.prog d).env t).tmap (param d 10) = some (output (tensor k d 10) (M k) (N k)) := contract.maps.2.2.2.2.2
  have none_ : lm = none := by
    cases lm with
    | none => rfl
    | some l => have : ((k.prog d).env t).tmap (param d 10) = none := (hlm l rfl).2.2; rw [hmap] at this; cases this
  subst none_
  rcases hx with ⟨_, h, -⟩ | ⟨w, ad, lb, ps, ls, ld, lf, hw, hps, hls, hld, hlf, hlb, -, rfl⟩
  · cases h
  obtain ⟨rfl, rfl⟩ : w = .sp .global ∧ ad = some := by
    have := List.mem_of_getElem? hw
    simp only [Env.dests, List.mem_singleton, Prod.mk.injEq] at this
    exact this
  obtain rfl : lb = none := by cases lb <;> simp_all
  change ((k.prog d).env t).copies s _ _ _ _ (((k.prog d).env t).tmap (param d 10)) _ = _ at hps
  rw [hmap] at hps
  have hin := copies_out hps
  have place {q : Option Nat × Nat → Bool} {fp : List Loc} (hf : ((ps.filter q).mapM fun p => (some p.2).bind (((k.prog d).env t).locate (.sp .global) 1)) = some fp) : ∀ l ∈ fp, ∃ j < (written k d).2, k.allocLoc 1 ((written k d).1 + j) = some l := fun l hl => by
    obtain ⟨p, hp, hl⟩ := mapM_mem hf l hl
    obtain ⟨lo, hi⟩ := hin p (List.mem_filter.1 hp).1
    refine ⟨p.2 - (written k d).1, by unfold written; dsimp only; omega, ?_⟩
    change k.allocLoc 1 (tensor k d 10 + (p.2 - tensor k d 10)) = _
    rw [Nat.add_sub_of_le lo, ← global_eq (t := t) h]
    exact hl
  rw [List.partition_eq_filter_filter] at hls hld hlf
  simp only [Option.toList_none, List.nil_append, List.map_nil, List.not_mem_nil, Option.map_none, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_ite_nil_left] at hb
  rcases hb with (rfl | rfl) | ⟨-, rfl⟩
  · cases write
  · exact place hld l hl
  · exact place hlf l hl

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.output_unit
