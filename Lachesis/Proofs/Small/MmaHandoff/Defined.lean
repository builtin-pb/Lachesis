import Proofs.Small.MmaHandoff.Progress
import Proofs.Small.MmaHandoff.Output
import Proofs.Kit.Warp.Sites
import Proofs.Kit.Warp.Later

/-!
# The Blackwell multiply's hand-off: no thread is stuck

`defined`: no admitted execution of runs of the launch's threads, stopped anywhere, with records issued past failed
lines (`Prog.Later`, D-UB), leaves a thread where no step is valid (`¬Prog.Undefined`), for every launch of one CTA of
64 threads the contract admits whose output allocation is 4-aligned with room for 32 words (where the output store
cannot reach the allocation, a lane has no step there). The contract admits every fill word below `2^32` and output
allocation below the shared window (`admits`).
A thread has a step wherever it is not faulted and its loads of `taddr` and of the output pointer decide no step away
(`progress`, `Steps`). In an admitted execution of the issued records:

- **Records past a failed line** (`lane_tail`): a run stops with no step only past its first `bar.sync 0`
  (`cross_line`), and the records it issues later touch the barrier's word only as a `bar.sync 0`'s arrival and wait,
  arrive at most once, and only where the run made no second arrival, and write neither the address word nor a
  parameter (`Fixed`, `TailRec`, `Tail`, by `tail_line` and `tail_later`). So the barrier's word keeps its rounds
  (`bar_word`).
- **The address** (`grant_unit`, `load_steps`): every load of `taddr` returns lane 0's store of the granted address
  (`taddr_val`), whose 128 lanes of 32 columns are cells (`span_lt`), so it gives its register a unit's address
  below 512; where lane 0's run has not passed its allocation, no thread's has passed its first `bar.sync 0`
  (`arr_at`), so none loaded. The output pointer's load returns the argument (`out_num`, `inits_p8`).
- **The meetings** (`meet_offer`, `no_fault`): every run's meeting is its warp's meeting `m`, offering `offers`' `m`th,
  the `tcgen05.ld`'s and the free's the address its lane loaded (`meet_run`), the granted one. The stuck lane with the
  fewest meetings meets only the runs' records (`Prog.Stuck.prefix_meetings`), so each of its instances holds that
  offer alone and passes its checks, and since a fault comes only from a failed meeting (`fault_last`), it is not
  faulted.
-/

namespace Lachesis.MmaHandoff

open Lachesis Lachesis.Front Lachesis.Exec

set_option linter.unusedSectionVars false

/-- A function giving some value on a list gives one on each of its elements. -/
theorem isSome_of_mapM {α β : Type} {f : α → Option β} {xs : List α} {ys : List β} (h : xs.mapM f = some ys)
    {x : α} (hx : x ∈ xs) : (f x).isSome := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨hlen, hget⟩ := mapM_getElem? h
  have h2 := hget i
  rw [List.getElem?_eq_getElem hi] at h2
  rw [show f xs[i] = ys[i]? from h2]
  simp [hlen, hi]

/-- **A launch thread's 128 lanes of 32 columns from address `a` are cells only below column 512 of lane 0**: lane 0's
and lane 127's first cells are, so `a` names lane 0 (`tmemAt`, `Vars.locateIn`). -/
theorem span_lt {d : KDecoded} {fill : Nat} {out : Alloc} {c t a : Nat} {cs : List Loc}
    (h : ((launch fill out).env d c t).span a 128 32 = some cs) : a % 2 ^ 32 < 512 := by
  have hm : ∀ r < 128, (((launch fill out).env d c t).locate (.sp .tmem) 1 (tmemAt a r 0)).isSome := fun r hr =>
    isSome_of_mapM h (by simp only [List.mem_flatMap, List.mem_map, List.mem_range]; exact ⟨r, hr, 0, by norm_num, rfl⟩)
  have h0 := hm 0 (by norm_num)
  have h1 := hm 127 (by norm_num)
  simp only [KLaunch.env, Front.threadEnv, KLaunch.locate, Vars.locateIn, tmemAt, tmemLane, tmemCol, tmemCols, tmemLanes, Nat.reducePow,
    Nat.reduceMul, Nat.add_zero, Nat.mul_zero] at h0 h1
  norm_num
  split_ifs at h0 h1 with c0 c1 <;> simp at h0 h1
  omega

/-- **A warp-0 lane's `tcgen05.ld` meeting** (record `17 + o0 t`, held or failed) offers line 18 and the address its load
of `taddr` (record `bp 0 t + 1`) gave its register, modulo `2^32`. -/
theorem run_offer {env : Env Reg Loc} {t k : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : ann env t k s rs)
    (ht : t < 32) {kk j : Nat} {l : Loc} {o : Offer} {y : Offers}
    (hm : (17 + o0 t, kk, j, Ev.meet l o y) ∈ positions rs) :
    ∃ va a, Loaded 4 va a ∧ (bp 0 t + 1, 0, 0, Ev.acc ⟨ta4, .read .weak .ret va⟩) ∈ positions rs ∧
      o = ⟨18, a % 2 ^ 32⟩ := by
  have hl := (positions_prefix (List.prefix_refl _) hm).2
  -- the run passes the address's load, then its `tcgen05.ld` record, held or failed
  obtain ⟨a, rs1, v, w, r, hB, hp, hr⟩ : ∃ a rs1 v w r, B15 env t a rs1 ∧ rs1 ++ [e, wt v w, fn .tcAfter, r] <+: rs ∧
      ((∃ i u0 w0 ls x m, r = tld env (a % 2 ^ 32) i u0 w0 ls x m) ∨
        ∃ i ls x m, r = tldBad env (a % 2 ^ 32) i ls x m) := by
    rcases (upto0 hA ht).l19 (by omega) with ⟨a, m, rs0, ⟨rs1, v, w, i, u0, w0, ls, x, hB, -, -, rfl⟩, hp⟩ |
      ⟨a, rs1, v, w, i, ls, x, m, hB, rfl⟩
    · exact ⟨a, rs1, v, w, _, hB, by simpa using hp, .inl ⟨i, u0, w0, ls, x, m, rfl⟩⟩
    · exact ⟨a, rs1, v, w, _, hB, List.prefix_refl _, .inr ⟨i, ls, x, m, rfl⟩⟩
  obtain ⟨rs2, i1, u1, w1, u1', w1', va, hF, hva, rfl⟩ := hB
  have h13 := hF.shaped.2
  simp only [ht, ↓reduceIte] at h13
  have hp' : rs2 ++ ([barRec env (m14 t) 13 i1 u1 w1 u1' w1', ld ta4 va] ++ [e, wt v w, fn .tcAfter, r]) <+: rs := by
    simpa using hp
  refine ⟨va, a, hva, pos_of hp' (by rw [h13]; simp [posFrom, bp, ht, ld]), ?_⟩
  -- the meeting is the record's
  have hget : rs[17 + o0 t]? = some r := by
    rw [prefix_get hp' (by simp only [List.length_append, List.length_cons, List.length_nil, h13]; omega),
      List.getElem?_append_right (by omega), h13]
    simp [show 17 + o0 t - (12 + o0 t) = 5 by omega]
  have hx := ownAt_of_mem (runs := fun _ : Unit => rs) (t := ()) hm
  simp only [ownAt, hget, Option.bind_some] at hx
  rcases hr with ⟨i, u0, w0, ls, x, m, rfl⟩ | ⟨i, ls, x, m, rfl⟩
  · rcases kk with _ | _ | _ | kk <;> rcases j with _ | _ | j <;>
      simp [tld, sync] at hx
    exact hx.2.1.symm
  · rcases kk with _ | _ | kk <;> rcases j with _ | j <;> simp [tldBad] at hx
    exact hx.2.1.symm

/-- **A warp-0 lane's free's meeting** (record `27 + o0 t`, held or failed) offers line 28 and `nCols` 32 with the
address its load of `taddr` (record `bp 0 t + 1`) gave its register (`Step.tcStep`). -/
theorem free_offer {env : Env Reg Loc} {t k : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : ann env t k s rs)
    (ht : t < 32) {kk j : Nat} {l : Loc} {o : Offer} {y : Offers}
    (hm : (27 + o0 t, kk, j, Ev.meet l o y) ∈ positions rs) :
    ∃ va a, Loaded 4 va a ∧ (bp 0 t + 1, 0, 0, Ev.acc ⟨ta4, .read .weak .ret va⟩) ∈ positions rs ∧
      o = ⟨28, Nat.pair 32 a⟩ := by
  have hl := (positions_prefix (List.prefix_refl _) hm).2
  -- the run passes its second `bar.sync 0`, then its free's record, held or failed
  obtain ⟨a, rs1, i, u0, w0, u, w, r, hS, hp, hr⟩ : ∃ a rs1 i u0 w0 u w r, S27 env t a rs1 ∧
      rs1 ++ [barRec env 4 26 i u0 w0 u w, fn .tcAfter, r] <+: rs ∧
      ((∃ i' u0' w0' cs v u', r = dealloc env t i' u0' w0' a cs v u') ∨
        ∃ i', r = met1 env 5 28 (Nat.pair 32 a) i') := by
    rcases (upto0 hA ht).free (by omega) with
      ⟨a, rs2, ⟨rs1, i, u0, w0, u, w, i', u0', w0', v, u', cs, hS, -, rfl⟩, hp⟩ |
      ⟨a, rs1, i, u0, w0, u, w, i', hS, rfl⟩
    · exact ⟨a, rs1, i, u0, w0, u, w, _, hS, hp, .inl ⟨i', u0', w0', cs, v, u', rfl⟩⟩
    · exact ⟨a, rs1, i, u0, w0, u, w, _, hS, List.prefix_refl _, .inr ⟨i', rfl⟩⟩
  -- the address's load lies in `S27`'s records, through `L19` and `B15`
  obtain ⟨rs2, m, i1, u1, w1, vp, np, ls, ⟨rs3, v3, w3, i3, u3, w3', ls3, x3, hB, -, -, rfl⟩, -, -, rfl⟩ := hS
  obtain ⟨rs4, i4, u4, w4, u4', w4', va, hF, hva, rfl⟩ := hB
  have h13 := hF.shaped.2
  simp only [ht, ↓reduceIte] at h13
  have hp' : rs4 ++ ([barRec env (m14 t) 13 i4 u4 w4 u4' w4', ld ta4 va] ++
      ([e, wt v3 w3, fn .tcAfter, tld env (a % 2 ^ 32) i3 u3 w3' ls3 x3 m] ++
      [twt env i1 u1 w1, ld p8 vp, e, e, e, st ls (m % 2 ^ 32), fn .tcBefore] ++
      [barRec env 4 26 i u0 w0 u w, fn .tcAfter, r])) <+: rs := by
    simpa using hp
  refine ⟨va, a, hva, pos_of hp' (by rw [h13]; simp [posFrom, bp, ht, ld]), ?_⟩
  -- the meeting is the record's
  have hget : rs[27 + o0 t]? = some r := by
    rw [prefix_get hp' (by simp only [List.length_append, List.length_cons, List.length_nil, h13]; omega),
      List.getElem?_append_right (by omega), h13]
    simp [show 27 + o0 t - (12 + o0 t) = 15 by omega]
  have hx := ownAt_of_mem (runs := fun _ : Unit => rs) (t := ()) hm
  simp only [ownAt, hget, Option.bind_some] at hx
  rcases hr with ⟨i', u0', w0', cs, v, u', rfl⟩ | ⟨i', rfl⟩
  · rcases kk with _ | _ | _ | kk <;> rcases j with _ | _ | j <;> by_cases h0 : t = 0 <;>
      simp [dealloc, sync, h0] at hx <;> exact hx.2.1.symm
  · rcases kk with _ | _ | kk <;> rcases j with _ | j <;> simp [met1] at hx
    exact hx.2.1.symm

/-! ## Records issued past a failed line (D-UB, `Prog.Later`) -/

/-- A record none of whose accesses touches the barrier's word or writes a `Fixed` location. -/
theorem tailRec_quiet {env : Env Reg Loc} {r : StepOut Loc}
    (h : ∀ st ∈ r.own, ∀ b, Ev.acc b ∈ st → ∀ l ∈ b.fp, l ≠ env.bar 0 ∧ (b.op.writes = true → ¬Fixed l))
    (hu : ∀ us ∈ r.unit, ∀ b ∈ us, ∀ l ∈ b.fp, l ≠ env.bar 0 ∧ (b.op.writes = true → ¬Fixed l)) :
    TailRec env r ∧ ¬Arr env r := by
  refine ⟨⟨fun k j b hb => ?_, fun us hus b hb =>
    ⟨fun hl => (hu us hus b hb _ hl).1 rfl, fun hw l hl => (hu us hus b hb l hl).2 hw⟩⟩, ?_⟩
  · obtain ⟨st, hst, hj⟩ := Warp.bind_getElem_mem hb
    have hm := h st (List.mem_of_getElem? hst) b (List.mem_of_getElem? hj)
    exact ⟨fun hl => absurd rfl (hm _ hl).1, fun hw l hl => (hm l hl).2 hw⟩
  · rintro ⟨j, b, hb, hl⟩
    obtain ⟨st, hst, hj⟩ := Warp.bind_getElem_mem hb
    exact (h st (List.mem_of_getElem? hst) b (List.mem_of_getElem? hj) _ hl).1 rfl

/-- A record that touches neither the barrier's word nor the address word, at any next line. -/
theorem quiet_out {env : Env Reg Loc} {r : StepOut Loc} {p : Nat} {z' : TState Reg} (h : TailRec env r ∧ ¬Arr env r)
    (hp : (z'.pc = p ∨ z'.pc = p + 1 ∨ z'.pc = 44) ∧ (z'.pc ≤ 29 ∨ 40 ≤ z'.pc) ∧ (z'.pc = 29 → z'.fault = false)) :
    TailRec env r ∧ (Arr env r → (p = 26 ∨ p = 41) ∧ z'.pc = p + 1) ∧
      (z'.pc = p ∨ z'.pc = p + 1 ∨ z'.pc = 44) ∧ (z'.pc ≤ 29 ∨ 40 ≤ z'.pc) ∧ (z'.pc = 29 → z'.fault = false) :=
  ⟨h.1, fun ha => absurd ha h.2, hp⟩

/-- A `bar.sync 0` step past a failed line: its arrival and its wait at the barrier's word (stages 2 and 3), or the
failed meeting alone. -/
theorem tail_bar {env : Env Reg Loc} {z z' : TState Reg} {r : StepOut Loc}
    (hbar : env.bar 0 = .bar 0 0) (hmeet : ∀ m, env.meet m ≠ .bar 0 0 ∧ ¬Fixed (env.meet m))
    (hc : env.code[z.pc]? = some (none, .bar (.imm 0) (.imm 0) .sync)) (hl : z.pc = 26 ∨ z.pc = 41)
    (hv : Valid env z r z') :
    TailRec env r ∧ (Arr env r → (z.pc = 26 ∨ z.pc = 41) ∧ z'.pc = z.pc + 1) ∧
      (z'.pc = z.pc ∨ z'.pc = z.pc + 1 ∨ z'.pc = 44) ∧
      (z'.pc ≤ 29 ∨ 40 ≤ z'.pc) ∧ (z'.pc = 29 → z'.fault = false) := by
  have hf := (Warp.stepFacts hv).1
  rcases barSync_step hc rfl hv with ⟨ins, u0, w0, u, w, -, rfl, rfl⟩ | ⟨ins, -, rfl, rfl⟩
  · refine ⟨⟨fun k j b hb => ?_, by simp [barRec]⟩, fun _ => ⟨hl, by simp [TState.adv]⟩,
      .inr (.inl (by simp [TState.adv])), by simp [TState.adv]; omega, by simp [TState.adv, hf]⟩
    have hm' : ∀ m, Loc.bar 0 0 ≠ env.meet m := fun m => (hmeet m).1.symm
    rcases k with _ | _ | _ | _ | k <;> rcases j with _ | _ | j <;> simp [barRec] at hb <;> subst hb <;>
      simp [hbar, Fixed, ta4, Op.writes, hm']
    simpa [Fixed, ta4] using (hmeet _).2
  · obtain ⟨h1, h2⟩ := tailRec_quiet (r := badRec env _ _ ins) (by simp [badRec]) (by simp [badRec])
    exact quiet_out ⟨h1, h2⟩ ⟨.inl rfl, by simp; omega, by simp; omega⟩

/-- An exit past a failed line. -/
theorem tail_exit {env : Env Reg Loc} {z z' : TState Reg} {r : StepOut Loc} (hcode : env.code = body)
    (hc : env.code[z.pc]? = some (none, .exit)) (hv : Valid env z r z') :
    TailRec env r ∧ (Arr env r → (z.pc = 26 ∨ z.pc = 41) ∧ z'.pc = z.pc + 1) ∧
      (z'.pc = z.pc ∨ z'.pc = z.pc + 1 ∨ z'.pc = 44) ∧
      (z'.pc ≤ 29 ∨ 40 ≤ z'.pc) ∧ (z'.pc = 29 → z'.fault = false) := by
  obtain ⟨n, hv⟩ := valid_line hc hv
  simp only [Instr.step, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
  obtain ⟨rfl, rfl⟩ := hv
  obtain ⟨h1, h2⟩ := tailRec_quiet (env := env) (r := ⟨[[.exit]], []⟩) (by simp) (by simp)
  have h44 : env.code.length = 44 := by simp [hcode, body]
  exact quiet_out ⟨h1, h2⟩ ⟨.inr (.inr h44), by simp [h44], by simp [h44]⟩

section Tail

variable {d : KDecoded} {fill : Nat} {out : Alloc} (hd : decodeKernelText text = .ok d)
include hd

set_option maxHeartbeats 4000000 in
/-- **A step at a line a record past a failed line reaches** (lines 19–30 and 40–44, `Prog.Later`): its record is a
`TailRec`, and it goes to the next line, or, arriving nowhere, stays (a failed meeting) or exits. -/
theorem tail_line (th : Th fill out) {z z' : TState Reg} {r : StepOut Loc}
    (hl : 18 ≤ z.pc ∧ z.pc ≤ 29 ∨ 40 ≤ z.pc ∧ z.pc ≤ 43)
    (hv : Valid ((launch fill out).env d th.1 th.2) z r z') :
    TailRec ((launch fill out).env d th.1 th.2) r ∧
      (Arr ((launch fill out).env d th.1 th.2) r → (z.pc = 26 ∨ z.pc = 41) ∧ z'.pc = z.pc + 1) ∧
      (z'.pc = z.pc ∨ z'.pc = z.pc + 1 ∨ z'.pc = 44) ∧
      (z'.pc ≤ 29 ∨ 40 ≤ z'.pc) ∧ (z'.pc = 29 → z'.fault = false) := by
  have hD := KDecoded.is_of decoded hd
  have hk := KLaunch.kenv (launch fill out) d th.1 th.2
  have hcode : ((launch fill out).env d th.1 th.2).code = body := hk.code_is hD
  have hf := (Warp.stepFacts hv).1
  obtain ⟨hbar, -⟩ := bar_env (d := d) th
  obtain ⟨k, hpc⟩ : ∃ k, z.pc = k := ⟨_, rfl⟩
  rw [hpc] at hl ⊢
  have hw : ((launch fill out).env d th.1 th.2).window = 0 := by
    simp only [KLaunch.env, Front.threadEnv, KLaunch.clusters, show (launch fill out).cluster = (1, 1, 1) from rfl, Clusters.rank_one, Nat.zero_mul]
  have hfullc : ((launch fill out).env d th.1 th.2).bytes .cluster 8 8 1152 = some full8 := by
    rw [KLaunch.line_cta th.1]; exact (env_sh hd th.2).2.2.1
  have halloc : ((launch fill out).env d th.1 th.2).alloc = some (.alloc 0) := by
    rw [KLaunch.line_cta th.1]; rfl
  have hp8 : ((launch fill out).env d th.1 th.2).bytes (.sp .param) 8 8 262144 = some p8 :=
    hk.bytes_is hD (q := params[0]) (by simp [params])
  have hmeet : ∀ m, ((launch fill out).env d th.1 th.2).meet m ≠ .bar 0 0 ∧
      ¬Fixed (((launch fill out).env d th.1 th.2).meet m) := fun m => by
    simp [KLaunch.env, Front.threadEnv, Fixed, ta4]
  rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> interval_cases k
  · -- line 19, `tcgen05.ld`
    obtain ⟨⟨mt, cs⟩, hv⟩ := valid_line (i := .tcLd .s32x32b false [9] (.reg 7) 0 0) (by rw [hcode, hpc]; rfl) hv
    obtain ⟨a', -, ls, hls, hcs1, -, hv⟩ := tcLdStep_cases hv
    have hcl := tcCells_cells hls
    simp only [tcCells_length hls, List.length_singleton, Bool.false_eq_true, ↓reduceIte, mul_one] at hcs1
    obtain ⟨⟨x, mm⟩, rfl⟩ := List.length_eq_one_iff.1 hcs1
    simp only [tcPack, List.map_cons, List.map_nil] at hv
    have hu : ∀ us ∈ [(ls.zip [(x, mm)]).map fun (l, v, _) =>
        (⟨[l], .read .weak (.feed .tmem) v⟩ : Access Loc Nat .unit)], ∀ b ∈ us, ∀ l ∈ b.fp,
        l ≠ ((launch fill out).env d th.1 th.2).bar 0 ∧ (b.op.writes = true → ¬Fixed l) := by
      simp only [List.mem_singleton]
      rintro us rfl b hb l hl
      obtain ⟨⟨l', v, n'⟩, hp, rfl⟩ := List.mem_map.1 hb
      obtain ⟨c', ln, col, rfl⟩ := hcl l' (List.of_mem_zip hp).1
      simp only [List.mem_singleton] at hl
      subst hl
      simp [hbar, Op.writes]
    rcases tcIssue_cases hv with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · refine quiet_out (tailRec_quiet ?_ hu) ⟨.inr (.inl (by simp [TState.adv, TState.set, hpc])), by simp [TState.adv, TState.set, hpc], by simp [TState.adv, TState.set, hpc, hf]⟩
      simp only [List.mem_cons, syncEvs, meetEv]
      rintro st (rfl | rfl | rfl | h) b hb l hl <;> simp_all
    · obtain ⟨h1, h2⟩ := tailRec_quiet (r := ⟨[[.issue .tcLd], [meetEv _ z _ mt.1]], _⟩) (by simp [meetEv]) hu
      exact quiet_out ⟨h1, h2⟩ ⟨.inl (by simp [hpc]), by simp [hpc], by simp [hpc]⟩
  · -- line 20, `tcgen05.wait::ld`
    obtain ⟨mt, hv⟩ := valid_line (i := .tcWait false) (by rw [hcode, hpc]; rfl) hv
    simp only [Instr.step, Bool.false_eq_true, ite_false] at hv
    rcases meetStep_cases hv with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · refine quiet_out (tailRec_quiet ?_ (by simp)) ⟨.inr (.inl (by simp [TState.adv, hpc])), by simp [TState.adv, hpc], by simp [TState.adv, hpc, hf]⟩
      simp only [List.mem_cons, List.mem_append, syncEvs, meetEv]
      rintro st ((rfl | rfl | h) | rfl | h) b hb l hl <;> simp_all
    · obtain ⟨h1, h2⟩ := tailRec_quiet (r := ⟨[[meetEv _ z _ mt.1]], []⟩) (by simp [meetEv]) (by simp)
      exact quiet_out ⟨h1, h2⟩ ⟨.inl (by simp [hpc]), by simp [hpc], by simp [hpc]⟩
  · -- line 21, the output pointer's load
    obtain ⟨cs, hv⟩ := valid_line (i := .ld .weak (.sp .param) 8 [10] (.imm 262144)) (by rw [hcode, hpc]; rfl) hv
    obtain ⟨-, -, rfl, rfl⟩ := Instr.step_ld hv (ls := [p8]) (by simp [Env.elems_one, TState.num, TState.val, hp8])
    refine quiet_out (tailRec_quiet ?_ (by simp)) ⟨.inr (.inl (by simp [TState.adv, hpc])), by simp [TState.adv, hpc], by simp [TState.adv, hpc, hf]⟩
    simp only [List.mem_singleton]
    rintro st rfl b hb l hl
    obtain ⟨⟨l', v, n'⟩, hp, he⟩ := List.mem_map.1 hb
    simp only [Ev.acc.injEq] at he
    subst he
    obtain rfl : l' = p8 := by simpa using (List.of_mem_zip hp).1
    simp only [p8, List.mem_map] at hl
    obtain ⟨_, -, rfl⟩ := hl
    simp [hbar, Op.writes]
  iterate 3 -- lines 22–24, register computations
    obtain ⟨n, hv⟩ := valid_line (i := .alu _ _ _) (by rw [hcode, hpc]; rfl) hv
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hv
    obtain ⟨_, -, _, -, rfl, rfl⟩ := hv
    exact quiet_out (tailRec_quiet (by simp) (by simp))
      ⟨.inr (.inl (by simp [TState.adv, TState.set, hpc])), by simp [TState.adv, TState.set, hpc], by simp [TState.adv, TState.set, hpc, hf]⟩
  · -- line 25, the output store, at whatever address: global bytes
    obtain ⟨u, hv⟩ := valid_line (i := .st .weak (.sp .global) 4 (.disp 13 64 0) [.reg 9]) (by rw [hcode, hpc]; rfl) hv
    cases ha : z.val ((launch fill out).env d th.1 th.2) (.disp 13 64 0) with
    | none => simp [Instr.step, ha] at hv
    | some v =>
    cases hb : ((launch fill out).env d th.1 th.2).bytes (.sp .global) 4 4 v with
    | none => simp [Instr.step, ha, Env.elems_one, hb] at hv
    | some ls =>
    obtain ⟨rfl, rfl⟩ := Instr.step_st hv (ls := [ls]) (by simp [TState.num_of_val ha, Env.elems_one, hb])
    refine quiet_out (tailRec_quiet ?_ (by simp)) ⟨.inr (.inl (by simp [TState.adv, hpc])), by simp [TState.adv, hpc], by simp [TState.adv, hpc, hf]⟩
    simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, List.mem_singleton]
    rintro st rfl b hb' l hl
    simp only [List.mem_singleton, Ev.acc.injEq] at hb'
    subst hb'
    obtain ⟨_, -, _, _, -, -, rfl⟩ := hD.global_byte _ _ _ hb hl
    simp [hbar, Fixed, ta4]
  · -- line 26, a fence
    obtain ⟨n, hv⟩ := valid_line (i := .fence _) (by rw [hcode, hpc]; rfl) hv
    simp only [Instr.step, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    exact quiet_out (tailRec_quiet (by simp) (by simp)) ⟨.inr (.inl (by simp [TState.adv, hpc])), by simp [TState.adv, hpc], by simp [TState.adv, hpc, hf]⟩
  · simpa [hpc] using tail_bar hbar hmeet (by rw [hcode, hpc]; rfl) (by omega) hv
  · -- line 28, a fence
    obtain ⟨n, hv⟩ := valid_line (i := .fence _) (by rw [hcode, hpc]; rfl) hv
    simp only [Instr.step, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    exact quiet_out (tailRec_quiet (by simp) (by simp)) ⟨.inr (.inl (by simp [TState.adv, hpc])), by simp [TState.adv, hpc], by simp [TState.adv, hpc, hf]⟩
  · -- line 29, `tcgen05.dealloc`: the allocator's word and cells
    obtain ⟨⟨mt, v, u', w, blk⟩, hv⟩ := valid_line (i := .dealloc (.reg 7) (.imm 32)) (by rw [hcode, hpc]; rfl) hv
    cases h7 : z.regs 7 with
    | none => simp [Instr.step, TState.val, h7] at hv
    | some a =>
    simp [Instr.step, nUnits, halloc, TState.val, h7, Env.peerWait_unpaired (hk.pair hD.paired)] at hv
    obtain ⟨rs', hrs', hv⟩ := tcStep_cases hv
    have hq : ∀ st ∈ rs', ∀ b, Ev.acc b ∈ st → ∀ l ∈ b.fp,
        l ≠ ((launch fill out).env d th.1 th.2).bar 0 ∧ (b.op.writes = true → ¬Fixed l) := by
      cases hl : ((launch fill out).env d th.1 th.2).leads <;>
        simp only [hl, Bool.false_eq_true, ite_false, ite_true, Option.some.injEq,
          Option.bind_eq_some_iff] at hrs'
      · subst hrs'; simp
      · obtain ⟨cs, hcs, rfl⟩ := hrs'
        have hc := span_cells hcs
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro st rfl b hb l hl
        simp only [List.mem_cons, List.not_mem_nil, or_false, Ev.acc.injEq] at hb
        rcases hb with rfl | rfl
        · simp only [List.mem_singleton] at hl
          subst hl
          simp [hbar, Fixed, ta4]
        · obtain ⟨c', ln, col, rfl⟩ := hc l hl
          simp [hbar, Fixed, ta4]
    rcases hv with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · refine quiet_out (tailRec_quiet ?_ (by simp)) ⟨.inr (.inl (by simp [TState.adv, hpc])), by simp [TState.adv, hpc], by simp [TState.adv, hpc, hf]⟩
      simp only [List.mem_append, List.append_nil, syncEvs, meetEv, List.mem_cons, List.not_mem_nil, or_false]
      rintro st ((rfl | rfl) | h) b hb l hl
      · simp_all
      · simp_all
      · exact hq st h b hb l hl
    · obtain ⟨h1, h2⟩ := tailRec_quiet (r := ⟨[[meetEv _ z _ mt.1]], []⟩) (by simp [meetEv]) (by simp)
      exact quiet_out ⟨h1, h2⟩ ⟨.inl (by simp [hpc]), by simp [hpc], by simp [hpc]⟩
  · simpa [hpc] using tail_exit hcode (by rw [hcode, hpc]; rfl) hv
  · -- line 41, `tcgen05.commit`: its signal at `full`
    obtain ⟨cs, hv⟩ := valid_line (i := .commit (.shared 1152) none) (by rw [hcode, hpc]; rfl) hv
    rcases cs with _ | ⟨w, _ | ⟨_, _⟩⟩ <;> simp [Instr.step, TState.val, hw, hfullc, guard] at hv
    obtain ⟨rfl, rfl⟩ := hv
    refine quiet_out (tailRec_quiet (by simp) ?_) ⟨.inr (.inl (by simp [TState.adv, hpc])), by simp [TState.adv, hpc], by simp [TState.adv, hpc, hf]⟩
    simp only [List.mem_singleton]
    rintro us rfl b hb l hl
    simp only [List.mem_singleton] at hb
    subst hb
    have h : ∀ l ∈ full8, l ≠ Loc.bar 0 0 ∧ ¬Fixed l := by simp [full8, Fixed, ta4]
    exact ⟨hbar ▸ (h l hl).1, fun _ => (h l hl).2⟩
  · simpa [hpc] using tail_bar hbar hmeet (by rw [hcode, hpc]; rfl) (by omega) hv
  · simpa [hpc] using tail_exit hcode (by rw [hcode, hpc]; rfl) hv
  · simpa [hpc] using tail_exit hcode (by rw [hcode, hpc]; rfl) hv

/-- A valid step at line 40, the multiply, goes to line 41: it is no meeting, so it does not fail (`Warp.step_fault`). -/
theorem mma_next (th : Th fill out) {a b : TState Reg} {r : StepOut Loc} (ha : a.pc = 39)
    (hv : Valid ((launch fill out).env d th.1 th.2) a r b) : b.pc = 40 := by
  have hcode : ((launch fill out).env d th.1 th.2).code = body :=
    (KLaunch.kenv (launch fill out) d th.1 th.2).code_is (KDecoded.is_of decoded hd)
  cases hf : b.fault
  · obtain ⟨-, g, i, hc, hF⟩ := Warp.stepFacts hv
    rw [hcode, ha] at hc
    simp only [body, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    simpa [Warp.nextPc, Guard.eval, ha] using (hF.pc hf).symm
  · obtain ⟨g, i, x, ins, hc, hm, -⟩ := Warp.step_fault hv hf
    rw [hcode, ha] at hc
    simp only [body, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    simp [Instr.mask] at hm

/-- A thread not faulted at line 30, an exit, has a step. -/
theorem exit_steps (th : Th fill out) {z : TState Reg} (h : z.pc = 29) (hf : z.fault = false) :
    ∃ r s', Valid ((launch fill out).env d th.1 th.2) z r s' ∧ True := by
  have hcode : ((launch fill out).env d th.1 th.2).code = body :=
    (KLaunch.kenv (launch fill out) d th.1 th.2).code_is (KDecoded.is_of decoded hd)
  kprog hcode h (fun _ => True) [body]

/-- **Records past a failed line**, from a line they reach (lines 19–30 and 40–44, or 40 where no step is valid): each a
`TailRec`, at most one arriving at the barrier's word, and that only from a line before a `bar.sync 0`. -/
theorem tail_later (th : Th fill out) : ∀ {rs : List (StepOut Loc)} {z : TState Reg},
    18 ≤ z.pc → (z.pc ≤ 29 ∨ 39 ≤ z.pc) → (z.pc = 39 → Prog.NoStep ((launch fill out).env d th.1 th.2) z) →
    (z.pc = 29 → z.fault = false) → Prog.Later ((launch fill out).env d th.1 th.2) z rs →
    (∀ r ∈ rs, TailRec ((launch fill out).env d th.1 th.2) r) ∧
    ∀ (i : Nat) r, rs[i]? = some r → Arr ((launch fill out).env d th.1 th.2) r →
      (z.pc ≤ 26 ∨ 39 ≤ z.pc ∧ z.pc ≤ 41) ∧
      ∀ (j : Nat) r', rs[j]? = some r' → Arr ((launch fill out).env d th.1 th.2) r' → i = j
  | [], _, _, _, _, _, _ => ⟨by simp, by simp⟩
  | r :: rs, z, h1, h2, h39, h29, ⟨z2, b, hs, hrest⟩ => by
    have hcode : ((launch fill out).env d th.1 th.2).code = body :=
      (KLaunch.kenv (launch fill out) d th.1 th.2).code_is (KDecoded.is_of decoded hd)
    have hlt : ∀ {y : TState Reg}, ¬Exited ((launch fill out).env d th.1 th.2) y → y.pc < 44 := fun {y} hy => by
      by_contra hc
      exact hy (List.getElem?_eq_none_iff.2 (by simp [hcode, body]; omega))
    obtain ⟨hT, hA, hpc, hb2, hb29⟩ : TailRec ((launch fill out).env d th.1 th.2) r ∧
        (Arr ((launch fill out).env d th.1 th.2) r → (z.pc = 26 ∨ z.pc = 41) ∧ b.pc = z.pc + 1) ∧
        (b.pc = z.pc ∨ b.pc = z.pc + 1 ∨ b.pc = 44) ∧ (b.pc ≤ 29 ∨ 40 ≤ b.pc) ∧ (b.pc = 29 → b.fault = false) := by
      rcases hs with hv | ⟨hn, rfl, hp⟩
      · have hz : z.pc ≠ 39 := fun h => (h39 h).2 _ _ hv
        have : z.pc < 44 := by
          obtain ⟨-, g, i, hc, -⟩ := Warp.stepFacts hv
          exact hlt (by simp [Exited, hc])
        exact tail_line hd th (by omega) hv
      · refine quiet_out (tailRec_quiet (by simp) (by simp)) ?_
        have hz := hlt hn.1
        obtain ⟨hu, hpc, -⟩ := hp
        have hbf : b.fault = false := by rw [hu]; simp [TState.clearFault]
        rcases hpc with hpc | ⟨a, r', b', ha, hv, hbe⟩
        · have h29' : z.pc ≠ 29 := fun h => by
            obtain ⟨r1, s1, hv1, -⟩ := exit_steps hd th h (h29 h)
            exact hn.2 _ _ hv1
          have hb : b.pc = z.pc + 1 := by simpa [TState.adv] using hpc
          exact ⟨.inr (.inl hb), by omega, fun _ => hbf⟩
        · by_cases h39' : z.pc = 39
          · have hb : b.pc = 40 := by rw [hbe, mma_next hd th (ha.trans h39') hv]
            exact ⟨.inr (.inl (by omega)), by omega, fun _ => hbf⟩
          · obtain ⟨-, -, h3, h4, -⟩ := tail_line hd th (by omega) hv
            rw [ha, ← hbe] at h3
            rw [← hbe] at h4
            exact ⟨h3, h4, fun _ => hbf⟩
    have hb1 : 18 ≤ b.pc := by omega
    obtain ⟨hT', hA'⟩ := tail_later th hb1 (by omega) (fun h => absurd h (by omega)) hb29 ⟨z2, hrest⟩
    refine ⟨fun r' hr' => ?_, fun i r1 hi ha => ?_⟩
    · rcases List.mem_cons.1 hr' with rfl | h
      · exact hT
      · exact hT' r' h
    · rcases i with _ | i
      · obtain rfl : r = r1 := by simpa using hi
        obtain ⟨hz, hb⟩ := hA ha
        refine ⟨by omega, fun j r' hj ha' => ?_⟩
        rcases j with _ | j
        · rfl
        · have := (hA' j r' (by simpa using hj) ha').1
          omega
      · have hb := (hA' i r1 (by simpa using hi) ha).1
        refine ⟨by omega, fun j r' hj ha' => ?_⟩
        rcases j with _ | j
        · obtain rfl : r = r' := by simpa using hj
          have := hA ha'
          omega
        · rw [(hA' i r1 (by simpa using hi) ha).2 j r' (by simpa using hj) ha']

end Tail
/-! ## Where a run stops with no step -/

/-- **A run's state at a line records past a failed line start from**: its count, its first `bar.sync 0` passed, and,
but where it stopped at the free (line 29), no arrival at its second. -/
theorem cross_facts {env : Env Reg Loc} {t : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : A env t s rs)
    (hc : s.pc ∈ [18, 19, 24, 26, 28, 39, 41]) :
    (t < 32 → 2 ≤ s.meets) ∧ 1 ≤ s.meets ∧ bp 0 t + 2 ≤ rs.length ∧
      (s.pc ≠ 28 → ∀ j y, (bp 1 t, 2, j, y) ∉ positions rs) := by
  have hlt : ∀ {j y}, (bp 1 t, 2, j, y) ∈ positions rs → bp 1 t < rs.length := fun h =>
    (positions_prefix (List.prefix_refl _) h).2
  have hbad : ∀ {rs0 : List (StepOut Loc)} {m c : Nat} {i : Offers}, rs = rs0 ++ [badRec env m c i] →
      rs0.length = bp 1 t → ∀ j y, (bp 1 t, 2, j, y) ∉ positions rs := by
    rintro rs0 m c i rfl hl j y hy
    have hx := ownAt_of_mem (runs := fun _ : Unit => rs0 ++ [badRec env m c i]) (t := ()) hy
    simp [ownAt, ← hl, badRec] at hx
  obtain ⟨-, hA⟩ := hA
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with h | h | h | h | h | h | h <;> rw [h] at hA ⊢ <;> simp only [ann] at hA
  · obtain ⟨ht, hm, -, a, rs0, v, w, -, hB, ⟨-, rfl⟩ | ⟨-, i, ls, x, m, -, -, -, rfl⟩⟩ := hA <;>
    · have := hB.shaped.2
      simp only [ht, ↓reduceIte] at this
      refine ⟨fun _ => by omega, by omega, by simp [bp, ht, this]; omega,
        fun _ j y hy => absurd (hlt hy) (by simp [bp, ht, this]; omega)⟩
  · obtain ⟨ht, hm, -, a, m, -, -, ⟨-, hL⟩ | ⟨-, rs0, i, hL, -, rfl⟩⟩ := hA <;>
    · have := (hL.shaped ht).2
      refine ⟨fun _ => by omega, by omega, by simp [bp, ht, this] <;> omega,
        fun _ j y hy => absurd (hlt hy) (by simp [bp, ht, this])⟩
  · obtain ⟨-, ht, hm, a, m, rs0, i, u0, w0, vp, np, -, -, hL, -, -, rfl⟩ := hA
    have := (hL.shaped ht).2
    refine ⟨fun _ => by omega, by omega, by simp [bp, ht, this]; omega,
      fun _ j y hy => absurd (hlt hy) (by simp [bp, ht, this]; omega)⟩
  · obtain ⟨ht, hm, a, -, ⟨-, hS⟩ | ⟨-, rs0, i, hS, -, rfl⟩⟩ := hA
    · have := (hS.shaped ht).2
      refine ⟨fun _ => by omega, by omega, by simp [bp, ht, this]; omega,
        fun _ j y hy => absurd (hlt hy) (by simp [bp, ht, this])⟩
    · have := (hS.shaped ht).2
      exact ⟨fun _ => by omega, by omega, by simp [bp, ht, this], fun _ => hbad rfl (by simp [bp, ht, this])⟩
  · obtain ⟨ht, hm, a, rs0, i, u0, w0, u, w, -, hS, ⟨-, rfl⟩ | ⟨-, i', -, rfl⟩⟩ := hA <;>
    · have := (hS.shaped ht).2
      exact ⟨fun _ => by omega, by omega, by simp [bp, ht, this] <;> omega, fun h => absurd rfl h⟩
  · obtain ⟨-, rfl, hm, a, rs0, -, hB, -, -, -, rfl⟩ := hA
    have := hB.shaped.2
    simp only [show ¬(32 : Nat) < 32 by norm_num, ↓reduceIte] at this
    exact ⟨fun h => by omega, by omega, by simp [bp, this],
      fun _ j y hy => absurd (hlt hy) (by simp [bp, o32, this])⟩
  · obtain ⟨ht, hm, ⟨-, hW⟩ | ⟨-, rs0, i, hW, -, rfl⟩⟩ := hA
    · have := (hW.shaped ht).2
      exact ⟨fun h => by omega, by omega, by simp [bp, show ¬t < 32 by omega, this]; unfold o32; split_ifs <;> omega,
        fun _ j y hy => absurd (hlt hy) (by simp [bp, show ¬t < 32 by omega, this])⟩
    · have := (hW.shaped ht).2
      exact ⟨fun h => by omega, by omega, by simp [bp, show ¬t < 32 by omega, this]; unfold o32; split_ifs <;> omega,
        fun _ => hbad rfl (by simp [bp, show ¬t < 32 by omega, this])⟩


/-- **A run's meeting** is its warp's meeting `m`, offering `offers`' `m`th at any unit `b`, but at the `tcgen05.ld`
and the free (records `17 + o0 t` and `27 + o0 t`), which offer the address the lane loaded (`run_offer`,
`free_offer`). -/
theorem meet_run {d : KDecoded} {fill : Nat} {out : Alloc} {t : Th fill out} {k : Nat} {s : TState Reg}
    {rs : List (StepOut Loc)} (hs : ann ((launch fill out).env d t.1 t.2) t.2 k s rs) (b : Nat) {i kk j : Nat}
    {l : Loc} {o : Offer} {y : Offers} (hm : (i, kk, j, Ev.meet l o y) ∈ positions rs) :
    ∃ m, l = .meet t.1 ((t.2 : Nat) / 32) m ∧ ((offers b ((t.2 : Nat) / 32))[m]? = some o ∨
      (t.2 : Nat) < 32 ∧ (i = 17 + o0 t.2 ∧ m = 2 ∨ i = 27 + o0 t.2 ∧ m = 5)) := by
  have hsh := (shape hs).1 _ _ _ _ hm
  simp only [Shape, Shape0, Shape1, SyncEv, BarEv] at hsh
  cases_type* Or And Exists
  all_goals subst_vars
  all_goals first
    | contradiction
    | (obtain ⟨rfl, rfl, rfl⟩ := Ev.meet.inj ‹Ev.meet _ _ _ = Ev.meet _ _ _›
       refine ⟨_, rfl, ?_⟩
       rcases Nat.lt_or_ge (t.2 : Nat) 32 with hw | hw
       · first
           | (right; exact ⟨hw, .inl ⟨rfl, rfl⟩⟩)
           | (right; exact ⟨hw, .inr ⟨rfl, rfl⟩⟩)
           | (left; simp [offers, hw]; done)
           | (exfalso; omega)
       · first
           | (left; simp [offers, Nat.not_lt.2 hw]; done)
           | (exfalso; omega))

section Cross

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {fill : Nat} {out : Alloc}
  (hob : ∀ t < 32, (((launch fill out).env d 0 t).bytes (.sp .global) 4 4 ((out.base + t * 4) % 2 ^ 64)).isSome)
include hd hob

/-- **Where a run stops with no step**: faulted, at a meeting (`fault_last`'s lines); else at a line whose step its
loads decide (`progress`). -/
theorem stuck_line (th : Th fill out) {s : TState Reg} {rs : List (StepOut Loc)}
    (hA : A ((launch fill out).env d th.1 th.2) th.2 s rs) (hn : Prog.NoStep ((launch fill out).env d th.1 th.2) s) :
    s.fault = true ∧ s.pc ∈ [3, 13, 18, 19, 26, 28, 41] ∨ s.fault = false ∧ s.pc ∈ [18, 24, 28, 39] := by
  cases hf : s.fault
  · refine .inr ⟨rfl, ?_⟩
    by_contra hsp
    obtain ⟨r, s', hv, -⟩ := th_progress hd hob th (b := 0) (by norm_num) hA (fun h => absurd h hsp) hf hn.1
    exact hn.2 r s' hv
  · refine .inl ⟨rfl, ?_⟩
    by_contra hsp
    obtain ⟨hle, hA⟩ := hA
    obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
    rw [hpc] at hA hle hsp
    interval_cases k
    all_goals try (simp at hsp; done)
    all_goals simp only [ann] at hA
    all_goals exact absurd hA.1 (by simp [hf])

variable {runs issued : Th fill out → List (StepOut Loc)}
  (hb : ∀ t, ∃ s tail, Run ((launch fill out).env d t.1 t.2) ((launch fill out).env d t.1 t.2).start (runs t) s ∧
    issued t = runs t ++ tail ∧ (tail = [] ∨ Prog.NoStep ((launch fill out).env d t.1 t.2) s ∧
      Prog.Later ((launch fill out).env d t.1 t.2) s tail))
  (hmet : ((launch fill out).prog d).Met issued)
include hb hmet

/-- **No run stops before its first `bar.sync 0` is passed**: a stuck lane there failed its allocation's or first
barrier's meeting (`stuck_line`); at the one with the lowest count, every record meeting there is a run's, past
records meeting at or above their lane's count (`Warp.issued_meets`), and a run's offer there is its warp's
(`meet_run`), so the meeting holds (`Prog.Met.all`). -/
theorem cross_line (t : Th fill out) {s : TState Reg}
    (hr : Run ((launch fill out).env d t.1 t.2) ((launch fill out).env d t.1 t.2).start (runs t) s)
    (hn : Prog.NoStep ((launch fill out).env d t.1 t.2) s) : s.pc ∈ [18, 19, 24, 26, 28, 39, 41] := by
  classical
  have hA : ∀ {t : Th fill out} {s : TState Reg}, Run ((launch fill out).env d t.1 t.2)
      ((launch fill out).env d t.1 t.2).start (runs t) s → A ((launch fill out).env d t.1 t.2) t.2 s (runs t) :=
    fun g => ((th_annot hd _).run g).1
  by_contra hne
  have hex : ∃ n, ∃ (t : Th fill out) (s : TState Reg), Run ((launch fill out).env d t.1 t.2)
      ((launch fill out).env d t.1 t.2).start (runs t) s ∧ Prog.NoStep ((launch fill out).env d t.1 t.2) s ∧
      s.pc ≤ 13 ∧ s.meets + s.fault.toNat = n := by
    refine ⟨_, t, s, hr, hn, ?_, rfl⟩
    rcases stuck_line hd hob t (hA hr) hn with ⟨-, h⟩ | ⟨-, h⟩ <;> simp at h hne <;> omega
  obtain ⟨t0, s0, hr0, hn0, h13, hc0⟩ := Nat.find_spec hex
  obtain ⟨hf0, hl0⟩ : s0.fault = true ∧ (s0.pc = 3 ∨ s0.pc = 13) := by
    rcases stuck_line hd hob t0 (hA hr0) hn0 with ⟨hf, h⟩ | ⟨-, h⟩ <;> simp at h
    · exact ⟨hf, by omega⟩
    · omega
  have ht64 : (t0.2 : Nat) < 64 := KLaunch.tid_lt t0.2
  -- its failed meeting, its warp's meeting `m ≤ 1`
  obtain ⟨rs0, c, x, m, i, hrs, hck, hm, ho, hm1⟩ : ∃ rs0 c x m i,
      runs t0 = rs0 ++ [met1 ((launch fill out).env d t0.1 t0.2) m c x i] ∧
      (i.all (·.site == c) && i.all (·.arg == x)) = false ∧ s0.meets = m ∧
      (offers 0 ((t0.2 : Nat) / 32))[m]? = some ⟨c, x⟩ ∧ m + (t0.2 : Nat) / 32 ≤ 1 := by
    have hA0 := (hA hr0).2
    rcases hl0 with h | h <;> rw [h] at hA0 <;> simp only [ann] at hA0
    · obtain ⟨ht, hm, -, -, ⟨hf', -⟩ | ⟨-, i, hc, hrs⟩⟩ := hA0
      · simp [hf0] at hf'
      · have hw : (t0.2 : Nat) / 32 = 0 := by omega
        exact ⟨[e, e, e], 3, Nat.pair 32 1160, 0, i, hrs, by simpa [ArgOk] using hc, hm, by simp [offers, hw], by omega⟩
    · obtain ⟨hm, -, -, ⟨hf', -⟩ | ⟨-, rs0, i, -, hc, hrs⟩⟩ := hA0
      · simp [hf0] at hf'
      · refine ⟨rs0, 13, 0, m14 t0.2, i, hrs, hc, hm, ?_, ?_⟩ <;> unfold m14 <;> split_ifs with hw
        · simp [offers, show (t0.2 : Nat) / 32 = 0 by omega]
        · simp [offers, show (t0.2 : Nat) / 32 = 1 by omega]
        · omega
        · omega
  have hme : ∀ (u : Th fill out) m', ((launch fill out).env d u.1 u.2).meet m' = Loc.meet u.1 ((u.2 : Nat) / 32) m' :=
    fun u m' => by simp [KLaunch.env, Front.threadEnv]
  -- every record meeting there offers the same
  have hmate : ∀ t' i' k' j' o y, ownAt issued t' i' k' j' =
      some (.meet (((launch fill out).env d t0.1 t0.2).meet m) o y) → o = ⟨c, x⟩ := by
    intro t' i' k' j' o y h'
    obtain ⟨s', tail', hr', he', ht'⟩ := hb t'
    have hloc : ∀ m', Loc.meet t'.1 ((t'.2 : Nat) / 32) m' = ((launch fill out).env d t0.1 t0.2).meet m →
        m' = m ∧ (t'.2 : Nat) / 32 = (t0.2 : Nat) / 32 := fun m' hl => by
      rw [hme] at hl
      exact ⟨(Loc.meet.inj hl).2.2, (Loc.meet.inj hl).2.1⟩
    by_cases hi' : i' < (runs t').length
    · have hp : (i', k', j', Ev.meet (((launch fill out).env d t0.1 t0.2).meet m) o y) ∈ positions (runs t') :=
        ownAt_mem (by simpa [ownAt, he', List.getElem?_append_left hi'] using h')
      obtain ⟨m', hl', hm'⟩ := meet_run (hA hr').2 0 hp
      obtain ⟨rfl, hw⟩ := hloc m' hl'.symm
      rcases hm' with hm' | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
      · rw [hw, ho] at hm'
        exact (Option.some.inj hm').symm
      all_goals omega
    · rcases ht' with rfl | ⟨hn', hL'⟩
      · simp [ownAt, he', Nat.not_lt.1 hi'] at h'
      obtain ⟨rec, hrec, hk⟩ := Option.bind_eq_some_iff.1 h'
      rw [he', List.getElem?_append_right (Nat.not_lt.1 hi')] at hrec
      obtain ⟨m', hm', hl'⟩ := (Warp.issued_meets hr' hL').2 _ o y
        (Warp.meetIn_of_mem (List.mem_of_getElem? hrec) ⟨k', j', hk⟩)
      obtain ⟨rfl, hw⟩ := hloc m' (by rw [← hme]; exact hl'.symm)
      have ht' : ((t'.2 : Nat) < 32 ↔ (t0.2 : Nat) < 32) := by have := KLaunch.tid_lt t'.2; omega
      by_cases h13' : s'.pc ≤ 13
      · have h1 := Nat.find_min' hex ⟨t', s', hr', hn', h13', rfl⟩
        rw [← hc0, hf0, hm] at h1
        simp only [Bool.toNat_true] at h1
        omega
      · have hc' : s'.pc ∈ [18, 19, 24, 26, 28, 39, 41] := by
          rcases stuck_line hd hob t' (hA hr') hn' with ⟨-, h⟩ | ⟨-, h⟩ <;> simp at h ⊢ <;> omega
        have := cross_facts (hA hr') hc'
        omega
  obtain ⟨-, tail0, -, he0, -⟩ := hb t0
  have hm0 : ownAt issued t0 rs0.length 0 0 =
      some (.meet (((launch fill out).env d t0.1 t0.2).meet m) ⟨c, x⟩ i) := by
    simp [ownAt, he0, hrs, met1]
  have hall : ∀ p : Offer → Bool, p ⟨c, x⟩ = true → i.all p = true := fun p hp =>
    Prog.Met.all hmet hm0 fun t' i' k' j' o y h' => by rw [hmate t' i' k' j' o y h']; exact hp
  rw [hall (·.site == c) (by simp), hall (·.arg == x) (by simp)] at hck
  simp at hck

/-- **Every thread's records past its run** keep `Tail` (`cross_line`, `tail_later`, `cross_facts`). -/
theorem lane_tail (t : Th fill out) : Tail ((launch fill out).env d t.1 t.2) t.2 (runs t) (issued t) := by
  obtain ⟨s, tail, hr, he, ht⟩ := hb t
  rw [he]
  rcases ht with rfl | ⟨hn, hL⟩
  · rw [List.append_nil]; exact Tail.refl
  · have hc := cross_line hd hob hb hmet t hr hn
    obtain ⟨-, -, h2, h4⟩ := cross_facts ((th_annot hd t).run hr).1 hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    obtain ⟨hT, hU⟩ := tail_later hd t (by omega) (by omega) (fun _ => hn) (fun h => by omega) hL
    refine ⟨List.prefix_append _ _, fun i r hi hr' => ?_, fun _ => h2, fun i i' r r' hi hi' hr1 hr2 ha ha' => ?_⟩
    · rw [List.getElem?_append_right hi] at hr'
      have hm := List.mem_of_getElem? hr'
      exact ⟨hT r hm, fun l o y h => let ⟨m, _, e⟩ := (Warp.issued_meets hr hL).2 l o y (Warp.meetIn_of_mem hm h); ⟨m, e⟩⟩
    rw [List.getElem?_append_right hi] at hr1
    rw [List.getElem?_append_right hi'] at hr2
    obtain ⟨hb', hu⟩ := hU _ r hr1 ha
    exact ⟨by have := hu _ r' hr2 ha'; omega, h4 (by omega)⟩

end Cross


section Exec

variable {d : KDecoded} {fill : Nat} {out : Alloc} {runs issued : Th fill out → List (StepOut Loc)}
  (hA : ∀ th, ∃ k s, ann ((launch fill out).env d th.1 th.2) th.2 k s (runs th))
  (hT : ∀ th, Tail ((launch fill out).env d th.1 th.2) th.2 (runs th) (issued th))
  {E : Type} {X : Exec (ids (Th fill out) Nat Nat Loc) E} (hx : ((launch fill out).prog d).Executes issued X)
  (hd : decodeKernelText text = .ok d) (h : X.Admitted)
include hA hT hx

/-- **The granted unit**: some `b < 16` such that every thread's load of `taddr` (record `bp 0 t + 1`) gives its
register `32·b`. Where lane 0's run passed its allocation, the unit it took: its store of the address is what every
load returns (`taddr_val`), and its columns are cells (`span_lt`). Else no thread loaded: a load follows its
thread's first `bar.sync 0`, whose wait brings lane 0's arrival there (`arr_at`), which its run would have made
(`run_of_issued`), after its allocation. -/
theorem grant_unit (hd : decodeKernelText text = .ok d) (h : X.Admitted) :
    ∃ b < 16, ∀ (t : Th fill out) (r : E) (va : Val),
      X.ev r = .own t (t, bp 0 t.2 + 1) 0 (.acc ⟨ta4, .read .weak .ret va⟩) → ∀ n, Loaded 4 va n → n = 32 * b := by
  obtain ⟨t0, h00⟩ : ∃ t0 : Th fill out, (t0.2 : Nat) = 0 :=
    ⟨(⟨0, by simp [KLaunch.nctas, KLaunch.line]⟩, ⟨0, by simp [KLaunch.nthreads, KLaunch.line]⟩), rfl⟩
  obtain ⟨k0, s0, hs0⟩ := hA t0
  obtain ⟨name, -, -, hn, -⟩ := id hx
  by_cases hl : 14 ≤ (runs t0).length
  · rcases (upto0 hs0 (by omega)).a4 (by omega) with ⟨rs0, ⟨ii, u0, w0, b, v, u, cs, w, w', hc, rfl⟩, hp⟩ | ⟨i, hi⟩
    · have hlt := span_lt (hc h00).2
      have hg : (3, 4, 0, Ev.acc ⟨ta4, .write .weak (32 * b)⟩) ∈ positions (runs t0) :=
        (positions_prefix hp (by simp [positions, posFrom, e, alloc, sync, grant, h00])).1
      obtain ⟨g, hge⟩ := hx.own_event ((ownAt_prefix fun t => (hT t).1).1 (ownAt_of_mem hg))
      norm_num at hlt
      refine ⟨b % 134217728, by omega, fun t r va hr n hn => ?_⟩
      rw [taddr_val hA hT hx hd h h00 hge hr] at hn
      simp only [Loaded] at hn
      norm_num at hn
      omega
    · rw [hi] at hl; simp at hl
  · refine ⟨0, by norm_num, fun t r va hr _ _ => ?_⟩
    exfalso
    obtain ⟨i, j, hr', -, hj⟩ := Prog.own_name hn hr
    obtain rfl := (Prod.mk.inj hr').2
    have hlt := (positions_prefix (List.prefix_refl _) (run_of_issued hT hj (by omega))).2
    obtain ⟨-, bw, w, -, -, hbw⟩ := bar_at hA hT hx hd h t (m := 0) (by norm_num) (by omega)
    obtain ⟨a0, ha0, -⟩ := arr_at hA hT hx hd h (m := 0) (by norm_num) ⟨_, _, _, hbw⟩ t0 (.inl rfl)
    obtain ⟨i0, j0, hr0, -, hj0⟩ := Prog.own_name hn ha0
    obtain rfl := (Prod.mk.inj hr0).2
    have := (positions_prefix (List.prefix_refl _) (run_of_issued hT hj0 (by omega))).2
    rw [show bp 0 t0.2 = 13 by simp [bp, o0, h00]] at this
    omega

/-- **A run's loads decide no step away** (`Steps`) at the granted unit: its load of `taddr` is its record
`bp 0 t + 1` (`Shape`), which gives its register `32·b`; its load of the output pointer returns the argument
(`out_num`). -/
theorem load_steps (hd : decodeKernelText text = .ok d) (h : X.Admitted) {b : Nat} (hb16 : b < 16)
    (hb : ∀ (t : Th fill out) (r : E) (va : Val),
      X.ev r = .own t (t, bp 0 t.2 + 1) 0 (.acc ⟨ta4, .read .weak .ret va⟩) → ∀ n, Loaded 4 va n → n = 32 * b)
    (t : Th fill out) : ∀ r ∈ runs t, Steps (launch fill out) d b r := by
  intro r hr fp v n hfp hrv hn
  subst hrv
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
  have hpos := mem_positions hi
  obtain ⟨e', he⟩ := hx.own_event ((ownAt_prefix fun t => (hT t).1).1 (ownAt_of_mem hpos))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hfp
  rcases hfp with rfl | rfl
  · obtain ⟨k0, s, hs⟩ := hA t
    have hsh := (shape hs).1 _ _ _ _ hpos
    have hne1 : ta4 ≠ q4 := by decide
    have hne2 : ta4 ≠ p8 := by decide
    have hi1 : i = bp 0 t.2 + 1 := by
      clear hd
      simp only [Shape, Shape0, Shape1, SyncEv, BarEv] at hsh
      cases_type* Or And Exists
      all_goals subst_vars
      all_goals first
        | contradiction
        | (have hy := ‹Ev.acc _ = Ev.acc _›; simp [hne1, hne2] at hy; done)
        | (simp only [bp]; split_ifs <;> omega)
    subst hi1
    rw [show ta4.length = 4 from rfl] at hn ⊢
    have h32 := hb t e' v he n hn
    simp only [pick, ↓reduceIte, Loaded]
    norm_num
    omega
  · have hne : p8 ≠ ta4 := by decide
    rw [show p8.length = 8 from rfl] at hn ⊢
    have hnp := out_num hA hT hx hd h he hn
    simp only [pick, hne, ↓reduceIte, inits_p8 hd, Loaded]
    rw [hnp, Nat.mod_mod]

/-- **A run's meeting is its warp's meeting `m`, offering `offers`' `m`th** at the granted unit: by its position's shape
(`meet_run`), the `tcgen05.ld`'s and the free's offering the address its lane loaded (`run_offer`, `free_offer`), the
granted one. -/
theorem meet_offer {b : Nat} (hb16 : b < 16) (hb : ∀ (t : Th fill out) (r : E) (va : Val),
      X.ev r = .own t (t, bp 0 t.2 + 1) 0 (.acc ⟨ta4, .read .weak .ret va⟩) → ∀ n, Loaded 4 va n → n = 32 * b)
    {t : Th fill out} {i k j : Nat} {l : Loc} {o : Offer} {y : Offers} (hm : ownAt runs t i k j = some (.meet l o y)) :
    ∃ m, l = .meet t.1 ((t.2 : Nat) / 32) m ∧ (offers b ((t.2 : Nat) / 32))[m]? = some o := by
  obtain ⟨k', s, hs⟩ := hA t
  have hev : ∀ {p}, p ∈ positions (runs t) → ∃ e, X.ev e = .own t (t, p.1) p.2.1 p.2.2.2 := fun hp =>
    hx.own_event ((ownAt_prefix fun t => (hT t).1).1 (ownAt_of_mem hp))
  obtain ⟨m, rfl, hm'⟩ := meet_run hs b (ownAt_mem hm)
  refine ⟨m, rfl, ?_⟩
  rcases hm' with hm' | ⟨ht, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hm'
  · obtain ⟨va, a, hva, hpos, ho⟩ := run_offer hs ht (ownAt_mem hm)
    obtain ⟨r, hr⟩ := hev hpos
    rw [ho, hb t r va hr a hva, Nat.mod_eq_of_lt (show 32 * b < 2 ^ 32 by norm_num; omega)]
    simp [offers, ht]
  · obtain ⟨va, a, hva, hpos, ho⟩ := free_offer hs ht (ownAt_mem hm)
    obtain ⟨r, hr⟩ := hev hpos
    rw [ho, hb t r va hr a hva]
    simp [offers, ht]

/-- **A stuck lane whose meetings hold only runs' records is not faulted** (`Prog.Stuck.prefix_meetings` gives one):
every run's meeting at a location offers its warp's `m`th offer (`meet_offer`), so the instance holds that offer alone
and passes its checks, while a faulted thread's last record is a failed meeting (`fault_last`). -/
theorem no_fault (hmet : ((launch fill out).prog d).Met issued) {b : Nat} (hb16 : b < 16)
    (hb : ∀ (t : Th fill out) (r : E) (va : Val),
      X.ev r = .own t (t, bp 0 t.2 + 1) 0 (.acc ⟨ta4, .read .weak .ret va⟩) → ∀ n, Loaded 4 va n → n = 32 * b)
    (t : Th fill out) {s : TState Reg} (hAs : A ((launch fill out).env d t.1 t.2) t.2 s (runs t))
    (hmin : ∀ i k j l x ins, ownAt runs t i k j = some (.meet l x ins) →
      ∀ u i' k' j' y ins', ownAt issued u i' k' j' = some (.meet l y ins') → i' < (runs u).length) :
    s.fault = false := by
  cases hf : s.fault
  · rfl
  · exfalso
    obtain ⟨rs0, m, c, x, i, hc, hr⟩ := fault_last hAs hf
    obtain ⟨kk, l, hm⟩ : ∃ kk l, ownAt runs t rs0.length kk 0 = some (.meet l ⟨c, x⟩ i) := by
      rcases hr with hr | ⟨rfl, ls, y, n, hr⟩
      · exact ⟨0, ((launch fill out).env d t.1 t.2).meet m, by simp [ownAt, hr, met1]⟩
      · exact ⟨1, ((launch fill out).env d t.1 t.2).meet 2, by simp [ownAt, hr, tldBad]⟩
    obtain ⟨m', hl, ho⟩ := meet_offer hA hT hx hb16 hb hm
    have hall : ∀ p : Offer → Bool, p ⟨c, x⟩ = true → i.all p = true := fun p hp =>
      Prog.Met.all hmet ((ownAt_prefix fun t => (hT t).1).1 hm) fun t' i' k' j' o' y' h' => by
        obtain ⟨m'', hl', ho'⟩ := meet_offer hA hT hx hb16 hb
          ((ownAt_prefix fun t => (hT t).1).2 (hmin _ _ _ _ _ _ hm _ _ _ _ _ _ h') h')
        rw [hl] at hl'
        obtain ⟨-, hw, rfl⟩ := Loc.meet.inj hl'
        rw [← hw, ho] at ho'
        cases ho'
        exact hp
    rw [hall (·.site == c) (by simp), hall (·.arg == x) (by simp)] at hc
    simp at hc

end Exec

/-- **No thread is stuck** (`¬Prog.Undefined`), for every launch of the kernel's one CTA of 64 threads (`launch`) the
contract admits (`KLaunch.Admits`, met by `admits`) whose output allocation is 4-aligned with room for 32 words: no
run of the launch's threads, with records issued past failed lines, meeting the instances read off them (`Prog.Met`),
with an admitted execution, leaves a thread where no step is valid. Records past a run keep `Tail` (`lane_tail`), so
every thread's loads decide no step away at the granted unit (`grant_unit`, `load_steps`); the stuck lane with the
fewest meetings meets only the runs' records (`Prog.Stuck.prefix_meetings`), so no meeting of it failed (`no_fault`),
and it has a step (`th_progress`). -/
theorem defined {d : KDecoded} (hd : decodeKernelText text = .ok d) {fill : Nat} {out : Alloc}
    (hℓ : (launch fill out).Admits d) (hroom : 128 ≤ out.size) (hal : out.base % 4 = 0) :
    ¬((launch fill out).prog d).Undefined := by
  rintro ⟨runs, hstuck, issued, hb, hmet, -, E, X, hx, hadm⟩
  have hob := out_words hd hℓ hroom hal
  have hA : ∀ th, ∃ k s, ann ((launch fill out).env d th.1 th.2) th.2 k s (runs th) := fun th => by
    obtain ⟨s, _, g, -⟩ := hb th
    exact ⟨_, s, th_ann hd th g⟩
  have hT := lane_tail hd hob hb hmet
  obtain ⟨b, hb16, hbu⟩ := grant_unit hA hT hx hd hadm
  obtain ⟨th, s, hs, ⟨hxs, hns⟩, hmin⟩ := Prog.Stuck.prefix_meetings (P := (launch fill out).prog d)
    hstuck hb fun _ _ _ _ h => (Loc.meet.inj h).2.2
  have hAs := ((th_annot hd th).run hs).1
  obtain ⟨r, s', hv, -⟩ := th_progress hd hob th hb16 hAs (fun _ => load_steps hA hT hx hd hadm hb16 hbu th)
    (no_fault hA hT hx hmet hb16 hbu th hAs hmin) hxs
  exact hns r s' hv

/-- **The contract admits the launches `defined` covers**, so its premises can be met: one CTA of 64 threads, any fill
word below `2^32` (the second parameter's 4 bytes) and any output allocation below the shared window (`sharedGeneric`),
where a generic address names no declared variable's byte (`KDecoded.Is.locateIn_eq`). -/
theorem admits {d : KDecoded} (hd : decodeKernelText text = .ok d) {fill : Nat} {out : Alloc} (hfill : fill < 2 ^ 32)
    (hout : out.base + out.size ≤ sharedGeneric) : (launch fill out).Admits d := by
  have hD := KDecoded.is_of decoded hd
  have hdirs := KDecoded.dirs_of (by native_decide : (decodeKernelText text).toOption.map (·.dirs) = some []) hd
  have hsg : sharedGeneric = 2 ^ 40 := rfl
  refine ⟨by simp [KLaunch.line], by simp [KLaunch.line], by simp [KLaunch.line, hD.params, params], fun q n h => ?_,
    fun A hA => ?_, fun k k' A A' hk hk' hne => ?_, fun A hA c' t' n h1 h2 => ?_, by simp [KLaunch.line],
    by simp [KLaunch.line], KLaunch.single rfl hD.peers
      (by rw [hdirs]; exact (by decide : PTX.Launchable [] false (1, 1, 1) (64, 1, 1) (1, 1, 1)))⟩
  · simp only [hD.params, params, KLaunch.line, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num <;> omega
  · simp only [KLaunch.line, List.mem_singleton] at hA
    subst hA
    omega
  · rcases k with _ | k <;> rcases k' with _ | k' <;> simp_all [KLaunch.line]
  · simp only [KLaunch.line, List.mem_singleton] at hA
    subst hA
    rw [hD.locateIn_eq (.inl rfl) (by rfl), ite_eq_right (by omega)]

#print axioms defined
#print axioms admits

end Lachesis.MmaHandoff
