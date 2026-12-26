import Kernels.MegaMoeEightGpus.Hits

/-! # What the asynchronous lines record, kind by kind -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec

variable {e : Env Nat Loc} {ρ : Valuation} {s s' : State} {r : Rec}

theorem bind_iff {α β : Type} {x : Option α} {f : α → Option β} {b : β} : (x >>= f) = some b ↔ ∃ a, x = some a ∧ f a = some b := Option.bind_eq_some_iff

theorem guard_iff {p : Prop} [Decidable p] {u : Unit} : (guard p : Option Unit) = some u ↔ p := by simp [guard]

namespace Nx
variable (N : Nx e ρ s r s')
include N

theorem rec_commit {a m : Src Nat} (hl : line s.pc = (none, .commit a (some m))) (hv : Valid e s r s') :
    ∃ (v vm : Nat) (us : Nat → Val), s.val e a = some v ∧ s.val e m = some vm ∧ (e.dests .cluster (some vm)).zipIdx.mapM (fun ((dw, ad), u) => (do pure [(.signal (← e.mbar dw (← ad v)) (.mb 1 0) (us u) : Access Loc Nat .unit)] : Option (List (Access Loc Nat .unit)))) = some r.unit ∧ r.own = [r.unit.map fun _ => .issue .commit] := by
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  simp only [Instr.step] at h
  replace h := bind_iff.1 h
  obtain ⟨v, h1, h⟩ := h
  replace h := bind_iff.1 h
  obtain ⟨m', h2, h⟩ := h
  replace h := bind_iff.1 h
  obtain ⟨_, -, h⟩ := h
  replace h := bind_iff.1 h
  obtain ⟨us, h3, h⟩ := h
  cases h4 : s.val e m with
  | none => simp only [Option.mapM_some, h4] at h2; cases h2
  | some vm =>
    simp only [Option.mapM_some, h4] at h2; cases h2
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨v, vm, fun u => told.unit u 0, h1, rfl, h3, rfl⟩

/-- A bulk copy of bytes, or of a tile of a map that the launch placed: one unit, its read, its writes, its signal. -/
theorem rec_bulk {dw sw : Win} {dst src : Src Nat} {sz : Span Nat} {mb : Option (Src Nat)} (hl : line s.pc = (none, .cpBulk dw sw dst src sz mb none false)) (hv : Valid e s r s')
    (hm : (∃ k, sz = .bytes k) ∨ ∀ v, s.val e (if sw = .sp .global then src else dst) = some v → (e.tmap v).isSome) :
    ∃ vd vs vm ps ls ld lf sg u0 u1, s.val e dst = some vd ∧ s.val e src = some vs ∧ mb.mapM (s.val e) = some vm ∧ e.copies s dw sw vd vs (e.tmap (if sw = .sp .global then vs else vd)) sz = some ps ∧
      ((ps.filter (·.1.isSome)).filterMap (·.1)).mapM (e.locate sw 1) = some ls ∧ (ps.filter (·.1.isSome)).mapM (fun p => e.locate dw 1 p.2) = some ld ∧ (ps.filter (!·.1.isSome)).mapM (fun p => e.locate dw 1 p.2) = some lf ∧
      vm.mapM (fun m => (e.mbar dw m).map fun l => Access.signal l (.mb 0 (-ps.length)) u1) = some sg ∧
      r = ⟨[[.issue (if vm.isSome then .bulkMb else .bulkGroup)]], [[⟨ls, .read .weak (.feed .src) u0⟩, ⟨ld, .copy 0⟩] ++ sg.toList ++ (if lf.isEmpty then [] else [⟨lf, .write .weak 0⟩])]⟩ := by
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  simp only [Instr.step] at h
  replace h := bind_iff.1 h
  obtain ⟨vd, h1, h⟩ := h
  replace h := bind_iff.1 h
  obtain ⟨vs, h2, h⟩ := h
  replace h := bind_iff.1 h
  obtain ⟨vm, h3, h⟩ := h
  replace h := bind_iff.1 h
  obtain ⟨_, -, h⟩ := h
  replace h := bind_iff.1 h
  obtain ⟨_, -, h⟩ := h
  replace h := bind_iff.1 h
  obtain ⟨_, -, h⟩ := h
  replace h := bind_iff.1 h
  obtain ⟨lm, hlm, h⟩ := h
  have : lm = none := by
    rcases hm with ⟨k, rfl⟩ | hm
    · simpa using hlm.symm
    · obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (hm (if sw = .sp .global then vs else vd) (by split <;> assumption))
      rw [hm] at hlm; simpa using hlm.symm
  subst this
  clear hlm
  replace h := bind_iff.1 h
  obtain ⟨cm, h4, h⟩ := h
  obtain rfl : none = cm := Option.some.inj h4
  replace h := bind_iff.1 h
  obtain ⟨_, hg, h⟩ := h
  have hg := guard_iff.1 hg
  replace hg := hg.1.resolve_right (by simp)
  obtain ⟨us, hus⟩ := Option.isSome_iff_exists.1 hg
  rw [hus] at h
  simp only [Option.isSome_some, ite_true, Option.getD_some] at h
  replace h := (Prod.mk.inj (Option.some.inj h)).1
  replace hus := bind_iff.1 hus
  obtain ⟨ps, h5, hus⟩ := hus
  replace hus := bind_iff.1 hus
  obtain ⟨ls, h6, hus⟩ := hus
  simp only [Env.dests, List.zipIdx_cons, List.zipIdx_nil, List.mapM_cons, List.mapM_nil] at hus
  replace hus := bind_iff.1 hus
  obtain ⟨u, hu, hus⟩ := hus
  replace hus := bind_iff.1 hus
  obtain ⟨_, hn, hus⟩ := hus
  cases hn
  cases hus
  replace hu := bind_iff.1 hu
  obtain ⟨ld, h7, hu⟩ := hu
  replace hu := bind_iff.1 hu
  obtain ⟨lf, h8, hu⟩ := hu
  replace hu := bind_iff.1 hu
  obtain ⟨sg, h9, hu⟩ := hu
  cases hu
  rw [List.partition_eq_filter_filter] at h6 h7 h8
  refine ⟨vd, vs, vm, ps, ls, ld, lf, sg, told.unit 0 1, told.unit 0 2, h1, h2, h3, by simpa using h5, h6, h7, ?_, ?_, ?_⟩
  · exact h8
  · cases vm with
    | none => exact h9
    | some m =>
      simp only [Option.mapM_some, Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, ite_false, Option.pure_def] at h9 ⊢
      cases hq : e.mbar dw m with
      | none => rw [hq] at h9; cases h9
      | some l => rw [hq] at h9; exact h9
  · rw [← h]; rfl

/-- An MMA: a unit in each block that it spans, its reads and its writes of the result's cells. -/
theorem rec_mma {kd : MmaKind} {a : Src Nat} {o : Nat} {a1 : Src Nat} {aT : Option Nat} {b i : Src Nat} {ms : List (Src Nat)} {sc : Option ((Src Nat × Nat) × (Src Nat × Nat))} {en : Src Nat} (hl : line s.pc = (none, .mma kd a o a1 aT b i ms sc en)) (hv : Valid e s r s') :
    ∃ (x : Mma) (ss : List (Lachesis.Side Loc)) (rs : Nat → List (List Loc × AsyncOperand)) (ds : Nat → List Loc) (v : Nat → Nat) (u : Nat → Nat → Val), e.mmaOf s kd a o a1 aT b i ms sc en = some x ∧ e.sides = some ss ∧
      (∀ h < ss.length, e.mmaReads x ss h = some (rs h) ∧ ∃ c, ss[h]? = some c ∧ e.mmaCells x c.tm ss.length h = some (ds h)) ∧
      r = ⟨[(List.range ss.length).map fun _ => .issue (.mma x.d (x.m, x.n))], (List.range ss.length).map fun h => (rs h).zipIdx.map (fun ((fp, op), j) => ⟨fp, .read .weak (.feed op) (u h j)⟩) ++ if (ds h).isEmpty then [] else [⟨ds h, .write .weak (v h)⟩]⟩ := by
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  simp only [Instr.step] at h
  replace h := bind_iff.1 h
  obtain ⟨x, h1, h⟩ := h
  replace h := bind_iff.1 h
  obtain ⟨ss, h2, h⟩ := h
  replace h := bind_iff.1 h
  obtain ⟨_, -, h⟩ := h
  replace h := bind_iff.1 h
  obtain ⟨f, -, h⟩ := h
  replace h := bind_iff.1 h
  obtain ⟨us, h3, h⟩ := h
  have h := (Prod.mk.inj (Option.some.inj h)).1
  have key : ∀ j < ss.length, ∃ rs ds c v, e.mmaReads x ss j = some rs ∧ ss[j]? = some c ∧ e.mmaCells x c.tm ss.length j = some ds ∧ us[j]? = some (rs.zipIdx.map (fun ((fp, op), q) => (⟨fp, .read .weak (.feed op) (told.unit j q)⟩ : Access Loc Nat .unit)) ++ if ds.isEmpty then [] else [⟨ds, .write .weak v⟩]) := by
    intro j hj
    obtain ⟨hlen, hget⟩ := Front.mapM_getElem? h3
    rw [List.length_range] at hlen
    have := (hget j).trans (List.getElem?_eq_getElem (show j < us.length by omega))
    rw [List.getElem?_range hj, Option.bind_some] at this
    replace this := bind_iff.1 this
    obtain ⟨rs, h4, this⟩ := this
    replace this := bind_iff.1 this
    obtain ⟨c, h5, this⟩ := this
    replace this := bind_iff.1 this
    obtain ⟨ds, h6, this⟩ := this
    exact ⟨rs, ds, c, _, h4, h5, h6, (List.getElem?_eq_getElem (show j < us.length by omega)).trans this.symm⟩
  have hlen := (Front.mapM_getElem? h3).1
  rw [List.length_range] at hlen
  choose! rs ds c v k1 k2 k3 k4 using key
  refine ⟨x, ss, rs, ds, v, told.unit, h1, h2, fun j hj => ⟨k1 j hj, c j hj, k2 j hj, k3 j hj⟩, ?_⟩
  have hus : us = (List.range ss.length).map fun h => (rs h).zipIdx.map (fun ((fp, op), q) => (⟨fp, .read .weak (.feed op) (told.unit h q)⟩ : Access Loc Nat .unit)) ++ if (ds h).isEmpty then [] else [⟨ds h, .write .weak (v h)⟩] := by
    refine List.ext_getElem? fun j => ?_
    by_cases hj : j < ss.length
    · rw [k4 j hj, List.getElem?_map, List.getElem?_range hj]; rfl
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  rw [← h, ← hus]
  congr 2
  refine List.ext_getElem? fun j => ?_
  simp only [List.getElem?_map]
  by_cases hj : j < ss.length
  · rw [List.getElem?_eq_getElem (show j < us.length by omega), List.getElem?_range hj]; rfl
  · rw [List.getElem?_eq_none (show us.length ≤ j by omega), List.getElem?_eq_none (show (List.range ss.length).length ≤ j by simp; omega)]; rfl

/-- A copy of scales into Tensor Memory: a unit in each block, its read of shared memory and its writes of cells. -/
theorem rec_cp {sh : CpShape} {a : Src Nat} {o : Nat} {q : Src Nat} (hl : line s.pc = (none, .tcCp sh a o q)) (hv : Valid e s r s') :
    ∃ (v w : Nat) (dc : Desc) (ss : List (Lachesis.Side Loc)), s.val e a = some v ∧ s.val e q = some w ∧ Desc.of w = some dc ∧ e.sides = some ss ∧
      r.own = [r.unit.map fun _ => .issue (.tcCp (sh != .s4x256b))] ∧ r.unit.length = ss.length * sh.copies.length ∧ ∀ un ∈ r.unit, ∃ c ∈ ss, ∃ q ∈ sh.copies, ∃ ls cs u, un = [⟨ls, .read .weak (.feed .src) u⟩, ⟨cs, .copy 0⟩] ∧
        (sh.words.mapM fun (r, j) => do let (w, a) ← c.sh (e.window + dc.address false 4 r j); e.bytes w 4 4 a).map List.flatten = some ls ∧
        ∃ xs, (sh.words.map fun (r, j) => tmemAt (tmemAt v 0 o) (sh.lane q r) j).mapM (e.locate (.sp .tmem) 1) = some xs ∧ xs.mapM c.tm = some cs := by
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  simp only [Instr.step] at h
  replace h := bind_iff.1 h
  obtain ⟨v, h1, h⟩ := h
  replace h := bind_iff.1 h
  obtain ⟨w, h2, h⟩ := h
  replace h := bind_iff.1 h
  obtain ⟨dc, h3, h⟩ := h
  replace h := bind_iff.1 h
  obtain ⟨_, -, h⟩ := h
  replace h := bind_iff.1 h
  obtain ⟨ss, h4, h⟩ := h
  replace h := bind_iff.1 h
  obtain ⟨us, h5, h⟩ := h
  have h := (Prod.mk.inj (Option.some.inj h)).1
  subst h
  refine ⟨v, w, dc, ss, h1, h2, h3, h4, rfl, ?_, fun un hun => ?_⟩
  · rw [(Front.mapM_getElem? h5).1, List.length_zipIdx, List.length_flatMap]; simp
  · obtain ⟨⟨⟨c, q⟩, n⟩, hc, hun⟩ := mapM_mem h5 un hun
    have hc := List.fst_mem_of_mem_zipIdx hc
    obtain ⟨c', hc1, hc2⟩ := List.mem_flatMap.1 hc
    obtain ⟨q', hq, hc3⟩ := List.mem_map.1 hc2
    cases hc3
    replace hun := bind_iff.1 hun
    obtain ⟨ls, k1, hun⟩ := hun
    replace hun := bind_iff.1 hun
    obtain ⟨xs, k2, hun⟩ := hun
    replace hun := bind_iff.1 hun
    obtain ⟨cs, k3, hun⟩ := hun
    cases hun
    exact ⟨c, hc1, q, hq, ls, cs, _, rfl, k1, xs, k2, k3⟩

/-- What a load of Tensor Memory records: its cells in a unit, and its meeting. -/
theorem rec_tcLd {sh : TcShape} {ds : List Nat} {a : Src Nat} {o hh : Nat} (hl : line s.pc = (none, .tcLd sh false ds a o hh)) (hv : Valid e s r s') :
    ∃ (v : Nat) (ls : List Loc) (u : Nat → Val) (r1 : Rec), s.val e a = some v ∧ e.tcCells sh false ds.length (tmemAt v 0 o) hh = some ls ∧ r = ⟨[.issue .tcLd] :: r1.own, [ls.zipIdx.map fun (l, j) => ⟨[l], .read .weak (.feed .tmem) (u j)⟩]⟩ ∧
      ∃ told pick so ok, meetStep e s (.tcLd sh false ds a o hh) (tmemAt v 0 o) false told pick [] so ok = some (r1, s') := by
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  simp only [Instr.step] at h
  replace h := bind_iff.1 h
  obtain ⟨v, h1, h⟩ := h
  replace h := bind_iff.1 h
  obtain ⟨ls, h2, h⟩ := h
  unfold tcIssue at h
  replace h := bind_iff.1 h
  obtain ⟨⟨r1, z⟩, h3, h⟩ := h
  obtain ⟨h4, h5⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨v, ls, told.unit 0, r1, h1, h2, h4.symm, told, pick, _, _, h5 ▸ h3⟩

/-- What a matrix store records: its meeting, then its writes, at the places its suppliers name. -/
theorem rec_stm {n : Nat} {tr : Bool} {a : Src Nat} {xs : List (Src Nat)} (hl : line s.pc = (none, .stmatrix n tr a xs)) (hv : Valid e s r s') :
    ∃ (v : Nat) (ws : List Nat) (told : Told) (pick : Pick) (rest : List (List (Ev Loc))) (so : Option State), s.val e a = some v ∧ meetStep e s (.stmatrix n tr a xs) v false told pick rest so (e.matrixOk xs.length told.ins) = some (r, s') ∧
      (rest = [] ∨ ∃ ls, e.matrixCells n tr xs.length told.ins = some ls ∧ rest = [(ls.zip ws).map fun (fp, v) => .acc ⟨fp, .write .weak v⟩]) := by
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  simp only [Instr.step] at h
  replace h := bind_iff.1 h
  obtain ⟨_, -, h⟩ := h
  replace h := bind_iff.1 h
  obtain ⟨ws, -, h⟩ := h
  cases hc : e.matrixCells n tr xs.length told.ins with
  | none =>
    rw [hc] at h
    replace h := bind_iff.1 h
    obtain ⟨v, h1, h⟩ := h
    exact ⟨v, [], told, pick, _, _, h1, h, .inl rfl⟩
  | some ls =>
    rw [hc] at h
    replace h := bind_iff.1 h
    obtain ⟨v, h1, h⟩ := h
    exact ⟨v, _, told, pick, _, _, h1, h, .inr ⟨ls, hc, rfl⟩⟩
end Nx
end Lachesis.MegaMoeEightGpus
