import Kernels.GatedDelta.Truth
import Kernels.GatedDelta.JournalOfWalks

/-! # A unit that reads a map is a copy, between the edits of its task

The copies of warp 9 are its leader's, behind an acquire of the map in
the lap of the loop. Those of warp 11 are of all its lanes. In both the
map is whole before the copy, and is edited again only when it is done. -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

theorem boxed_is {R : Type} {p : Perf} {op : _root_.Lachesis.Op R p} {a : Nat} (h : boxed op = some a) : ∃ (e : p = .unit) (v : Val), e ▸ op = .read .weak (.feed (.map a)) v := by
  unfold boxed at h
  split at h
  · cases h; exact ⟨rfl, _, rfl⟩
  · cases h

/-- A product reads no map. -/
theorem mma_plain {e : Env Nat Loc} {x : Mma} {ss : List (Side Loc)} {n : Nat} {rs : List (List Loc × AsyncOperand)} (h : e.mmaReads x ss n = some rs) : ∀ y ∈ rs, ∀ a, y.2 ≠ .map a := by
  simp only [Env.mmaReads, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨c, -, h⟩ := h
  have one {y : List Loc × AsyncOperand} {o : AsyncOperand} {q : Option (List Loc)} (h : q.map (·, o) = some y) (ho : ∀ a, o ≠ .map a) : ∀ a, y.2 ≠ .map a := by
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact ho
  split at h <;> obtain ⟨as, ha, h⟩ := Option.bind_eq_some_iff.1 h <;> obtain ⟨bs, hb, h⟩ := Option.bind_eq_some_iff.1 h
  all_goals
    have ha := one ha (by simp)
    have hb : ∀ y ∈ bs, ∀ a, y.2 ≠ .map a := fun y hy => by obtain ⟨_, -, hy⟩ := mapM_mem hb _ hy; exact one hy (by simp)
    split at h <;> obtain ⟨cs, hc, h⟩ := Option.bind_eq_some_iff.1 h
    all_goals
      have hc : ∀ y ∈ cs, ∀ a, y.2 ≠ .map a := by
        first
        | (obtain ⟨ds, -, rfl⟩ := Option.map_eq_some_iff.1 hc
           split <;> simp)
        | (cases hc; simp)
      split at h
      · cases h; intro y hy
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hy
        exact hy.elim (· ▸ ha) fun hy => hy.elim (hb y) (hc y)
      · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨_, -, _, -, _, rfl, rfl⟩ := h
        intro y hy
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | (hy | hy) | rfl | rfl
        · exact ha
        · exact hb y hy
        · exact hc y hy
        · simp
        · simp

/-- Only a copy reads a map. -/
theorem box_only {e : Env Nat Loc} {s z : State} {u : Told} {v : Pick} {i : Instr Nat} {r : Rec} (hf : fits i = true) (hs : Instr.step e s u v i = some (r, z))
    {us : List (Access Loc Nat .unit)} {b : Access Loc Nat .unit} (hu : us ∈ r.unit) (hb : b ∈ us) {a : Nat} (h : boxed b.op = some a) : ∃ dw sw dst src sz mb cm g, i = .cpBulk dw sw dst src sz mb cm g := by
  cases i <;> first | (exact ⟨_, _, _, _, _, _, _, _, rfl⟩) | (simp [fits] at hf; done) | skip
  all_goals
    exfalso
    simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
  all_goals
    try cases_type* And Exists
    first | (subst_vars; simp at hu; done) | (subst_vars; simp at hu; subst hu; simp at hb; rcases hb with rfl | rfl <;> simp [boxed] at h; done) | skip
  case bar =>
    rename_i hs
    split at hs <;> simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hs <;> cases_type* And Exists <;> (rename_i hs; rw [meetStep_unit hs] at hu; cases hu)
  case barWarp | shfl | elect | setmaxnreg | ldmatrix | stmatrix | mmaSync | tcWait => rename_i hs; rw [meetStep_unit hs] at hu; cases hu
  case alloc | dealloc | relinquish => rename_i hs; rcases tcStep_cases hs with ⟨_, -, ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩⟩ <;> cases hu
  case tcLd | tcSt =>
    rename_i hs
    rcases tcIssue_cases hs with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> obtain rfl := List.mem_singleton.1 hu <;> obtain ⟨_, -, rfl⟩ := List.mem_map.1 hb <;> cases h
  case cpArrive => subst_vars; obtain rfl := List.mem_singleton.1 hu; obtain rfl := List.mem_singleton.1 hb; cases h
  case commit =>
    rename_i hm _ _
    subst_vars
    obtain ⟨_, -, hu⟩ := mapM_mem hm _ hu
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at hu
    obtain ⟨_, -, _, -, rfl⟩ := hu
    obtain rfl := List.mem_singleton.1 hb; cases h
  case cpAsync =>
    rename_i hs
    split at hs <;> simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hs <;> cases_type* And Exists <;> subst_vars <;> obtain rfl := List.mem_singleton.1 hu <;> split at hb <;>
      simp at hb <;> rcases hb with rfl | rfl | rfl <;> cases h
  case mma =>
    rename_i hm _ _
    subst_vars
    obtain ⟨_, -, hu⟩ := mapM_mem hm _ hu
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at hu
    obtain ⟨rs, h1, _, -, _, -, rfl⟩ := hu
    rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨⟨y, j⟩, hy, rfl⟩ := List.mem_map.1 hb
      have := mma_plain h1 y (List.fst_mem_of_mem_zipIdx hy) a
      dsimp only [boxed] at h
      split at h
      · rename_i e; simp only [_root_.Lachesis.Op.read.injEq, Use.feed.injEq, true_and] at e; cases h; exact this e.1
      · cases h
    · split at hb <;> simp at hb
      subst hb; cases h

/-- The map that a copy reads is at its address in global memory. -/
theorem bulk_box {e : Env Nat Loc} {s z : State} {dw sw : Win} {dst src : Src Nat} {sz : Span Nat} {mb cm : Option (Src Nat)} {g : Bool} {u : Told} {v : Pick} {r : Rec}
    (h : Instr.step e s u v (.cpBulk dw sw dst src sz mb cm g) = some (r, z)) {us : List (Access Loc Nat .unit)} {b : Access Loc Nat .unit} (hu : us ∈ r.unit) (hb : b ∈ us) {A : Nat} (hA : boxed b.op = some A) :
    ∃ d a, s.val e dst = some d ∧ s.val e src = some a ∧ A = if sw = .sp .global then a else d := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hu
  obtain ⟨d, a, _, cm', lm, hd, ha, -, -, -, -, h⟩ := bulk_unit h hi
  refine ⟨d, a, hd, ha, ?_⟩
  have first : b ∈ lm.toList.map (fun l => (⟨l, .read .weak (.feed (.map (if sw = .sp .global then a else d))) (u.unit 0 0)⟩ : Access Loc Nat .unit)) → A = if sw = .sp .global then a else d := fun h => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 h
    exact (Option.some.inj hA).symm
  rcases h with ⟨_, rfl, rfl⟩ | ⟨w, ad, lb, ps, ls, ld, lf, -, -, -, -, -, -, -, rfl⟩
  · exact first hb
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with ((hb | rfl | rfl) | hb) | hb
    · exact first hb
    · cases hA
    · cases hA
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hb); cases hA
    · split at hb <;> simp at hb
      subst hb; cases hA

namespace History
variable {H : History k d} {t : Thread k} {i : Nat} {r : Rec} {q : Fin 4}

/-- **A copy takes its map from the workspace** of its block: the loader's leader one of an input, which it has acquired, and
each lane of warp 11 the output's. -/
theorem box_known (hi : i ≤ (H.runs t).length) (past : H.Past t i) (hlt : (H.st t i).pc < Site.length) {g' : Guard Nat} {dw sw : Win} {dst src : Src Nat} {sz : Span Nat} {mb cm : Option (Src Nat)} {gg : Bool}
    (hla : line (H.st t i).pc = (g', .cpBulk dw sw dst src sz mb cm gg)) :
    cm = none ∧ ∃ q : Fin 4, (H.st t i).val (env k d t) (if sw = .sp .global then src else dst) = some (work k t.1 q) ∧
      (q ≠ 3 ∧ wp t = 9 ∧ leads k t ∧ inS [(5477, 6341)] (H.st t i).pc = true ∧ H.Acquired t q i ∨ q = 3 ∧ mb = none ∧ (H.st t i).pc ∈ copyLines) := by
  have h1 := List.all_eq_true.1 boxTab_all _ (List.mem_range.2 hlt)
  rw [hla] at h1
  obtain ⟨e, he, hep⟩ := List.any_eq_true.1 h1
  have hep := Nat.eq_of_beq_eq_true hep
  have hform := List.all_eq_true.1 boxTab_form e he
  rw [hep, hla] at hform
  have hplace : inS (spanOf e.2.2.1) (H.st t i).pc = true → (H.st t i).regs e.2.2.1 = some (work k t.1 e.2.2.2) := fun h =>
    (known_places hi past).get le_rfl rfl _ (box_place he) (by rw [Bool.and_eq_true]; exact ⟨Nat.blt_eq.mpr hlt, h⟩)
  split at hform
  · rename_i dst' sz' r' cs bar hl
    cases hl
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hform
    obtain ⟨⟨⟨rfl, f1⟩, f3⟩, f2⟩ := hform
    refine ⟨rfl, ⟨e.2.2.2, by omega⟩, by rw [ite_eq_left rfl]; exact hplace f1, .inl ?_⟩
    have hI : inS [(5477, 6341)] (H.st t i).pc = true := by rw [inS_iff] at f2 ⊢; simp at f2 ⊢; omega
    have ha := List.all_eq_true.1 boxTab_acq e he
    have w9 : wp t = 9 := at_loader hi past le_rfl (by rw [inS_iff] at hI ⊢; simp at hI ⊢; omega)
    refine ⟨fun h => by have := congrArg Fin.val h; have : ((3 : Fin 4) : Nat) = 3 := rfl; dsimp only at *; omega, w9, ?_, hI, ?_⟩
    · have h := List.all_eq_true.1 boxTab_led e he
      rw [Bool.or_eq_true] at h
      have h := h.resolve_left fun h => by have := Nat.eq_of_beq_eq_true h; omega
      unfold ledBy at h
      split at h
      · rename_i x a m b a' b' c l1 l2 l3
        simp only [Bool.and_eq_true, Nat.beq_eq] at h
        obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, d1⟩, d2⟩, cl⟩, le⟩, sd⟩ := h
        have d1 : defsOf a = [e.2.1] := by
          split at d1
          · rename_i h; rw [h, Nat.eq_of_beq_eq_true d1]
          · cases d1
        have d2 : defsOf b = [e.2.1 + 1] := by
          split at d2
          · rename_i h; rw [h, Nat.eq_of_beq_eq_true d2]
          · cases d2
        refine led hi (H.load_well w9 past) e.2.1 l1 l2 l3 d1 d2 cl (by simpa only [Bool.and_eq_true, and_assoc] using sd) le_rfl ?_ hlt
        rw [hep, inS_iff]; simp only [List.mem_singleton, exists_eq_left]
        rw [hep] at le
        exact ⟨Nat.le_of_ble_eq_true le, le_rfl⟩
      · cases h
    · obtain ⟨a0, a1, a2⟩ := acquired_all hi past le_rfl hlt
      rw [hep] at ha
      have h3 : e.2.2.2 = 0 ∨ e.2.2.2 = 1 ∨ e.2.2.2 = 2 := by omega
      dsimp only
      rcases h3 with h | h | h <;> rw [h] at ha ⊢
      · exact a0 ha
      · exact a1 ha
      · exact a2 ha
  · rename_i r' src' cs hl
    cases hl
    simp only [Bool.and_eq_true, Nat.beq_eq] at hform
    obtain ⟨⟨⟨rfl, f1⟩, f2⟩, f3⟩ := hform
    refine ⟨rfl, 3, ?_, .inr ⟨rfl, rfl, List.contains_iff_mem.1 f3⟩⟩
    rw [ite_eq_right (by decide)]
    have := hplace f1
    rwa [f2] at this
  · cases hform

/-- The line of a unit that reads a map, and which lanes have it. -/
theorem box_line (hr : (H.runs t)[i]? = some r) (past : H.Past t i) {u j : Nat} {b : Access Loc Nat .unit} (hb : (r.unit[u]?).bind (·[j]?) = some b) (hA : boxed b.op = some (work k t.1 q)) :
    ∃ o rest, (o = .bulkMb ∨ o = .bulkGroup) ∧ r.own = [.issue o] :: rest ∧ (∀ st ∈ rest, st = [.fail]) ∧
      (q ≠ 3 ∧ wp t = 9 ∧ leads k t ∧ inS [(5477, 6341)] (H.st t i).pc = true ∧ H.Acquired t q i ∨ q = 3 ∧ o = .bulkGroup ∧ (H.st t i).pc ∈ copyLines) := by
  obtain ⟨us, hu, hj⟩ := bind_getElem_mem hb
  have hu := List.mem_of_getElem? hu
  have hj := List.mem_of_getElem? hj
  have T' := H.st_tape t
  have hlen := (List.getElem?_eq_some_iff.1 hr).1
  have hlt := T'.lt H.setup hr
  have hc := T'.fetch H.setup hr
  have hsr := srcs_some (fun x => T'.some_ H.setup hr (x := x)) (e := env k d t)
  have hv : Valid (env k d t) (H.st t i) r (H.st t (i + 1)) := (T'.next hr).resolve_right fun hf => by
    have := (hf.of_set hc hsr).1; rw [this] at hu; cases hu
  obtain ⟨g', a, hc', -⟩ := stepFacts hv
  rw [hc'] at hc
  have hsv : ∃ u v, step (env k d t) (H.st t i) u v g' a = some (r, H.st t (i + 1)) := by
    unfold Valid at hv; rw [hc'] at hv; exact hv
  obtain ⟨u, v, hstep⟩ : ∃ u v, Instr.step (env k d t) (H.st t i) u v a = some (r, H.st t (i + 1)) := by
    rcases post_of_step hsv with ⟨a, b, c, h⟩ | ⟨-, h, -⟩
    · exact ⟨b, c, h⟩
    · rw [h] at hu; cases hu
  have hla : line (H.st t i).pc = (g', a) := (Option.some.inj hc).symm
  have fit := (line_is hlt).fits
  rw [hla] at fit
  obtain ⟨dw, sw, dst, src, sz, mb, cm, gg, rfl⟩ := box_only fit hstep hu hj hA
  obtain ⟨dv, sv, hd, hs, at_⟩ := bulk_box hstep hu hj hA
  obtain ⟨⟨rest, how, hrest⟩, -⟩ := cpBulk_own hstep
  obtain ⟨rfl, q', hq, lane⟩ := box_known hlen.le past hlt hla
  obtain rfl : q = q' := Fin.ext (work_inj (k := k) (c := t.1) (c' := t.1) (o := 0) (o' := 0) q.isLt q'.isLt (by decide) (by decide) (by
    rw [at_]; split at hq
    · rw [ite_eq_left ‹_›]; exact congrArg (· + 0) (Option.some.inj (hs.symm.trans hq))
    · rw [ite_eq_right ‹_›]; exact congrArg (· + 0) (Option.some.inj (hd.symm.trans hq)))).2.1
  have one : r.own = [.issue (if mb.isSome then .bulkMb else .bulkGroup)] :: rest := by
    obtain ⟨_, _, _, cm', _, -, -, -, hcm, -, -, len, -⟩ := Front.bulk_units hstep
    cases hcm
    rw [Env.dests_none] at len
    obtain ⟨_, e⟩ := List.length_eq_one_iff.1 len
    rw [how, e]; rfl
  exact ⟨_, rest, by split <;> simp, one, hrest, lane.imp_right fun ⟨h, hm, hp⟩ => ⟨h, by rw [hm]; rfl, hp⟩⟩

/-- **A read of a map by a unit** comes after the map is seeded and edited for its task, by the leader of the warp, and
before its next edit. -/
theorem box_round {f s : H.E} {b : Access Loc H.E .unit} {y : Ev Loc} (hf : H.X.ev f = .unit s b) (hs : H.X.ev s = .own t (t, i) 0 y) (hA : boxed b.op = some (work k t.1 q)) (hfp : b.fp = gl k (work k t.1 q) 128) :
    ∃ L : Thread k, L.1 = t.1 ∧ wp L = wp t ∧ leads k L ∧ ∃ n, n ≤ (H.runs L).length ∧ H.Past L n ∧
      (∀ e < 16, ∃ j < n, H.Seeds L q j ∧ seedOff (H.st L j).pc ≤ e ∧ e < seedOff (H.st L j).pc + 4) ∧
      (∀ j < n, H.Seeds L q j ∨ H.Edits L q j → ∀ e p z, H.X.ev e = .own L (L, j) p z → e ≠ f ∧ H.X.Cause e f) ∧
      ∀ j, n ≤ j → H.Seeds L q j ∨ H.Edits L q j → ∀ e p z, H.X.ev e = .own L (L, j) p z → H.X.Cause f e := by
  have past := H.past_of hs
  obtain ⟨_, m, e0, hy⟩ := H.own hs
  cases e0
  obtain ⟨t', i', u, j, r, b', -, hr, hb, hs', hc⟩ := Prog.unit_name (Protocol.names H) hf
  obtain ⟨y', hy'⟩ := Protocol.named_own hs'
  rw [hs] at hy'; cases hy'
  obtain ⟨-, e2⟩ := Access.mk.inj hc
  obtain ⟨v, hv⟩ : ∃ v, b.op = .read .weak (.feed (.map (work k t.1 q))) v := by obtain ⟨_, v, h⟩ := boxed_is hA; exact ⟨v, h⟩
  have hA' : boxed b'.op = some (work k t.1 q) := by
    rw [hv] at e2
    revert e2
    cases b'.op <;> intro e2 <;> simp [_root_.Lachesis.Op.mapR] at e2
    obtain ⟨rfl, rfl, -⟩ := e2; rfl
  have hlen := (List.getElem?_eq_some_iff.1 hr).1
  obtain ⟨o, rest, ho, how, hrest, lane⟩ := box_line hr past hb hA'
  have hy : y = .issue o := by
    rw [own_at hr, how] at hy
    rcases m with _ | m <;> simp at hy; exact hy.symm
  subst hy
  obtain ⟨fp, op⟩ := b
  dsimp only at hv hfp
  subst hv hfp
  rcases lane with ⟨hq, w9, hL, hI, ac⟩ | ⟨rfl, rfl, hp⟩
  · obtain ⟨n, hn, hpc, -, before, after⟩ := load_round hq hL hlen past hI ac hs ho hf
    have pn := past.mono hn.le
    refine ⟨t, rfl, rfl, hL, n, by omega, pn, load_seeded hL (by omega) pn (H.load_well w9 pn) ?_ (by rw [hpc]; rfl) hq, before, after⟩
    rw [hpc]; decide +kernel
  · obtain ⟨L, h1, h2, h3⟩ := exists_leader H t
    obtain ⟨n, hn, pn, hpc, -, before, after⟩ := copy_round hp past hlen hs hf h1 h2
    exact ⟨L, h1, h2, h3, n, hn.le, pn, out_all h3 hn.le pn (by rw [hpc]; decide +kernel) (by rw [hpc]; rfl), before, after⟩

end History
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.History.box_round
