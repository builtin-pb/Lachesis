import Kernels.MegaMoe.Plain7

/-! # What a copy's accesses are, and where barriers are updated -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- **What an access of a line's own copies is**: a plain read; a plain write, of a number or of what a read beside it found; or a signal at the line's barrier. -/
theorem unit_shape (h : Setup k d C) {ρ : Valuation} {s s' : State} {r : Rec} {t : Thread k} (N : Nx (env k d t) ρ s r s') (hv : Valid (env k d t) s r s') {un : List (Access Loc Nat .unit)} (hun : un ∈ r.unit) {b : Access Loc Nat .unit} (hb : b ∈ un) :
    (∃ o v, b.op = .read .weak (.feed o) v) ∨ (∃ n, b.op = .write .weak n) ∨ (∃ c b1 o v, b.op = .copy c ∧ un[c]? = some b1 ∧ b1.op = .read .weak (.feed o) v) ∨ (∃ u v, b = Access.signal b.fp u v) ∧ b.fp ≠ [] ∧ Named8 k d t s b.fp := by
  have hsh := List.all_eq_true.1 forms_ok s.pc (List.mem_range.2 N.lt)
  obtain ⟨g, i, hl⟩ : ∃ g i, line s.pc = (g, i) := ⟨_, _, rfl⟩
  rw [hl] at hsh
  have none_ : r.unit = [] → False := fun h1 => by rw [h1] at hun; cases hun
  obtain rfl : g = none := by
    cases g with
    | none => rfl
    | some g =>
      exfalso
      have hg := List.all_eq_true.1 guarded s.pc (List.mem_range.2 N.lt)
      rw [hl] at hg
      have hv1 := hv
      unfold Valid at hv1
      rw [N.fetch, hl] at hv1
      obtain ⟨told, pick, hv1⟩ := hv1
      simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv1
      obtain ⟨gb, -, hv1⟩ := hv1
      cases gb with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv1; exact none_ (by rw [← hv1.1])
      | true =>
        simp only [↓reduceIte] at hv1
        cases i <;> first
          | (cases hg; done)
          | (simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv1
             casesm* _ ∧ _, ∃ _, _ <;> exact none_ (by rw [← ‹(_ : Rec) = r›]))
  have hv0 := hv
  obtain ⟨told, pick, hv⟩ := N.step_of hl hv
  have mt : ∀ {i' : Instr Nat} {x ord told pick rest so ok}, meetStep (env k d t) s i' x ord told pick rest so ok = some (r, s') → False := fun h1 => none_ (MegaMoe.meet_unit h1)
  cases i with
  | cpBulk dw sw dst src sz mb cm gg =>
    obtain ⟨rfl, rfl⟩ : cm = none ∧ gg = false := by
      cases cm <;> cases gg <;> first | exact ⟨rfl, rfl⟩ | cases hsh
    obtain ⟨vd, vs, vm, -, -, hvm, -, M, -, hu⟩ := Lie.bulk_units hv
    rcases hu un hun b hb with ⟨h1, -⟩ | ⟨ps, -, ⟨h1, -⟩ | ⟨h1 | h1, -⟩⟩ | ⟨m, _, _, h1, h2, h0⟩
    · exact .inl h1
    · exact .inl h1
    · exact .inr (.inr (.inl h1))
    · exact .inr (.inl ⟨0, h1⟩)
    · refine .inr (.inr (.inr ⟨⟨_, _, h0⟩, bytes_ne h2 (by decide), ?_⟩))
      cases mb with
      | none => cases hvm; cases h1
      | some q =>
        simp only [Option.mapM_some, Option.bind_eq_bind, Option.map_eq_map, Option.map_eq_some_iff] at hvm
        obtain ⟨m', h3, rfl⟩ := hvm
        obtain rfl := Option.some.inj h1
        have hdw : dw = .cluster := by
          have ho := List.all_eq_true.1 outs_ok' _ (List.mem_range.2 N.lt)
          unfold outOk at ho
          rw [hl] at ho
          split at ho
          · rename_i heq; cases heq
            simp only [Option.isNone_some, Bool.and_false, Bool.false_and] at ho; cases ho
          · rename_i heq; cases heq; rfl
          · cases ho
          · rename_i h1 h2 h3; exact absurd rfl (h3 _ _ _ _ _ _ _ _ _)
        subst hdw
        exact ⟨q, by unfold mbOps; rw [hl]; simp, _, _, .cluster, h3, rfl, .inr rfl, h2⟩
  | stAsync n a xs mb =>
    obtain ⟨v, q, ls, ys, lm, u, -, h1, -, -, h2, h3⟩ := N.rec_async hl hv0
    rw [h3, List.mem_singleton] at hun; subst hun
    rcases List.mem_append.1 hb with h4 | h4
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 h4; exact .inr (.inl ⟨_, rfl⟩)
    · rw [List.mem_singleton] at h4; subst h4
      exact .inr (.inr (.inr ⟨⟨_, _, rfl⟩, bytes_ne h2 (by decide), mb, by unfold mbOps; rw [hl]; simp, q, q, .cluster, h1, rfl, .inr rfl, h2⟩))
  | mma =>
    obtain ⟨x, ss, rs, ds, v, u, -, -, h2, h3⟩ := N.rec_mma hl hv0
    rw [h3] at hun
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hun
    rcases List.mem_append.1 hb with h4 | h4
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 h4; exact .inl ⟨_, _, rfl⟩
    · split at h4
      · cases h4
      · rw [List.mem_singleton] at h4; subst h4; exact .inr (.inl ⟨_, rfl⟩)
  | tcCp =>
    obtain ⟨_, _, _, _, -, -, -, -, -, -, h3⟩ := N.rec_cp hl hv0
    obtain ⟨_, -, _, -, ls, cs, u, rfl, -⟩ := h3 un hun
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact .inl ⟨_, _, rfl⟩
    · exact .inr (.inr (.inl ⟨0, _, _, _, rfl, rfl, rfl⟩))
  | tcLd sh pk ds a o hh =>
    obtain rfl : pk = false := by cases pk <;> first | rfl | cases hsh
    obtain ⟨_, _, _, _, -, -, h3, -⟩ := N.rec_tcLd hl hv0
    rw [h3, List.mem_singleton] at hun; subst hun
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hb; exact .inl ⟨_, _, rfl⟩
  | commit a m =>
    cases m with
    | none => cases hsh
    | some m =>
      obtain ⟨v, vm, us, h1, -, h2, -⟩ := N.rec_commit hl hv0
      obtain ⟨⟨⟨dw, ad⟩, u⟩, h5, h6⟩ := mapM_mem h2 _ hun
      obtain ⟨p, hd⟩ : ∃ p, (dw, ad) = (Win.cluster, fun n => do guard ((env k d t).locate .cluster 1 n).isSome; (env k d t).mapa n p) := by
        have := List.fst_mem_of_mem_zipIdx h5
        simp only [Env.dests, List.mem_map] at this
        obtain ⟨p, -, h⟩ := this; exact ⟨p, h.symm⟩
      cases hd
      obtain ⟨a1, ha1, h6⟩ := bind_iff.1 h6
      obtain ⟨_, hg, ha1⟩ := bind_iff.1 ha1
      obtain ⟨l1, h7, h6⟩ := bind_iff.1 h6
      cases h6
      rw [List.mem_singleton] at hb; subst hb
      obtain ⟨l0, hg⟩ := Option.isSome_iff_exists.1 (guard_iff.1 hg)
      obtain ⟨c, o, -, -, ho, rfl, -⟩ := h.both_inv t hg
      have hp : p < 2 := by by_contra hp; rw [h.mapa_none t (by omega)] at ha1; cases ha1
      have ho : o < 205940 := ho
      rw [adr_def, Nat.add_assoc, h.mapa t (by omega) hp] at ha1
      cases ha1
      exact .inr (.inr (.inr ⟨⟨_, _, rfl⟩, bytes_ne h7 (by decide), a, by unfold mbOps; rw [hl]; simp, _, _, .cluster, h1, by rw [adr_def]; omega, .inr rfl, h7⟩))
  | bar b0 n f =>
    exfalso
    cases f with
    | arrive | red => cases hsh
    | sync =>
      simp only [Instr.step, Option.bind_eq_bind, Option.pure_def, Option.bind_some, Option.bind_eq_some_iff] at hv
      obtain ⟨id, -, _, -, _, -, hv⟩ := hv
      exact mt hv
  | barWarp => exact (mt (barWarp_step hv)).elim
  | tcWait => exact (mt hv).elim
  | alloc | dealloc =>
    exfalso
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    casesm* _ ∧ _, ∃ _, _
    obtain ⟨_, -, hv⟩ := tcStep_iff (by assumption)
    exact mt hv
  | shfl | vote | redux | elect | setmaxnreg | cluArrive | cluWait | stmatrix =>
    exfalso
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    casesm* _ ∧ _, ∃ _, _ <;> exact mt (by assumption)
  | trap => cases hv
  | _ =>
    first
    | cases hsh; done
    | (exfalso
       simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
       casesm* _ ∧ _, ∃ _, _ <;> exact none_ (by rw [← ‹(_ : Rec) = r›]))

namespace World
theorem unit_valid {t : Thread k} {n u j : Nat} {rc : Rec} {b0 : Access Loc Nat .unit} (hr : (W.runs t)[n]? = some rc) (h : (rc.unit[u]?).bind (·[j]?) = some b0) : Valid (env k d t) (W.st t n) rc (W.st t (n + 1)) ∧ ∃ un, rc.unit[u]? = some un ∧ un[j]? = some b0 := by
  obtain ⟨un, h8, h9⟩ := Option.bind_eq_some_iff.1 h
  refine ⟨?_, un, h8, h9⟩
  have N := W.nx hr
  rcases N.next with hv | hf
  · exact hv
  · rw [(N.fails rfl hf).1] at h8; simp at h8

/-- **What a copy writes is what a read of its own found.** -/
theorem copy_from {e i0 : W.E} {fp : List Loc} {q : W.E} (h : W.H.ev e = .unit i0 ⟨fp, .copy q⟩) : ∃ (b : Access Loc W.E .unit) (i1 : W.E) (o : AsyncOperand) (v : Val), W.H.ev q = .unit i1 b ∧ b.op = .read .weak (.feed o) v := by
  obtain ⟨name, -, h2⟩ := W.named
  obtain ⟨t, n, u, j, rc, b0, h3, h4, h5, h6, h7⟩ := Prog.unit_name h2 h
  obtain ⟨hv, un, h8, h9⟩ := unit_valid h4 h5
  injection h7 with h10 h11
  obtain ⟨c, hc, hq⟩ : ∃ c, b0.op = .copy c ∧ name q = .unit t n u c := by
    cases ho : b0.op <;> rw [ho] at h11 <;> simp [Op.mapR] at h11
    exact ⟨_, rfl, h11⟩
  rcases unit_shape W.set (W.nx h4) hv (List.mem_of_getElem? h8) (List.mem_of_getElem? h9) with ⟨_, _, h12⟩ | ⟨_, h12⟩ | ⟨c', b1, o, v, h12, h13, h14⟩ | ⟨⟨_, _, h12⟩, -⟩
  · rw [hc] at h12; cases h12
  · rw [hc] at h12; cases h12
  · rw [hc] at h12; cases h12
    have h15 := h2 q
    rw [hq] at h15
    simp only [Prog.evAt, h4, h8, h13, Option.bind_some, Option.map_some, Option.some.injEq] at h15
    cases hev : W.H.ev q with
    | init l v => rw [hev] at h15; cases h15
    | own t r k x => rw [hev] at h15; cases h15
    | unit i1 b =>
      rw [hev] at h15
      simp only [Event.mapE] at h15
      injection h15 with h16 h17
      injection h17 with h18 h19
      refine ⟨b, i1, o, v, rfl, ?_⟩
      rw [h14] at h19
      rcases b with ⟨f, op⟩
      cases op <;> simp [Op.mapR] at h19 ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h19; exact ⟨rfl, rfl, rfl⟩
  · rw [h12] at hc; cases hc

/-- A line's barrier lies among the barriers. -/
theorem named_at {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) {fp : List Loc} (h : Named8 k d t (W.st t i) fp) : ∃ c o, 205632 ≤ o ∧ o < 205936 ∧ sm c o ∈ fp := by
  obtain ⟨q, hq, v, v', sp, h1, h2, h3, h4⟩ := h
  have hN := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨c, o, h5, h6, h7⟩ := mb_named W.set h3 h4
  have h5 : o + 8 ≤ 205940 := h5
  suffices 206656 ≤ v % 2 ^ 24 ∧ v % 2 ^ 24 + 8 ≤ 206960 by
    rw [h6, adr_def] at h2
    exact ⟨c, o, by omega, by omega, by rw [h7]; exact mem_mb.2 ⟨rfl, le_rfl, by omega⟩⟩
  have hok := mbs_ok hN.lt
  unfold mbOk at hok
  rw [Bool.or_eq_true] at hok
  rcases hok with hok | hok
  · obtain ⟨p, p1, p2⟩ := List.any_eq_true.1 hok
    rw [Nat.beq_eq] at p2
    have hf := List.all_eq_true.1 mbs_free p p1
    obtain ⟨⟨p', a, b, x⟩, f1, f2⟩ := List.any_eq_true.1 hf
    rw [Bool.and_eq_true, Nat.beq_eq] at f2
    obtain ⟨rfl, f2⟩ := f2
    rw [p2] at hq
    have := of_decide_eq_true (List.all_eq_true.1 f2 q hq)
    subst this
    have := free_at hi hp p2 f1
    rw [h1] at this
    have := Option.some.inj this
    omega
  · have h8 := List.all_eq_true.1 hok q hq
    rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h8
    obtain ⟨tm, h9, h10⟩ := (Option.any_eq_true _ _).1 h8.2
    obtain ⟨_, h11, -⟩ := tried hi hp h8.1 h10
    have h12 := rd_ok hN.win hN.lt32 hN.on.2 h9
    rw [h1] at h12
    rw [Option.some.inj h12]
    simpa only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] using h11
end World
end Lachesis.MegaMoe
