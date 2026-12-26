import Kernels.GemmListener.QuarterPaths

/-! # What an access of a store buffer, of a scale, of the host's memory or of the parameter is -/

namespace Lachesis.GemmListener.Quarter
open Front Exec

variable {k : KLaunch} {d : KDecoded} {E : Type} {W : World k d E} {t : Thread k} {i j : Nat} {x : Entry} {y : Ev Loc} {e : E} {l : Loc}

attribute [local irreducible] outPairs

/-- The places in question: a block's store buffers and scales, the host's memory, the parameter. -/
def Mine (l : Loc) : Prop := (∃ c p, 512 ≤ p ∧ p < 33792 ∧ l = sm c p) ∨ (∃ i o, l = .heap i o) ∨ ∃ j, l = .byte par.name none j

theorem par_ne {j c o : Nat} : Loc.byte par.name none j ≠ sm c o := by rw [sm_eq]; intro h; injection h with _ h; cases h
theorem Mine.far {c o n : Nat} (hm : Mine l) (h : l ∈ by_ c o n) (hr : o + n ≤ 512 ∨ 33792 ≤ o) : False := by
  rcases hm with ⟨c', p, h1, h2, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
  · have := sm_mem.1 h; omega
  · obtain ⟨_, h, -⟩ := mem_by.1 h; rw [sm_eq] at h; cases h
  · obtain ⟨_, h, -⟩ := mem_by.1 h; exact par_ne h
theorem Mine.cell {c r q : Nat} (hm : Mine (.cell c r q)) : False := by simp [Mine, sm_eq] at hm
theorem Mine.cells {c : Nat} (hm : Mine l) (h : l ∈ GemmListener.cells c) : False := by
  unfold GemmListener.cells at h
  simp only [List.mem_flatMap, List.mem_map] at h
  obtain ⟨_, -, _, -, rfl⟩ := h; exact hm.cell

/-- Event `e` at `l` is a store to a buffer, the staging or a load of a scale, a read of what nobody writes, or a copy's read of a buffer or its write of the result. -/
inductive Use (W : World k d E) (l : Loc) (e : E) : Prop
  | put {t : Thread k} {i x o q j own n v} (D : W.Do t i x 0 (.acc ⟨by_ t.1 (o + 4 * n) 4, .write .weak v⟩) e) (ha : x.act = .put o q j own) (hn : n < 4)
  | stage {t : Thread k} {i x s own v} (D : W.Do t i x 0 (.acc ⟨by_ t.1 (scaleAt s) 4, .write .weak v⟩) e) (ha : x.act = .stage s own)
  | cols {t : Thread k} {i x s n v} (D : W.Do t i x 0 (.acc ⟨by_ t.1 (scaleAt (4 * s + n)) 4, .read .weak .ret v⟩) e) (ha : x.act = .cols s) (hn : n < 4)
  | read {t : Thread k} {r j fp v} (h : W.H.ev e = .own t r j (.acc ⟨fp, .read .weak .ret v⟩)) (hl : (∃ j, l = .byte par.name none j) ∨ Given k d l)
  | src {i0 fp v} (h : W.H.ev e = .unit i0 ⟨fp, .read .weak (.feed .src) v⟩) (hl : Given k d l)
  | buf {t : Thread k} {i x q X Y Z i0 v} (D : W.Do t i x 0 (.issue .bulkGroup) i0) (ha : x.act = .store q X Y Z)
      (he : W.H.ev e = .unit i0 ⟨(outPairs k t.1 (bufAt q) X Y Z).map (·.1), .read .weak (.feed .src) v⟩)
  | out {t : Thread k} {i x q X Y Z i0 s v} (D : W.Do t i x 0 (.issue .bulkGroup) i0) (ha : x.act = .store q X Y Z)
      (he : W.H.ev e = .unit i0 ⟨(outPairs k t.1 (bufAt q) X Y Z).map (·.2), .copy s⟩) (hs : W.H.ev s = .unit i0 ⟨(outPairs k t.1 (bufAt q) X Y Z).map (·.1), .read .weak (.feed .src) v⟩)

/-- The unit that an event stems from, by its record: the events are told apart by their numbers. -/
theorem unit_rcd (R : W.Right) {i0 : E} {b : Access Loc E .unit} (he : W.H.ev e = .unit i0 b) : ∃ (t : Thread k) (i : Nat) (x : Entry) (r : Rec) (c : AsyncOp) (u n : Nat) (b0 : Access Loc Nat .unit),
    W.Rcd t i x r ∧ W.Do t i x 0 (.issue c) i0 ∧ (r.own[0]?).bind (·[u]?) = some (.issue c) ∧ (r.unit[u]?).bind (·[n]?) = some b0 ∧ b.fp = b0.fp ∧
    (∀ s o v, b0.op = .read s o v → b.op = .read s o v) ∧ (∀ s up o v, b0.op = .rmw s up o v → b.op = .rmw s up o v) ∧ (∀ s v, b0.op = .write s v → b.op = .write s v) ∧
    ∀ m, b0.op = .copy m → ∃ s, b.op = .copy s ∧ ∀ b1, (r.unit[u]?).bind (·[m]?) = some b1 → ∃ b', W.H.ev s = .unit i0 b' ∧ b'.fp = b1.fp ∧ ∀ s o v, b1.op = .read s o v → b'.op = .read s o v := by
  obtain ⟨t, i, x, r, u, c, b0, U⟩ := World.unit_ R he
  obtain ⟨n, h3⟩ := U.unit
  have h2 := U.rcd.rec_; have h4 := U.name; have h5 := U.op; have h6 := U.fp
  obtain ⟨fp, op⟩ := b
  refine ⟨t, i, x, r, c, u, n, b0, U.rcd, U.doo, U.own, h3, h6, fun s o v h => ?_, fun s up o v h => ?_, fun s v h => ?_, fun m h => ?_⟩
  all_goals rw [h] at h5
  · cases op <;> simp [Op.mapR] at h5 ⊢; exact h5
  · cases op <;> simp [Op.mapR] at h5 ⊢; exact h5
  · cases op <;> simp [Op.mapR] at h5 ⊢; exact h5
  · cases op <;> simp [Op.mapR] at h5
    rename_i s
    refine ⟨s, rfl, fun b1 hb1 => ?_⟩
    obtain ⟨i1, b', h9, h10, h11⟩ := Prog.unit_ev W.name_ev h5 h2 hb1
    cases World.name_inj (h10.trans h4.symm)
    obtain ⟨fp', op'⟩ := b'
    simp only [Access.mk.injEq] at h11
    refine ⟨_, h9, h11.1, fun s o v h => ?_⟩
    rw [h] at h11
    cases op' <;> simp [Op.mapR] at h11 ⊢; exact h11.2

/-- **What an access of these places is.** -/
theorem use (R : W.Right) (hm : Mine l) (hi : ¬W.H.IsInit e) (hl : W.H.In e l) : Use W l e := by
  cases hev : W.H.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r0 j y =>
    have hl' : l ∈ y.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    obtain ⟨i, r, n, rfl, -, hn, ⟨-, -, h⟩ | ⟨x, h⟩ | ⟨x, -, -, -, h⟩⟩ := R.own hev
    · rcases h with h | ⟨st, h, hq⟩
      · simp [h] at hn
      · have hy : y ∈ st := by
          rw [h] at hn; rcases j with _ | j <;> simp at hn; exact List.mem_of_getElem? hn
        have hq := hq y hy
        unfold QuietEv at hq
        split at hq
        · refine .read hev ?_
          rcases hq.2 with h | h
          · exact .inl (h l hl')
          · exact .inr (h l hl')
        · simp [Ev.fp] at hl'
        · exact hq.elim
    · have D : W.Do t i x j y e := ⟨h.tag, hev⟩
      have S := stands (R.mem D).1
      unfold Stands at S
      obtain ⟨_, hd⟩ := h.did
      have hp := h.ptr
      generalize hx : x.act = A at hd S
      generalize W.told t i = q at hd hp; generalize W.told t (i + 1) = q' at hd
      have near {st : List (Ev Loc)} (hst : (r.own[j]?) = some st) : y ∈ st := by rw [hst] at hn; exact List.mem_of_getElem? hn
      have mem : ∃ st ∈ r.own, y ∈ st := by
        obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hn; exact ⟨st, List.mem_of_getElem? h1, List.mem_of_getElem? h2⟩
      have nmeet {c w m : Nat} (h : l = .meet c w full m) : False := by subst h; simp [Mine, sm_eq] at hm
      have nround {c m : Nat} (h : l = .cround c m) : False := by subst h; simp [Mine, sm_eq] at hm
      have nbar {c} {m} (h : l = .bar c m) : False := by subst h; simp [Mine, sm_eq] at hm
      have nalloc {c : Nat} (h : l = pool k c) : False := by subst h; simp [Mine, sm_eq, pool] at hm
      have nhand {c : Nat} (h : l = .hand c) : False := by subst h; simp [Mine, sm_eq] at hm
      cases hd with
      | loose h0 => exact (h0 hp).elim
      | put hv =>
        rcases j with _ | j <;> simp at hn
        obtain ⟨a, b, hab, rfl⟩ := hn
        have ha := List.mem_range.1 (List.mem_of_getElem? (List.getElem?_zip_eq_some.1 hab).1)
        exact .put D hx ha
      | stage =>
        rcases j with _ | j <;> simp at hn
        obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? hn)
        exact .stage D hx
      | cols hv =>
        rcases j with _ | j <;> simp at hn
        obtain ⟨a, b, hab, rfl⟩ := hn
        have ha := List.mem_range.1 (List.mem_of_getElem? (List.getElem?_zip_eq_some.1 hab).1)
        exact .cols D hx ha
      | row hf => obtain ⟨st, h1, h2⟩ := mem; simp at h1; subst h1; simp at h2; subst h2; exact .read hev (.inr (hf.2 l hl'))
      | colOne hf => obtain ⟨st, h1, h2⟩ := mem; simp at h1; subst h1; simp at h2; subst h2; exact .read hev (.inr (hf.2 l hl'))
      | _ =>
        exfalso
        obtain ⟨st, h1, h2⟩ := mem
        simp only [met, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_ite_nil_right, List.mem_map] at h1
        repeat' first | obtain h1 | h1 := (h1 : _ ∨ _) | obtain ⟨-, h1⟩ := (h1 : _ ∧ _)
        all_goals subst h1
        all_goals simp only [handWait, handPut, allocAgain, allocLast, ptrPut, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at h2
        all_goals repeat' first | obtain h2 | h2 := (h2 : _ ∨ _) | obtain ⟨_, -, h2⟩ := (h2 : ∃ _, _ ∧ _)
        all_goals subst h2
        all_goals first
          | (simp only [Ev.fp, List.not_mem_nil] at hl'; done)
          | exact nmeet (List.mem_singleton.1 hl')
          | exact nround (List.mem_singleton.1 hl')
          | exact nbar (List.mem_singleton.1 hl')
          | exact nalloc (List.mem_singleton.1 hl')
          | exact nhand (List.mem_singleton.1 hl')
          | exact hm.cells hl'
          | exact (List.mem_append.1 hl').elim hm.cells hm.cells
          | exact hm.far hl' (by first | (simp only [ptrAt, respAt]; omega) | (simp only at S; omega))
    · rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> obtain rfl := List.mem_singleton.1 hl' <;> simp [Mine, sm_eq] at hm
  | unit i0 b =>
    have hl' : l ∈ b.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    obtain ⟨t, i, x, r, c, u, n, b0, h, D, h0, hn, hfp, hr, hw, hs, hc⟩ := unit_rcd R hev
    have S := stands (R.mem D).1
    unfold Stands at S
    obtain ⟨_, hd⟩ := h.did
    have hp := h.ptr
    generalize hx : x.act = A at hd S
    generalize W.told t i = q at hd hp; generalize W.told t (i + 1) = q' at hd
    rw [hfp] at hl'
    obtain ⟨fp, op⟩ := b
    simp only at hfp; subst hfp
    cases hd with
    | loose h0 => exact (h0 hp).elim
    | store hu =>
      obtain ⟨v, rfl⟩ := hu
      generalize hL : outPairs k t.1 _ _ _ _ = L at hn hc
      rcases u with _ | u
      swap; · simp at hn
      rcases n with _ | _ | n <;> simp at hn <;> subst hn
      · obtain rfl : op = _ := hr _ _ _ rfl
        obtain rfl : c = .bulkGroup := by simpa using h0.symm
        subst hL; exact .buf D hx hev
      · obtain ⟨s1, rfl, hs1⟩ := hc 0 rfl
        obtain ⟨⟨fp', op'⟩, h1, h2, h3⟩ := hs1 _ rfl
        obtain rfl : op' = _ := h3 _ _ _ rfl
        simp only at h2; subst h2
        obtain rfl : c = .bulkGroup := by simpa using h0.symm
        subst hL; exact .out D hx hev h1
    | load hl hu =>
      obtain ⟨us', h1, h2⟩ := Option.bind_eq_some_iff.1 hn
      have h3 := List.getElem?_eq_getElem (l := _) (hl ▸ (List.getElem?_eq_some_iff.1 h1).choose)
      obtain ⟨U, h4, s, g, f, v, u1, rfl, h5, h6, -⟩ := hu _ _ h3
      have h7 := List.mem_of_getElem? h2
      rw [Option.some.inj (h1.symm.trans h4)] at h7
      simp only [List.cons_append, List.nil_append, List.mem_cons] at h7
      rcases h7 with rfl | rfl | rfl | h7
      · obtain rfl : op = _ := hr _ _ _ rfl
        exact .src hev (h5 l hl')
      · exact (hm.far ((h6 l).1 (.inl hl')) (.inr S.1)).elim
      · exact (hm.far hl' (.inl (by simp only at S; omega))).elim
      · split at h7
        · cases h7
        · obtain rfl := List.mem_singleton.1 h7
          exact (hm.far ((h6 l).1 (.inr hl')) (.inr S.1)).elim
    | ask =>
      exfalso
      obtain ⟨us', h1, h2⟩ := Option.bind_eq_some_iff.1 hn
      simp only [List.getElem?_map, Option.map_eq_some_iff] at h1
      obtain ⟨_, -, rfl⟩ := h1
      have h7 := List.mem_of_getElem? h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h7
      rcases h7 with rfl | rfl <;> exact hm.far hl' (.inl (by simp only [respAt, ansAt]; omega))
    | commit =>
      exfalso
      obtain ⟨us', h1, h2⟩ := Option.bind_eq_some_iff.1 hn
      simp only [List.getElem?_map, Option.map_eq_some_iff] at h1
      obtain ⟨_, -, rfl⟩ := h1
      obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? h2)
      exact hm.far hl' (.inl (by simp only at S; omega))
    | mma _ h1 h2 =>
      exfalso
      have key {c h p0 p1 s a acc q U} (hU : MmaSum c h p0 p1 s a acc q U) (hb : b0 ∈ U) : False := by
        obtain ⟨A, B0, B1, vs, ws, f, -, rfl, -, -, -, ⟨hA, hB0, hB1⟩, -⟩ := hU
        have acc_ (h : l ∈ accFp c a) : False := by obtain ⟨_, -, _, -, rfl⟩ := mem_acc.1 h; exact hm.cell
        rcases List.mem_append.1 hb with hb | hb
        · obtain ⟨⟨⟨fp', o⟩, v⟩, h1, rfl⟩ := List.mem_map.1 hb
          have h1 := (List.of_mem_zip h1).1
          unfold readList at h1
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_ite_nil_right, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
          rcases h1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, rfl, -⟩
          · exact hm.far (hA l hl') (.inr (by unfold rowsAt; omega))
          · exact hm.far (hB0 l hl') (.inr (by unfold colsAt; omega))
          · exact hm.far (hB1 l hl') (.inr (by unfold colsAt; omega))
          · exact acc_ hl'
        · obtain rfl := List.mem_singleton.1 hb; exact acc_ hl'
      rcases u with _ | _ | u <;> simp at hn
      · exact key h1 (List.mem_of_getElem? hn)
      · exact key h2 (List.mem_of_getElem? hn)
    | tcld | badLd =>
      exfalso
      rcases u with _ | u <;> simp at hn
      obtain ⟨a, b, hab, rfl⟩ := hn
      have := (List.of_mem_zip (List.mem_of_getElem? hab)).1
      unfold ldCells at this
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 this
      obtain rfl := List.mem_singleton.1 hl'; exact hm.cell
    | _ => simp at hn

end Lachesis.GemmListener.Quarter
