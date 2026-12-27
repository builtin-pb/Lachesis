import Kernels.GatedDelta.TruthSeeds
import Kernels.GatedDelta.HostSlots
import Mathlib.Data.Nat.Find

/-! # The value of a map

A read after all edits of a map up to a point, with nothing else in it, gives the parameter's map with the last length that was put in it. -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000
set_option exponentiation.threshold 1100

variable {k : KLaunch} {d : KDecoded}

theorem seeds_off : seedLines.all (fun p => Nat.ble (seedOff p + 4) 16) = true := by decide +kernel

namespace History
variable (H : History k d) (L : Thread k) (q : Fin 4)

/-- Record `i` of the lane seeds or edits map `q`. -/
def Seeds (i : Nat) : Prop := (H.st L i).pc ∈ seedLines ∧ lineMap (H.st L i).pc = q ∧ i < (H.runs L).length
def Edits (i : Nat) : Prop := (H.st L i).pc ∈ editLines ∧ lineMap (H.st L i).pc = q ∧ i < (H.runs L).length

/-- The length of map `q` after the records before `b`. -/
noncomputable def dimAt : Nat → Nat
  | 0 => T k
  | b + 1 => open Classical in if H.Edits L q b ∧ isDim (H.st L b).pc = true then H.num L b (dimReg (H.st L b).pc) else dimAt b

variable {H L q}

theorem dimAt_keep {i b : Nat} (hi : i ≤ b) (no : ∀ j, i ≤ j → j < b → ¬H.Edits L q j) : H.dimAt L q b = H.dimAt L q i := by
  induction b with
  | zero => rw [show i = 0 by omega]
  | succ b ih =>
    rcases Nat.lt_or_ge i (b + 1) with h | h
    · rw [dimAt, ite_eq_right fun h' => no b (by omega) (by omega) h'.1, ih (by omega) fun j h1 h2 => no j h1 (by omega)]
    · rw [show i = b + 1 by omega]

theorem dimAt_ok {b : Nat} (hd : ∀ i < b, H.Edits L q i → isDim (H.st L i).pc = true → 0 < H.num L i (dimReg (H.st L i).pc) ∧ H.num L i (dimReg (H.st L i).pc) ≤ T k) :
    0 < H.dimAt L q b ∧ H.dimAt L q b ≤ T k := by
  induction b with
  | zero => exact ⟨by have := H.setup.host.batch; have := H.setup.batch_le; simp only [dimAt]; omega, le_rfl⟩
  | succ b ih =>
    rw [dimAt]
    split
    · rename_i h; exact hd b (by omega) h.1 h.2
    · exact ih fun i hi => hd i (by omega)

/-- One event a place. -/
theorem same_ev {a b : H.E} {t : Thread k} {i p : Nat} {x y} (ha : H.X.ev a = .own t (t, i) p x) (hb : H.X.ev b = .own t (t, i) p y)
    (one : ∀ j j' z z', ownAt H.runs t i p j = some z → ownAt H.runs t i p j' = some z' → j = j') : a = b := by
  obtain ⟨name, inj, _, hn, _⟩ := H.graph
  obtain ⟨_, j, e, na, xa⟩ := Prog.own_name hn ha
  obtain ⟨_, j', e', nb, xb⟩ := Prog.own_name hn hb
  cases e; cases e'
  exact inj (by rw [na, nb, one _ _ _ _ xa xb])

/-- What is read from a source: a write that any write in between, seen by the reader, would hide. -/
theorem hides {w e x : H.E} {l : Loc} (rf : H.X.rf w l x) (hl : H.X.In e l) (hw : H.X.Writes e) (hc : H.X.Cause e x) (hne : e ≠ x) (hb : H.X.IsInit w ∨ H.X.Cause w e) : w = e := by
  by_contra hwe
  have wf := H.ok.wf
  have h1 := wf.rf_wf _ _ _ rf
  have ov : H.X.Overlap w e := ⟨l, h1.2.2.1, hl⟩
  have co : H.X.co w e := by
    rcases hb with hi | hb
    · exact wf.co_init w e hi hw ov hwe
    · exact (wf.co_total w e h1.1 hw ov hwe).resolve_right fun h => H.ok.cohCause _ _ (.inr (.inl h)) hb
  exact H.ok.cohCause x e (.inr (.inr ⟨w, l, rf, hl, hne.symm, co⟩)) hc

theorem edit_ev {i : Nat} (he : H.Edits L q i) (past : H.Past L (i + 1)) :
    ∃ e x y, H.X.ev e = .own L (L, i) 0 (.acc ⟨gl k (work k L.1 q) 128, .rmw .weak (.atom .exch [y] 128) none x⟩) ∧ (∀ e' p z, H.X.ev e' = .own L (L, i) p z → e' = e) ∧ y < 2 ^ 1024 ∧
      ∀ bits n, x = .num bits → k.mapOf bits = some (view k q n) → 0 < n → n ≤ T k →
        (isDim (H.st L i).pc = true → 0 < H.num L i (dimReg (H.st L i).pc) ∧ H.num L i (dimReg (H.st L i).pc) ≤ T k) →
        k.mapOf y = some (view k q (if isDim (H.st L i).pc then H.num L i (dimReg (H.st L i).pc) else n)) := by
  obtain ⟨h1, h2, h3⟩ := he
  have hr := List.getElem?_eq_getElem h3
  obtain ⟨x, y, ho, h4, h5⟩ := edit_rec hr (past.mono (by omega)) h1
  rw [h2] at ho h5
  have shape : ∀ {p j z}, ownAt H.runs L i p j = some z → p = 0 ∧ j = 0 := fun {p j z} hz => by
    rw [own_at hr, ho] at hz
    rcases p with _ | p <;> rcases j with _ | j <;> simp at hz ⊢
  obtain ⟨e, he⟩ := past i (by omega) i le_rfl (p := 0) (q := 0) (by rw [own_at hr, ho]; rfl)
  refine ⟨e, x, y, he, fun e' p z he' => ?_, h4, h5⟩
  obtain ⟨_, j, e1, hz⟩ := H.own he'
  cases e1
  obtain ⟨rfl, -⟩ := shape hz
  exact same_ev he' he fun _ _ _ _ h h' => (shape h).2.trans (shape h').2.symm

theorem edit_own {i p : Nat} {x} {e : H.E} (hs : H.Edits L q i) (he : H.X.ev e = .own L (L, i) p x) :
    ∃ x0 y, p = 0 ∧ x = .acc ⟨gl k (work k L.1 q) 128, .rmw .weak (.atom .exch [y] 128) none x0⟩ := by
  obtain ⟨h1, h2, h3⟩ := hs
  have hr := List.getElem?_eq_getElem h3
  obtain ⟨x0, y, ho, -⟩ := edit_rec hr (H.past_of he) h1
  rw [h2] at ho
  obtain ⟨_, j, e1, hz⟩ := H.own he
  cases e1
  rw [own_at hr, ho] at hz
  rcases p with _ | p <;> rcases j with _ | j <;> simp at hz ⊢
  exact ⟨x0, y, hz.symm⟩

theorem seed_own {i p : Nat} {x} {e : H.E} (hs : H.Seeds L q i) (he : H.X.ev e = .own L (L, i) p x) :
    ∃ j < 4, p = 0 ∧ x = .acc ⟨gl k (work k L.1 q + 8 * (seedOff (H.st L i).pc + j)) 8, .write .weak (seedWord k q (seedOff (H.st L i).pc + j))⟩ := by
  obtain ⟨h1, h2, h3⟩ := hs
  have hr := List.getElem?_eq_getElem h3
  have ho := seed_rec hr (H.past_of he) h1
  rw [h2] at ho
  obtain ⟨_, j, e1, hz⟩ := H.own he
  cases e1
  rw [own_at hr, ho] at hz
  rcases p with _ | p
  · obtain ⟨_, e1, hz⟩ := Option.bind_eq_some_iff.1 hz
    cases e1
    rw [List.getElem?_map] at hz
    obtain ⟨j', h5, rfl⟩ := Option.map_eq_some_iff.1 hz
    obtain ⟨h6, rfl⟩ := List.getElem?_eq_some_iff.1 h5
    rw [List.length_range] at h6
    exact ⟨j, h6, rfl, by rw [List.getElem_range]⟩
  · simp at hz

theorem seed_ev {i j : Nat} (hs : H.Seeds L q i) (past : H.Past L (i + 1)) (hj : j < 4) :
    ∃ e, H.X.ev e = .own L (L, i) 0 (.acc ⟨gl k (work k L.1 q + 8 * (seedOff (H.st L i).pc + j)) 8, .write .weak (seedWord k q (seedOff (H.st L i).pc + j))⟩) := by
  obtain ⟨h1, h2, h3⟩ := hs
  have hr := List.getElem?_eq_getElem h3
  have ho := seed_rec hr (past.mono (by omega)) h1
  rw [h2] at ho
  exact past i (by omega) i le_rfl (p := 0) (q := j) (by rw [own_at hr, ho]; simp [hj])

/-- A read of map `q` that comes after all that the lane did to it before record `b`, and reads nothing else. -/
structure Sees (b : Nat) (x : H.E) : Prop where
  reads : H.X.Reads x
  fp : H.X.fp x = gl k (work k L.1 q) 128
  after : ∀ i < b, H.Seeds L q i ∨ H.Edits L q i → ∀ e p z, H.X.ev e = .own L (L, i) p z → e ≠ x ∧ H.X.Cause e x
  only : ∀ w l, H.X.rf w l x → H.X.IsInit w ∨ ∃ i < b, (H.Seeds L q i ∨ H.Edits L q i) ∧ ∃ p z, H.X.ev w = .own L (L, i) p z

theorem global_cause {a b : H.E} {t : Thread k} {i j p p' : Nat} {x y} (ha : H.X.ev a = .own t (t, i) p (.acc x)) (hb : H.X.ev b = .own t (t, j) p' (.acc y)) (h : i < j)
    (ga : H.X.proxy a = .generic) (gb : H.X.proxy b = .generic) : H.X.Cause a b := H.ok.po_acc_cause (H.po ha hb (.inl h)) ha hb ga gb

/-- **The value of a map** that has been seeded, from that of the edit that it is read from. -/
theorem map_value {b : Nat} {x : H.E} (S : Sees (H := H) (L := L) (q := q) b x) (past : H.Past L b)
    (seeded : ∀ e < 16, ∃ i < b, H.Seeds L q i ∧ seedOff (H.st L i).pc ≤ e ∧ e < seedOff (H.st L i).pc + 4)
    (order : ∀ i j, H.Seeds L q i → H.Edits L q j → j < b → i < b → i < j)
    (dims : ∀ i < b, H.Edits L q i → isDim (H.st L i).pc = true → 0 < H.num L i (dimReg (H.st L i).pc) ∧ H.num L i (dimReg (H.st L i).pc) ≤ T k)
    (prev : ∀ i < b, H.Edits L q i → ∀ e p z, H.X.ev e = .own L (L, i) p z → (∃ l, H.X.rf e l x) → ∃ v, H.X.rv e = .num v ∧ k.mapOf v = some (view k q (H.dimAt L q i))) :
    ∃ v, H.X.rv x = .num v ∧ k.mapOf v = some (view k q (H.dimAt L q b)) := by
  have s := H.setup
  have wf := H.ok.wf
  have wb := s.work_bounds L.1.isLt q.isLt
  obtain ⟨-, len, gget⟩ := s.gl_get (s.buffer .work) wb.1 wb.2.1
  have g8 : ∀ l ∈ gl k (work k L.1 q) 128, (H.X.space l).bits = 8 := by
    intro l hl
    obtain ⟨j, hj, hl⟩ := mem_gl hl
    obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte hl
    rw [H.graph.space]; rfl
  have ne : gl k (work k L.1 q) 128 ≠ [] := by intro h; rw [h] at len; simp at len
  classical
  by_cases hex : ∃ i < b, H.Edits L q i
  · obtain ⟨i, hi, he, last⟩ : ∃ i < b, H.Edits L q i ∧ ∀ j, i < j → j < b → ¬H.Edits L q j := by
      obtain ⟨i0, h0, h1⟩ := hex
      refine ⟨Nat.findGreatest (H.Edits L q) (b - 1), by have := Nat.findGreatest_le (P := H.Edits L q) (b - 1); omega, Nat.findGreatest_spec (m := i0) (by omega) h1, fun j h2 h3 => Nat.findGreatest_is_greatest h2 (by omega)⟩
    obtain ⟨e, x0, y, hev, uniq, hy, step⟩ := edit_ev he (past.mono (by omega))
    have ew : H.X.Writes e := by simp [Exec.Writes, Exec.acc?, hev]; rfl
    have er : H.X.Reads e := by simp [Exec.Reads, Exec.acc?, hev]; rfl
    have efp : H.X.fp e = gl k (work k L.1 q) 128 := by simp only [Exec.fp_own hev, Ev.fp]; exact List.map_id _
    have hrv : H.X.rv e = x0 := by simp [Exec.rv, Exec.acc?, hev]
    have hc := S.after i hi (.inr he) e _ _ hev
    have gen : ∀ {j}, (H.Seeds L q j ∨ H.Edits L q j) → ∀ {w p z}, H.X.ev w = .own L (L, j) p z → H.X.proxy w = .generic ∧ p = 0 ∧ ∃ a, z = .acc a := by
      intro j hs w p z hw
      rcases hs with hs | hs
      · obtain ⟨j', -, rfl, rfl⟩ := seed_own hs hw
        exact ⟨by simp [Exec.proxy, hw], rfl, _, rfl⟩
      · obtain ⟨_, _, rfl, rfl⟩ := edit_own hs hw
        exact ⟨by simp [Exec.proxy, hw], rfl, _, rfl⟩
    have from_ : ∀ {p : Nat} {l w}, (gl k (work k L.1 q) 128)[p]? = some l → H.X.rf w l x → w = e := fun {p l w} hp hw => by
      refine (?_ : w = e ∨ H.X.IsInit w ∨ H.X.Cause w e).elim id (hides hw (by rw [Exec.In, efp]; exact List.mem_of_getElem? hp) ew hc.2 hc.1)
      rcases S.only w l hw with h | ⟨j, hj, hs, p', z, ha⟩
      · exact .inr (.inl h)
      obtain ⟨g1, -, _, rfl⟩ := gen hs ha
      have hji : j ≤ i := by
        rcases hs with hs | hs
        · exact (order j i hs he hi hj).le
        · by_contra h; exact last j (by omega) hj hs
      rcases hji.lt_or_eq with h | rfl
      · exact .inr (.inr (global_cause ha hev h g1 (gen (.inr he) hev).1))
      · exact .inl (uniq _ _ _ ha)
    obtain ⟨v, hv, hm⟩ := prev i hi he e _ _ hev (by
      have h0 := List.getElem?_eq_getElem (l := gl k (work k L.1 q) 128) (i := 0) (by omega)
      obtain ⟨w, hw⟩ := wf.rf_total x _ S.reads (by rw [Exec.In, S.fp]; exact List.mem_of_getElem? h0)
      exact ⟨_, from_ h0 hw ▸ hw⟩)
    have wv : H.X.wv e = .num y := by
      have h1 : x0 = .num v := hrv.symm.trans hv
      have h2 : y % 2 ^ (8 * 128) = y := Nat.mod_eq_of_lt (by simpa using hy)
      rw [h1] at hev
      unfold Exec.wv Exec.acc?
      rw [hev]
      show ((Upd.eval (.atom .exch [y] 128) (.num v)).getD (.num v)) = .num y
      simp only [Upd.eval, AtomOp.apply, Option.getD_some, h2]
    have hd := dimAt_ok (H := H) (L := L) (q := q) (b := i) fun j hj => dims j (by omega)
    refine ⟨y, read_bytes wf S.reads S.fp g8 ne (by rw [len, show (256 : Nat) = 2 ^ 8 by decide, ← pow_mul]; exact hy) fun p l w hp hw => ?_, ?_⟩
    · obtain rfl := from_ hp hw
      exact ⟨y, p, wv, by rw [efp]; exact hp, rfl⟩
    · rw [step v _ (hrv ▸ hv) hm hd.1 hd.2 (dims i hi he)]
      rw [dimAt_keep (H := H) (L := L) (q := q) (i := i + 1) (b := b) (by omega) (fun j h1 h2 => last j (by omega) h2), dimAt]
      cases hz : isDim (H.st L i).pc <;> simp [he, hz]
  · have hd : H.dimAt L q b = T k := dimAt_keep (H := H) (L := L) (q := q) (i := 0) (b := b) (by omega) fun j _ h2 h => hex ⟨j, h2, h⟩
    have hy : k.arg (mapParam q) < 256 ^ 128 := by
      obtain ⟨v, hv, hs⟩ : ∃ v, pars[mapParam q]? = some v ∧ v.size = 128 := by
        clear * -; revert q; intro q; fin_cases q <;> exact ⟨_, rfl, rfl⟩
      have h := KLaunch.field_arg s.admits (s.params.symm ▸ hv)
      rw [hs] at h
      rw [← h]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    refine ⟨k.arg (mapParam q), read_bytes wf S.reads S.fp g8 ne (by rw [len]; exact hy) fun p l w hp hw => ?_, by rw [hd]; exact s.view_initial q⟩
    obtain ⟨hp128, hpl⟩ := (gget p l).1 hp
    obtain ⟨i, hi, hs, h1, h2⟩ := seeded (p / 8) (by omega)
    obtain ⟨z, hz⟩ := seed_ev hs (past.mono (by omega)) (j := p / 8 - seedOff (H.st L i).pc) (by omega)
    rw [show seedOff (H.st L i).pc + (p / 8 - seedOff (H.st L i).pc) = p / 8 by omega] at hz
    have at8 : ∀ n < 16, ∀ j l, (gl k (work k L.1 q + 8 * n) 8)[j]? = some l ↔ j < 8 ∧ k.allocLoc 1 (work k L.1 q + 8 * n + j) = some l := fun n hn => (s.gl_get (s.buffer .work) (a := work k L.1 q + 8 * n) (w := 8) (by omega) (by omega)).2.2
    have zfp : H.X.fp z = gl k (work k L.1 q + 8 * (p / 8)) 8 := by simp only [Exec.fp_own hz, Ev.fp]; exact List.map_id _
    have zl : H.X.In z l := by
      rw [Exec.In, zfp]
      exact List.mem_of_getElem? ((at8 (p / 8) (by omega) (p % 8) l).2 ⟨by omega, by rw [← hpl]; congr 1; omega⟩)
    have hc := S.after i hi (.inl hs) z _ _ hz
    rcases S.only w l hw with h | ⟨j, hj, hs', p', y, ha⟩
    · obtain rfl := hides hw zl (by simp [Exec.Writes, Exec.acc?, hz]; rfl) hc.2 hc.1 (.inl h)
      obtain ⟨_, _, h⟩ := h
      rw [hz] at h; cases h
    have hs' := hs'.resolve_right fun h => hex ⟨j, hj, h⟩
    obtain ⟨m, hm, rfl, rfl⟩ := seed_own hs' ha
    have wfp := Exec.fp_own ha
    have wl := (wf.rf_wf _ _ _ hw).2.2.1
    simp only [Ev.fp] at wfp
    have wfp := wfp.trans (List.map_id _)
    rw [Exec.In, wfp] at wl
    obtain ⟨c, hc1⟩ := List.mem_iff_getElem?.1 wl
    have off : seedOff (H.st L j).pc + 4 ≤ 16 := Nat.le_of_ble_eq_true (List.all_eq_true.1 seeds_off _ hs'.1)
    have hc2 := (at8 _ (by omega) c l).1 hc1
    have e := allocLoc_inj hc2.2 hpl
    have e1 : seedOff (H.st L j).pc + m = p / 8 := by omega
    refine ⟨seedWord k q (p / 8), c, ?_, by rw [wfp]; exact hc1, ?_⟩
    · rw [e1] at ha
      unfold Exec.wv Exec.acc?; rw [ha]; rfl
    · obtain rfl : c = p % 8 := by omega
      show bits ((k.arg (mapParam q)).field (8 * (p / 8)) 8) (8 * (p % 8)) 8 = _
      have hb : ∀ x i, bits x (8 * i) 8 = x / 256 ^ i % 256 := fun x i => by unfold bits; rw [pow_mul]; rfl
      rw [hb, hb, field_byte _ _ (by omega), show 8 * (p / 8) + p % 8 = p by omega]

/-- What an edit reads, if only seeds and edits of its lane are read, is what came before it. -/
theorem edit_sees {i p : Nat} {e : H.E} {z} (he : H.Edits L q i) (hev : H.X.ev e = .own L (L, i) p z)
    (src : ∀ w l, H.X.rf w l e → H.X.IsInit w ∨ ∃ j, (H.Seeds L q j ∨ H.Edits L q j) ∧ ∃ p z, H.X.ev w = .own L (L, j) p z) : Sees (H := H) (L := L) (q := q) i e := by
  have gen : ∀ {j}, (H.Seeds L q j ∨ H.Edits L q j) → ∀ {w p z}, H.X.ev w = .own L (L, j) p z → H.X.proxy w = .generic ∧ p = 0 ∧ ∃ a, z = .acc a := by
    intro j hs w p z hw
    rcases hs with hs | hs
    · obtain ⟨j', -, rfl, rfl⟩ := seed_own hs hw
      exact ⟨by simp [Exec.proxy, hw], rfl, _, rfl⟩
    · obtain ⟨_, _, rfl, rfl⟩ := edit_own hs hw
      exact ⟨by simp [Exec.proxy, hw], rfl, _, rfl⟩
  obtain ⟨x0, y, rfl, rfl⟩ := edit_own he hev
  refine ⟨by simp [Exec.Reads, Exec.acc?, hev]; rfl, by simp only [Exec.fp_own hev, Ev.fp]; exact List.map_id _, fun j hj hs a p z ha => ?_, fun w l hw => ?_⟩
  · obtain ⟨g1, -, _, rfl⟩ := gen hs ha
    refine ⟨?_, global_cause ha hev hj g1 (gen (.inr he) hev).1⟩
    rintro rfl; rw [hev] at ha; cases ha; omega
  · rcases src w l hw with h | ⟨j, hs, p, z, ha⟩
    · exact .inl h
    obtain ⟨g1, rfl, _, rfl⟩ := gen hs ha
    refine .inr ⟨j, ?_, hs, _, _, ha⟩
    rcases lt_trichotomy j i with h | h | h
    · exact h
    · subst h
      have one : ∀ j' j'' z z', ownAt H.runs L j 0 j' = some z → ownAt H.runs L j 0 j'' = some z' → j' = j'' := by
        obtain ⟨h1, h2, h3⟩ := he
        have hr := List.getElem?_eq_getElem h3
        obtain ⟨_, _, ho, -⟩ := edit_rec hr (H.past_of hev) h1
        intro a b z z' ha hb
        rw [own_at hr, ho] at ha hb
        rcases a with _ | a <;> rcases b with _ | b <;> simp at ha hb ⊢
      obtain rfl := same_ev ha hev one
      exact (H.ok.noThinAir _ (.single (.inr (.inr ⟨l, hw⟩)))).elim
    · exact (H.ok.cohCause w e (.inl ⟨l, hw⟩) (global_cause hev ha h (gen (.inr he) hev).1 g1)).elim

end History
end Lachesis.GatedDelta
