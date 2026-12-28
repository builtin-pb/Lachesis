import Kernels.GemmListener.LifeTmem

/-! # Whatever reaches into another block falls within its life -/

namespace Lachesis.GemmListener
open Front Exec Ring

variable {k : KLaunch} {d : KDecoded} {E : Type} {W : World k d E}

/-- A place that a block holds and that others can reach. -/
abbrev Out (d : KDecoded) (l : Loc) : Prop := d.V.spaceOf l = .shared ∨ d.V.spaceOf l = .tmem

theorem heap_in {l : Loc} (h : ∃ i o, l = .heap i o) : ¬Out d l := by obtain ⟨_, _, rfl⟩ := h; rintro (h | h) <;> cases h

/-- What reaches out of block `c` in a thread's own events. -/
inductive Reach (k : KLaunch) (c : Nat) : Act → Ev Loc → Nat → Prop
  | arrive {r o tx wr s v} : Reach k c (.arrive r o tx wr s) (.acc ⟨mb (bl k c r) o, .rmw (.strong (.relaxed, wr) s) (.mb 1 (tx : Nat)) (some .ret) v⟩) (bl k c r)
  | grant {b v} (hr : rk k c % 2 = 0) : Reach k c .alloc (.acc ⟨cells c ++ cells (bl k c (rk k c + 1)), .rmw .weak (.alloc b 16) none v⟩) (bl k c (mate (rk k c)))
  | look {fp s c' v} : Reach k c .alloc (.acc ⟨fp, .read s (.wait c') v⟩) (bl k c (mate (rk k c)))
  | reset {fp n} (hr : rk k c % 2 = 1) : Reach k c .alloc (.acc ⟨fp, .write (.strong .relaxed .cluster) n⟩) (bl k c (mate (rk k c)))

def Near (k : KLaunch) (d : KDecoded) (c : Nat) (x : Act) (y : Ev Loc) : Prop := ∀ l ∈ y.fp, Out d l → Loc.home l = c ∨ Reach k c x y (Loc.home l)

section
variable {c : Nat} {x : Act} {y : Ev Loc}
theorem near_nil (h : y.fp = []) : Near k d c x y := fun l hl => by rw [h] at hl; cases hl
theorem near_one {l : Loc} (h : y.fp = [l]) (h' : ¬Out d l) : Near k d c x y := fun l hl => by rw [h, List.mem_singleton] at hl; rw [hl]; exact fun h => (h' h).elim
theorem near_by {o n : Nat} (h : y.fp = by_ c o n) : Near k d c x y := fun l hl _ => .inl (by rw [h] at hl; obtain ⟨_, rfl, -⟩ := mem_by.1 hl; exact home_sm _ _)
theorem near_given (h : ∀ l ∈ y.fp, Given k d l) : Near k d c x y := fun l hl h' => (heap_in (h l hl).1 h').elim
theorem near_cells (h : y.fp = cells c) : Near k d c x y := fun l hl _ => .inl (by rw [h] at hl; obtain ⟨_, -, _, -, rfl⟩ := mem_cells.1 hl; rfl)
theorem near_met {w m site arg : Nat} {ord : Bool} {told : Told} : ∀ st ∈ met c w m site arg ord told, ∀ y ∈ st, Near k d c x y := by
  simp only [met, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> exact near_one rfl (by rintro (h | h) <;> cases h)

theorem Did.near {w l p m m' : Nat} {q q' : St} {r : Rec} (h : Did k d c w l p m x q r m' q') (h0 : q.ptr = 0) : ∀ st ∈ r.own, ∀ y ∈ st, Near k d c x y := by
  have res {l : Loc} (h : d.V.spaceOf l = .res) : ¬Out d l := by rw [Out, h]; rintro (h | h) <;> cases h
  cases h with
  | allocEven hl hr hb hf =>
    have hm : mate (rk k c) = rk k c + 1 := by unfold mate; rw [ite_eq_left hr]
    simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, handWait, handPut, ptrPut, allocAgain, allocLast]
    refine ⟨near_met, ⟨⟨near_one rfl (res rfl), ?_, ?_, ?_, near_by rfl⟩, ?_⟩, near_one rfl (res rfl), near_one rfl (res rfl)⟩
    · intro l hl _
      rcases List.mem_append.1 (show l ∈ cells c ++ cells (bl k c (rk k c + 1)) from hl) with h | h <;> obtain ⟨_, -, _, -, rfl⟩ := mem_cells.1 h
      · exact .inl rfl
      · exact .inr (hm ▸ .grant hr)
    iterate 2 exact fun l hl _ => .inl (by rw [List.mem_singleton.1 hl]; rfl)
    · split
      · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact fun l hl _ => .inl (by rw [List.mem_singleton.1 hl]; rfl)
      · nofun
  | allocOdd hl hr hb =>
    have hm : mate (rk k c) = rk k c - 1 := by unfold mate; rw [ite_eq_right (by omega)]
    simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, handWait, handPut, ptrPut, allocAgain, allocLast]
    refine ⟨near_met, ?_, near_by rfl, ?_, near_one rfl (res rfl), near_one rfl (res rfl)⟩
    · exact fun l hl _ => .inr (by rw [List.mem_singleton.1 hl, ← hm]; exact .look)
    · exact fun l hl _ => .inr (by rw [List.mem_singleton.1 hl, ← hm]; exact .reset hr)
  | relinquish =>
    simp only [List.forall_mem_append]
    refine ⟨near_met, ?_, ?_⟩ <;> split <;> simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    all_goals exact near_one rfl (res rfl)
  | dealloc =>
    simp only [List.forall_mem_append]
    refine ⟨near_met, ?_, ?_⟩ <;> split <;> simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    · exact ⟨near_one rfl (res rfl), near_cells rfl⟩
    · exact near_one rfl (res rfl)
  | loose hp => exact (hp h0).elim
  | arrive =>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    intro l hl _
    obtain ⟨_, rfl, -⟩ := mem_by.1 hl
    exact .inr (by rw [home_sm]; exact .arrive)
  | row hf | colOne hf =>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact near_given hf.2
  | shfl | elect | wbar => exact near_met
  | _ =>
    simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, List.forall_mem_map]
    first
    | exact near_nil rfl
    | exact near_by rfl
    | exact ⟨near_met, near_one rfl (res rfl)⟩
    | exact ⟨near_met, by unfold allocLast; simpa using near_one rfl (res rfl)⟩
    | exact ⟨near_nil rfl, near_nil rfl⟩
    | exact ⟨near_met, near_one rfl (res rfl), near_one rfl (res rfl)⟩
    | exact ⟨near_met, near_nil rfl⟩
    | exact ⟨near_nil rfl, near_met⟩
    | exact ⟨near_by rfl, near_by rfl⟩
    | exact ⟨near_one rfl (res rfl), near_nil rfl⟩
    | exact ⟨near_nil rfl, near_one rfl (res rfl), near_nil rfl⟩
    | exact fun _ _ => near_nil rfl
    | exact fun ⟨_, _⟩ _ => near_by rfl
end

namespace World
variable (R : W.Right) (hd : W.Done) {t : Thread k} {i j : Nat} {x : Entry} {y : Ev Loc} {e i0 : E} {l : Loc}
include R hd

/-- In the end every record of the list is over. -/
theorem over (D : W.Do t i x j y e) : ∃ r, W.Over t i x r := by
  obtain ⟨hx, hD⟩ := R.mem D
  obtain ⟨i', r, V⟩ := hd.all t ⟨t, e, _, _, _, rfl, D.ev⟩ x hx hD
  by_cases hs : x.act.isMeet = true
  · obtain ⟨y', hy⟩ : ∃ y', (r.own[0]?).bind (·[0]?) = some y' := by
      obtain ⟨_, _, _, h0, hr⟩ := V.said
      generalize x.act = a at hr hs
      cases hr <;> first | exact ⟨_, rfl⟩ | cases hs | exact absurd h0 ‹_›
    obtain ⟨e', he'⟩ := V.all hy
    have h1 := R.order D ⟨V.tag, he'⟩
    have h2 := R.order ⟨V.tag, he'⟩ D
    have h3 : ¬x.lt x := by unfold Entry.lt; omega
    obtain rfl : i' = i := by have := mt h1.1 h3; have := mt h2.1 h3; omega
    exact ⟨r, V⟩
  · obtain ⟨i1, rc, n, h1, h2, h3, h | ⟨x', h⟩ | ⟨x', h, h', -⟩⟩ := R.own D.ev
    all_goals cases h1
    · rw [D.tag] at h; cases h.1
    · obtain rfl := Option.some.inj (D.tag.symm.trans h.tag)
      refine ⟨rc, h, Bool.eq_false_iff.2 fun hf => ?_, fun hy => hd.whole.own_event (by rw [ownAt, h2]; exact hy)⟩
      simp only [StepOut.fails, List.any_eq_true] at hf
      obtain ⟨st, hst, z, hz, hf⟩ := hf
      obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hst
      obtain ⟨b, hb⟩ := List.mem_iff_getElem?.1 hz
      obtain ⟨e', he'⟩ := hd.whole.own_event (t := t) (i := i) (k := a) (j := b) (x := z) (by simp [ownAt, h2, ha, hb])
      cases z <;> simp at hf
      exact R.fine he'
    · obtain rfl := Option.some.inj (D.tag.symm.trans h)
      exact (hs h').elim

/-- Behind the opening, and before the end of block `r`'s life. -/
def Meant (W : World k d E) (t : Thread k) (x : Entry) (c : Nat) (e : E) : Prop := (met0 t).lt x ∧ ∃ r < 4, c = bl k t.1 r ∧ W.Ends c e

omit R hd in
theorem behind {v : Nat} (h : x.v = v + 1) : (met0 t).lt x := .inl (by rw [h]; exact Nat.succ_pos v)

theorem own_meant {c : Nat} (D : W.Do t i x j y e) (hr : Reach k t.1 x.act y c) (hc : c ≠ t.1) : Meant W t x c e := by
  have h4 := W.set.rk_lt t.1
  have hm : mate (rk k t.1) < 4 := by unfold mate; split <;> omega
  have far := fun h => far_acts (R.mem D).1 h h4
  generalize ha : x.act = a at hr
  cases hr with
  | arrive =>
    cases far (by rw [ha]; rfl) with
    | own hx => rw [ha] at hx; cases hx; exact (hc (W.set.bl_rk t.1.isLt)).elim
    | back hw hv hxv hx => have hx' := hx; rw [ha] at hx'; cases hx'; exact ⟨behind hxv, 0, by decide, rfl, ends_back R hd D hv hxv hx⟩
    | ans hw hv hxv hx => have hx' := hx; rw [ha] at hx'; cases hx'; exact ⟨behind hxv, _, hw.2.2, rfl, ends_arm R hd D hw hv hxv hx⟩
    | tempty hw hv hxv hx => have hx' := hx; rw [ha] at hx'; cases hx'; exact ⟨behind hxv, _, by unfold lead; omega, rfl, ends_tempty R hd D hw hv hxv hx⟩
    | heard hw hv hj hxv hxj hx => have hx' := hx; rw [ha] at hx'; cases hx'; exact ⟨behind hxv, _, by unfold lead; omega, rfl, ends_heard R hd D hw hv hj hxv hxj hx⟩
    | hear hw hv hj hxv hxj hx => have hx' := hx; rw [ha] at hx'; cases hx'; exact ⟨behind hxv, _, hw.2.1, rfl, ends_hear R hd D hw hv hj hxv hxj hx⟩
    | gone hw hxv hx =>
      have hx' := hx; rw [ha] at hx'; cases hx'
      refine ⟨behind hxv, _, hm, rfl, ?_⟩
      obtain ⟨u, hu, h1, -, hcu, hL, hk⟩ := other D.ev hm (w' := 0) (l := 0) (by decide) (by decide)
      obtain ⟨iq, xq, vq, q, -, -, -, Dq, hq⟩ := wait_gone hd hL h1
      rw [hu] at hq
      refine ends_counted R hd (w := .gone (bl k t.1 (mate (rk k t.1)))) (p := ln t) ⟨(near (t := t) W.set hm).2.2, (ln_lt t), t, i, x, e, ?_, ?_⟩ hq Nat.zero_lt_one (.inl rfl)
      · simp only [Wd.Seat, Wd.blk, (near (t := t) W.set hm).2.1]
        exact ⟨(near (t := t) W.set hm).1, hw, trivial, by unfold mate; split_ifs <;> omega, trivial, _, _, hx⟩
      · change W.Hit t i x _ ((Mode.ring 32 []).upd _) e e
        rw [Mode.upd_ring (ln_lt t)]; exact .own D
    | alloc _ _ _ _ hx | ask _ _ _ hx | load _ _ _ _ _ hx | mma _ _ _ _ _ _ hx | empty _ _ _ _ _ hx | tfull _ _ _ _ hx => rw [ha] at hx; cases hx
  | grant | look | reset =>
    cases far (by rw [ha]; rfl) with
    | alloc hw hv hj hi =>
      refine ⟨.inr ⟨hv.symm, .inr ⟨hj.symm, by rw [hi]; exact (by decide : 362 < 818)⟩⟩, _, hm, rfl, ?_⟩
      first
      | exact ends_look R hd D hw hv
      | exact ends_reset R hd D hw ‹_› hv
      | exact ends_grant R hd D hw ‹_› hv ⟨t.1, 0, 0, List.mem_append_left _ (by unfold cells; simp)⟩
    | own hx | heard _ _ _ _ _ hx | hear _ _ _ _ _ hx | back _ _ _ hx | ans _ _ _ hx | tempty _ _ _ hx | gone _ _ hx | ask _ _ _ hx | load _ _ _ _ _ hx | mma _ _ _ _ _ _ hx | empty _ _ _ _ _ hx | tfull _ _ _ _ hx => rw [ha] at hx; cases hx

omit R hd in
/-- A product reads and writes in the two blocks of its pair. -/
theorem _root_.Lachesis.GemmListener.MmaSum.reach {c h p0 p1 s a q : Nat} {acc : Bool} {U : List (Access Loc Nat .unit)} (H : MmaSum c h p0 p1 s a acc q U) (hc : c = p0 ∨ c = p1) {b0 : Access Loc Nat .unit} (hb : b0 ∈ U) (hl : l ∈ b0.fp) : Half b0.op ∧ (Loc.home l = p0 ∨ Loc.home l = p1) := by
  obtain ⟨A, B0, B1, vs, ws, f, -, rfl, -, -, -, ⟨hA, hB0, hB1⟩, -⟩ := H
  have home {c o n : Nat} (hl : l ∈ by_ c o n) : Loc.home l = c := by obtain ⟨_, rfl, -⟩ := mem_by.1 hl; exact home_sm _ _
  have cell (hl : l ∈ accFp c a) : Loc.home l = c := by obtain ⟨_, -, _, -, rfl⟩ := mem_acc.1 hl; rfl
  rcases List.mem_append.1 hb with hb | hb
  · obtain ⟨⟨⟨fp, op⟩, v⟩, hm, rfl⟩ := List.mem_map.1 hb
    refine ⟨trivial, ?_⟩
    have hm := (List.of_mem_zip hm).1
    simp only [readList, List.cons_append, List.nil_append, List.mem_cons, List.mem_ite_nil_right, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, rfl, -⟩
    · rw [home (hA l hl)]; exact hc
    · exact .inl (home (hB0 l hl))
    · exact .inr (home (hB1 l hl))
    · rw [cell hl]; exact hc
  · obtain rfl := List.mem_singleton.1 hb
    exact ⟨trivial, by rw [cell hl]; exact hc⟩

theorem unit_meant {b : Access Loc E .unit} (he : W.H.ev e = .unit i0 b) (hl : l ∈ b.fp) (h : ∀ t r j y, W.H.ev i0 = .own t r j y → Out d l ∧ Loc.home l ≠ t.1 ∨ ∃ n, y = .issue (.tryCancel n)) : ∃ (t : Thread k) (i : Nat) (x : Entry) (y : Ev Loc), W.Do t i x 0 y i0 ∧ Meant W t x (Loc.home l) e := by
  obtain ⟨t, i, u, n, r, y, U, b0, hi0, hrec, hy, hU, hb, hs, all⟩ := unit_of hd he
  have h := h _ _ _ _ hi0
  have mem := List.mem_of_getElem? hb
  have hfp := hs.fp
  rw [hfp] at hl
  obtain ⟨i1, rc, n1, h1, h2, h3, hq | hx⟩ := R.own hi0
  · cases h1
    obtain rfl := Option.some.inj (hrec.symm.trans h2)
    rw [hq.2.1] at hU; cases hU
  cases h1
  obtain ⟨x, D⟩ : ∃ x, W.Do t i x 0 y i0 := hx.elim (fun ⟨x, h⟩ => ⟨x, h.tag, hi0⟩) fun ⟨x, h, _⟩ => ⟨x, h, hi0⟩
  clear hx
  refine ⟨t, i, x, y, D, ?_⟩
  obtain ⟨r', V⟩ := over R hd D
  obtain rfl := Option.some.inj (hrec.symm.trans V.rec_)
  have h4 := W.set.rk_lt t.1
  have far := fun h => far_acts (R.mem D).1 h h4
  have home {c o n : Nat} (hl : l ∈ by_ c o n) : Loc.home l = c := by obtain ⟨_, rfl, -⟩ := mem_by.1 hl; exact home_sm _ _
  obtain ⟨_, _, _, h0, hr'⟩ := V.said
  generalize ha : x.act = a at hr'
  cases hr' with
  | loose hp => exact (hp h0).elim
  | tcld | badLd =>
    obtain rfl | u := u
    swap
    · cases hU
    cases hU; cases hy
    simp only [List.mem_map] at mem
    obtain ⟨⟨c, v⟩, hc, rfl⟩ := mem
    have hc := (List.of_mem_zip hc).1
    unfold ldCells at hc
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hc
    rw [List.mem_singleton.1 hl] at h
    exact h.elim (fun h => (h.2 rfl).elim) nofun
  | store hsU =>
    obtain rfl | u := u
    swap
    · cases hU
    cases hU; cases hy
    obtain ⟨s, g, v, rfl, -, hs1, hg⟩ := hsU.bytes
    refine h.elim (fun h => ?_) nofun
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact (h.2 (home (hs1 l hl))).elim
    · obtain ⟨_, -, _, -, _, -, h'⟩ := hg l hl
      unfold Arr.at at h'
      split at h' <;> [skip; cases h']
      obtain ⟨_, _, -, -, -, h'⟩ := allocLoc_byte h'
      exact (heap_in ⟨_, _, h'⟩ h.1).elim
  | ask =>
    cases far (by rw [ha]; rfl) with
    | @ask v hw hv hxv hx =>
      have hx' := hx; rw [ha] at hx'; cases hx'
      have hu : u < 4 := by
        have := (List.getElem?_eq_some_iff.1 hU).1; simpa using this
      rw [List.getElem?_map, List.getElem?_range hu] at hU
      cases hU
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hy)
      obtain ⟨s, b', hs1, hs2⟩ := all (n' := 1) rfl
      rw [hs2.signal] at hs1
      have M {e' w} (hh : l ∈ by_ (bl k t.1 u) (respAt (v % 2)) 16 ∨ l ∈ mb (bl k t.1 u) (ansAt (v % 2))) (h' : W.H.ev e' = .unit i0 (.signal (mb (bl k t.1 u) (ansAt (v % 2))) (.mb 0 (-16)) w)) (h : e = e' ∨ W.H.Before e e') : Meant W t x (Loc.home l) e :=
        ⟨behind hxv, u, hu, hh.elim home home, hh.elim home home ▸ ends_ask R hd D h' hu hw hv hxv hx h⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact M (.inl hl) hs1 (.inr (before_signal he hs trivial hs1 rfl))
      · rw [hs.signal] at he
        exact M (.inr hl) he (.inl rfl)
    | own hx | heard _ _ _ _ _ hx | hear _ _ _ _ _ hx | alloc _ _ _ _ hx | back _ _ _ hx | ans _ _ _ hx | tempty _ _ _ hx | gone _ _ hx | load _ _ _ _ _ hx | mma _ _ _ _ _ _ hx | empty _ _ _ _ _ hx | tfull _ _ _ _ hx => rw [ha] at hx; cases hx
  | @load ds _ _ _ _ _ _ _ us hlen hu =>
    cases far (by rw [ha]; rfl) with
    | load hw hv hj hxv hxj hx hd' =>
      have hx' := hx; rw [ha] at hx'; cases hx'
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hy)
      refine h.elim (fun h => ?_) nofun
      obtain ⟨r, hr⟩ : ∃ r, ds[u]? = some r := ⟨_, List.getElem?_eq_getElem (hlen ▸ (List.getElem?_eq_some_iff.1 hU).1)⟩
      obtain ⟨_, hU', s, g, f, v, w, rfl, hs1, hg, -⟩ := hu u r hr
      cases hU.symm.trans hU'
      obtain ⟨hr4, hp⟩ := hd' r (List.mem_of_getElem? hr)
      obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hp
      obtain ⟨sg, b', hs1', hs2⟩ := all (n' := 2) rfl
      rw [hs2.signal] at hs1'
      have M (hh : Half b0.op) (hl : l ∈ g ∨ l ∈ f) : Meant W t x (Loc.home l) e :=
        have hl := (hg l).1 hl
        ⟨behind hxv, r, hr4, home hl, home hl ▸ ends_load R hd hr4 D hs1' hw hv hj hxv hxj hx hp (.inr (before_signal he hs hh hs1' rfl))⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with (rfl | rfl | rfl) | mem
      · exact (heap_in (hs1 l hl).1 h.1).elim
      · exact M trivial (.inl hl)
      · rw [hs.signal] at he
        exact ⟨behind hxv, r, hr4, home hl, home hl ▸ ends_load R hd hr4 D he hw hv hj hxv hxj hx hp (.inl rfl)⟩
      · split at mem
        · cases mem
        · obtain rfl := List.mem_singleton.1 mem
          exact M trivial (.inr hl)
    | own hx | heard _ _ _ _ _ hx | hear _ _ _ _ _ hx | alloc _ _ _ _ hx | back _ _ _ hx | ans _ _ _ hx | tempty _ _ _ hx | gone _ _ hx | ask _ _ _ hx | mma _ _ _ _ _ _ hx | empty _ _ _ _ _ hx | tfull _ _ _ _ hx => rw [ha] at hx; cases hx
  | mma _ hv0 hv1 =>
    cases far (by rw [ha]; rfl) with
    | mma hw hlx hv hj hxv hxj hx =>
      have hl0 : lead (rk k t.1) = rk k t.1 := by unfold lead; omega
      rw [hl0] at hv0 hv1
      have M {g : AsyncOp} (D : W.Do t i x 0 (.issue g) i0) (hg : g.committed = true) (hm : Half b0.op ∧ (Loc.home l = bl k t.1 (rk k t.1) ∨ Loc.home l = bl k t.1 (rk k t.1 + 1))) : Meant W t x (Loc.home l) e := by
        obtain ⟨h, hh, hc⟩ : ∃ h < 2, Loc.home l = bl k t.1 (rk k t.1 + h) := hm.2.elim (⟨0, by decide, ·⟩) (⟨1, by decide, ·⟩)
        exact ⟨behind hxv, _, by omega, hc, hc ▸ ends_mma R hd hh D hg he hs hm.1 hw ((R.mem D).2 hlx) hv hj hxv hxj⟩
      rcases u with _ | _ | u
      · cases hU; cases hy; exact M D rfl (hv0.reach (.inl rfl) mem hl)
      · cases hU; cases hy; exact M D rfl (hv1.reach (.inr rfl) mem hl)
      · cases hU
    | own hx | heard _ _ _ _ _ hx | hear _ _ _ _ _ hx | alloc _ _ _ _ hx | back _ _ _ hx | ans _ _ _ hx | tempty _ _ _ hx | gone _ _ hx | ask _ _ _ hx | load _ _ _ _ _ hx | empty _ _ _ _ _ hx | tfull _ _ _ _ hx => rw [ha] at hx; cases hx
  | commit =>
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hy)
    rw [List.getElem?_map, Option.map_eq_some_iff] at hU
    obtain ⟨⟨r, u'⟩, hr, rfl⟩ := hU
    rw [List.getElem?_zipIdx, Option.map_eq_some_iff] at hr
    obtain ⟨_, hr, hr'⟩ := hr
    cases hr'
    obtain rfl := List.mem_singleton.1 mem
    rw [hs.signal] at he
    cases far (by rw [ha]; rfl) with
    | empty hw hv hj hxv hxj hx =>
      have hx' := hx; rw [ha] at hx'; cases hx'
      have hr := List.mem_of_getElem? hr
      have hr4 : r < 4 := by simp at hr; omega
      exact ⟨behind hxv, r, hr4, home hl, home hl ▸ ends_empty R hd D he hw hr4 hv hj hxv hxj hx⟩
    | tfull hw hv hxv hxj hx =>
      have hx' := hx; rw [ha] at hx'; cases hx'
      obtain ⟨h, hh, rfl⟩ : ∃ h < 2, r = rk k t.1 + h := by
        rcases u with _ | _ | u <;> cases hr
        exacts [⟨0, by decide, rfl⟩, ⟨1, by decide, rfl⟩]
      exact ⟨behind hxv, _, by omega, home hl, home hl ▸ ends_tfull R hd hh D he hw hv hxv hx (.inl rfl)⟩
    | own hx | heard _ _ _ _ _ hx | hear _ _ _ _ _ hx | alloc _ _ _ _ hx | back _ _ _ hx | ans _ _ _ hx | tempty _ _ _ hx | gone _ _ hx | ask _ _ _ hx | load _ _ _ _ _ hx | mma _ _ _ _ _ _ hx => rw [ha] at hx; cases hx
  | _ => cases hU

/-- **What reaches into another block, or a cancellation's writes, falls within that block's lifetime.** -/
theorem _root_.Lachesis.GemmListener.lifetime (h : W.H.Remote e l ∨ W.H.CancelIn e l) : W.H.InLifetime (W.H.home l) e := by
  obtain ⟨_, _, _, _, _, _, _, hsp, hh, -⟩ := id W.he
  have fin {t : Thread k} {i j : Nat} {x : Entry} {y : Ev Loc} {e' : E} (D : W.Do t i x j y e') (he : e = e' ∨ W.H.issueOf e = some e') (M : Meant W t x (Loc.home l) e) : W.H.InLifetime (W.H.home l) e := by
    obtain ⟨hx, r, hr, hc, hE⟩ := M
    rw [hh]
    refine ⟨?_, hE⟩
    change ∃ o, _ ∧ W.H.ctaOf o = Loc.home l ∧ _
    rw [hc]; exact begun_all R D hx hr he
  cases he : W.H.ev e with
  | init l0 v =>
    rcases h with ⟨-, hl, -, h⟩ | ⟨-, i, r, h, -⟩
    · obtain rfl : l = l0 := by simpa [Exec.In, Exec.fp, he] using hl
      exact (h (by simp [originCta, ctaOf, thOf, he])).elim
    · simp [issueOf, he] at h
  | own t r j y =>
    rcases h with ⟨-, hl, ho, h⟩ | ⟨-, i, r, h, -⟩
    swap
    · simp [issueOf, he] at h
    have hl : l ∈ y.fp := by simpa [Exec.In, Exec.fp, he] using hl
    rw [show W.H.originCta e = t.1 by unfold originCta; rw [he]; exact W.he.own_cta he, hh] at h
    rw [hsp] at ho
    obtain ⟨i, rc, n, rfl, h2, h3, ⟨-, -, hq⟩ | ⟨x, V⟩ | ⟨x, -, -, -, h'⟩⟩ := R.own he
    · obtain ⟨st, hst, hy⟩ := Option.bind_eq_some_iff.1 h3
      have hst := List.mem_of_getElem? hst
      rcases hq with hq | ⟨st', hq, hQ⟩
      · rw [hq] at hst; cases hst
      · rw [hq, List.mem_singleton] at hst; subst hst
        have hQ := hQ y (List.mem_of_getElem? hy)
        unfold QuietEv at hQ
        split at hQ
        · rcases hQ.2 with hQ | hQ
          · obtain ⟨j, rfl⟩ := hQ l hl
            exfalso
            have ho : Out d (.byte par.name none j) := ho
            unfold Out Vars.spaceOf at ho
            split at ho <;> simp_all <;> split at ho <;> simp at ho
          · exact (heap_in (hQ l hl).1 ho).elim
        · cases hl
        · exact hQ.elim
    · obtain ⟨_, _, _, h0, hr⟩ := V.said
      obtain ⟨st, hst, hy⟩ := Option.bind_eq_some_iff.1 h3
      have D : W.Do t i x j y e := ⟨V.tag, he⟩
      rcases hr.near h0 st (List.mem_of_getElem? hst) y (List.mem_of_getElem? hy) l hl ho with h' | h'
      · exact (h h'.symm).elim
      · exact fin D (.inl rfl) (own_meant R hd D h' fun e => h e.symm)
    · obtain rfl : l = .meet t.1 (wp t) full x.m := by rcases h' with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact List.mem_singleton.1 hl
      rcases ho with ho | ho <;> cases ho
  | unit i0 b =>
    have hl : l ∈ b.fp := by simpa [Exec.In, Exec.fp, he] using h.elim (·.2.1) (·.1)
    obtain ⟨t, i, x, y, D, M⟩ := unit_meant R hd he hl fun t r j y h0 => by
      rcases h with ⟨-, -, ho, h⟩ | ⟨-, i1, n, h1, h2⟩
      · rw [show W.H.originCta e = t.1 by unfold originCta; rw [he]; exact W.he.own_cta h0, hh] at h
        rw [hsp] at ho
        exact .inl ⟨ho, fun e => h e.symm⟩
      · obtain rfl : i0 = i1 := by simpa [issueOf, he] using h1
        refine .inr ⟨n, ?_⟩
        unfold asyncOp at h2; rw [h0] at h2
        split at h2 <;> simp_all
    exact fin D (.inr (by simp [issueOf, he])) M

end World
end Lachesis.GemmListener
