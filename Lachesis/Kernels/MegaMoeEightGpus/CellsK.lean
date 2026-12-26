import Kernels.MegaMoeEightGpus.CellsY
import Kernels.MegaMoeEightGpus.CellsF

/-! # Who uses a cell of Tensor Memory -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i i' c x y : Nat} {e e' i0 i1 : W.E}

/-- **A use of cell `(c, x, y)`**: the grant and the free; a load of the epilogue; a product's write or its read of what it adds to; its read of scales; and a copy of scales. -/
inductive CU (W : World k C) (c x y : Nat) (e : W.E) : Prop
  | grant {t : Thread k} {i : Nat} {v : Val} {cs : List Loc} (h : W.H.ev e = .own t (t, i) 3 (.acc ⟨cs, .rmw .weak (.alloc 0 16) none v⟩)) (hpc : W.pc t i = 146) (h0 : ln t = 0) (hr : rk t = 0) (hc : ld t.1 = ld c) (hcs : ∀ l, l ∈ cs ↔ CellOf k (ld c) l ∨ CellOf k (ld c + 1) l) : CU W c x y e
  | free {t : Thread k} {i : Nat} {v : Val} {cs : List Loc} (h : W.H.ev e = .own t (t, i) 2 (.acc ⟨cs, .rmw .weak (.dealloc (rk t) 0 16) none v⟩)) (hpc : W.pc t i = 5771) (h0 : ln t = 0) (hc : t.1.val = c) (hcs : ∀ l, l ∈ cs ↔ CellOf k c l) : CU W c x y e
  | load {t : Thread k} {i n r kd : Nat} {i0 : W.E} {v : Val} (h : W.H.ev e = .unit i0 ⟨[k.own (.cell c x y)], .read .weak (.feed .tmem) v⟩) (h0 : W.H.ev i0 = .own t (t, i) 0 (.issue .tcLd)) (hc : t.1.val = c) (hw : 8 ≤ wp t) (hpc : W.pc t i ∈ tcL) (hn : W.rnd t i = n + 1) (hP : W.Posted c n 5 r)
      (hr : 1 ≤ r ∧ r ≤ 192) (hk : W.Posted c n 0 kd) (hk0 : kd ≠ 0) (hy : AccOf k c n (r16 r) (k.own (.cell c x y))) : CU W c x y e
  | prod {t : Thread k} {i n r : Nat} {i0 : W.E} {b : Access Loc W.E .unit} (h : W.H.ev e = .unit i0 b) (h0 : W.H.ev i0 = .own t (t, i) 0 (.issue (.mma (192 * (n % 2)) (256, r16 r)))) (hw : wp t = 6) (hrk : rk t = 0) (hc : ld t.1 = ld c) (hpc : W.pc t i ∈ mmaLs) (hn : W.rnd t i = n + 1)
      (hP : W.Posted t.1 n 5 r) (hr : 1 ≤ r ∧ r ≤ 192) (hfp : ∀ l, l ∈ b.fp ↔ AccOf k c n (r16 r) l) (hy : AccOf k c n (r16 r) (k.own (.cell c x y))) (hop : (∃ m, b.op = .write .weak m) ∨ (W.pc t i = 2223 → W.ρ t i 129441 ≠ 0) ∧ ∃ v, b.op = .read .weak (.feed .acc) v) : CU W c x y e
  | scal {t : Thread k} {i n r : Nat} {i0 : W.E} {b : Access Loc W.E .unit} (h : W.H.ev e = .unit i0 b) (h0 : W.H.ev i0 = .own t (t, i) 0 (.issue (.mma (192 * (n % 2)) (256, r16 r)))) (hw : wp t = 6) (hrk : rk t = 0) (hc : ld t.1 = ld c) (hpc : W.pc t i ∈ mmaLs) (hn : W.rnd t i = n + 1)
      (hP : W.Posted t.1 n 5 r) (hr : 1 ≤ r ∧ r ≤ 192) (hy : 384 ≤ y) (hin : (∃ a ∈ scA ++ scB (r16 r), x = a / 2 ^ 16 ∧ y = a % 2 ^ 16) ∧ ∀ l ∈ b.fp, ∃ c x y, l = k.own (.cell c x y)) (hop : ∃ v, b.op = .read .weak (.feed .tmem) v) : CU W c x y e
  | copy {t : Thread k} {i n r : Nat} {i0 q0 : W.E} (h : W.H.ev e = .unit i0 ⟨cpCells k c (x / 32) (cpCol (W.pc t i) r), .copy q0⟩) (h0 : W.H.ev i0 = .own t (t, i) 0 (.issue (.tcCp true))) (hw : wp t = 6) (hrk : rk t = 0) (hc : ld t.1 = ld c) (hpc : W.pc t i ∈ cpLs) (hn : W.rnd t i = n + 1)
      (hP : W.Posted t.1 n 5 r) (hr : 1 ≤ r ∧ r ≤ 192) (hy : cpCol (W.pc t i) r ≤ y ∧ y < cpCol (W.pc t i) r + 4) : CU W c x y e

theorem take_kinds : ∀ x ∈ takeL, (x.1 ∈ mmaLs ∨ (match (line x.1).2 with | .mma .. => false | _ => true) = true) ∧ (x.1 ∈ cpLs ∨ (match (line x.1).2 with | .tcCp .. => false | _ => true) = true) := by decide +kernel

namespace World
/-- The allocation's access of the cells is the grant of both blocks', from unit 0. -/
theorem cells_grant {j : Nat} {b : Access Loc Empty .thread} (he : W.H.ev e = .own t (t, i) j (.acc b)) (hpc : W.pc t i = 146) (hin : k.own (.cell c x y) ∈ b.fp) :
    ln t = 0 ∧ rk t = 0 ∧ j = 3 ∧ ∃ cs v, b = ⟨cs, .rmw .weak (.alloc 0 16) none v⟩ ∧ ∀ l, l ∈ cs ↔ CellOf k (ld t.1) l ∨ CellOf k (ld t.1 + 1) l := by
  obtain ⟨i', m, rc, h1, hr, hm⟩ := own_pos he
  cases h1
  obtain ⟨hl, ha, hn⟩ := at146 hr hpc
  obtain ⟨x', told, pick, rest, ok, h1, h2⟩ := alloc_rest W.set (W.nx hr) (valid_of_ev he (by simp) hr) hl ha hn
  rcases meet_stages h1 hm with h3 | ⟨h3, h4⟩
  · rw [env_meet] at h3; rw [h3] at hin; cases List.mem_singleton.1 hin
  obtain ⟨l2, -, k3⟩ := (meet_two h1).resolve_right fun h => by
    rw [h] at hm
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
    simp at hm
  obtain ⟨st, h5, h6⟩ := Option.bind_eq_some_iff.1 h4
  obtain ⟨z, rfl⟩ := h2.one h5
  have hz : z = b := by rcases m with _ | m <;> simp at h6; exact h6
  subst hz
  cases h2 with
  | lane v h0 =>
    have := List.mem_of_getElem? h5
    simp only [List.mem_singleton, List.cons.injEq, Ev.acc.injEq, and_true] at this
    subst this; rw [env_meet] at hin; cases List.mem_singleton.1 hin
  | odd v0 v1 v2 h0 hr1 =>
    exfalso
    have := List.mem_of_getElem? h5
    simp only [List.mem_cons, List.cons.injEq, Ev.acc.injEq, and_true, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl
    · cases List.mem_singleton.1 hin
    · obtain ⟨_, -, h⟩ := List.mem_map.1 hin; rw [sm_def] at h; cases h
    · cases List.mem_singleton.1 hin
    · rw [env_meet] at hin; cases List.mem_singleton.1 hin
    · rw [env_meet] at hin; cases List.mem_singleton.1 hin
  | even b v0 v2 v3 v4 v5 cs ms h0 hr0 hg hcs hall hms =>
    -- the grant of the word is there, and is of unit 0
    obtain ⟨q, hq⟩ : ∃ q, q = j - 2 := ⟨_, rfl⟩
    rw [← hq] at h5
    refine ⟨h0, hr0, ?_⟩
    match q, h5 with
    | 0, h5 => cases h5; cases List.mem_singleton.1 hin
    | 1, h5 =>
      cases h5
      obtain ⟨g, hg0⟩ := W.back he (i' := i) (k'' := 2) (j := 0) (z := .acc (grantA k (ld t.1) b v0)) (.inr ⟨rfl, by omega⟩) ((own_of hr).2 (by rw [k3]; rfl))
      obtain rfl := (grant_val hg0 hpc h0 hr0 rfl hg).1
      exact ⟨by omega, cs, v2, rfl, hall rfl⟩
    | 2, h5 => cases h5; cases List.mem_singleton.1 hin
    | 3, h5 => cases h5; cases List.mem_singleton.1 hin
    | 4, h5 => cases h5; obtain ⟨_, -, h⟩ := List.mem_map.1 hin; rw [sm_def] at h; cases h
    | q + 5, h5 =>
      exfalso
      have := List.mem_of_getElem? (show (ms ++ [[Ev.acc (lastA ((env k t).meet full (W.st t i).meets) v4)], [Ev.acc (allA ((env k t).meet full (W.st t i).meets) v5)]])[q]? = some [Ev.acc z] from h5)
      rw [env_meet] at this
      rcases hms with rfl | ⟨v, rfl⟩ <;> simp only [List.nil_append, List.cons_append, List.mem_cons, List.cons.injEq, Ev.acc.injEq, and_true, List.not_mem_nil, or_false] at this
      · rcases this with rfl | rfl <;> cases List.mem_singleton.1 hin
      · rcases this with rfl | rfl | rfl <;> cases List.mem_singleton.1 hin

/-- A line that names cells: the allocation, the free, a load, a product or a copy of scales. -/
theorem tm_line {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hp : W.Past t i) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1))) :
    AllIn (NoCell k) rc ∨ W.pc t i = 146 ∨ W.pc t i = 5771 ∨ (∀ st ∈ rc.own, ∀ b, Ev.acc b ∈ st → ∀ l ∈ b.fp, NoCell k l) ∧ (W.pc t i ∈ tcL ∨ W.pc t i ∈ mmaLs ∨ W.pc t i ∈ cpLs) := by
  have N := W.nx hr
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have hf := List.all_eq_true.1 Tc.lines _ (List.mem_range.2 N.lt)
  cases h1 : Tc.free (line (W.st t i).pc).2 with
  | true => exact .inl (nc_lies W.set h1 hv)
  | false =>
    right
    rw [h1, Bool.false_or] at hf
    cases h2 : [146, 5771].any (Nat.beq (W.st t i).pc) with
    | true =>
      obtain ⟨q, h3, h4⟩ := List.any_eq_true.1 h2
      rw [Nat.beq_eq] at h4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
      rcases h3 with h3 | h3
      · exact .inl (h4.trans h3)
      · exact .inr (.inl (h4.trans h3))
    | false =>
      rw [h2, Bool.false_or] at hf
      right; right
      have hall := List.all_eq_true.1 tm_all _ (List.mem_range.2 N.lt)
      have hrest := rest_no hi hp
      have split : takeL.any (fun x => Nat.beq x.1 (W.st t i).pc) = true → ∃ δ, (W.pc t i, δ) ∈ takeL := fun h => by
        obtain ⟨⟨p, δ⟩, h3, h4⟩ := List.any_eq_true.1 h
        rw [Nat.beq_eq] at h4; exact ⟨δ, (show p = W.pc t i from h4) ▸ h3⟩
      split at hf
      · rename_i hln
        rw [hln] at hall
        simp only [Bool.or_eq_true] at hall
        obtain ⟨δ, h5⟩ := split (hall.resolve_right (Bool.eq_false_iff.1 hrest))
        have h6 : W.pc t i ∈ mmaLs := (take_kinds _ h5).1.resolve_right (by simp only; rw [show line (W.pc t i) = _ from hln]; simp)
        refine ⟨fun st hst b hb => ?_, .inr (.inl h6)⟩
        obtain ⟨_, _, _, _, _, _, _, _, _, h7⟩ := N.rec_mma hln hv
        rw [h7, List.mem_singleton] at hst; subst hst
        obtain ⟨_, -, h8⟩ := List.mem_map.1 hb; cases h8
      · rename_i hln
        rw [hln] at hall
        simp only [Bool.or_eq_true] at hall
        obtain ⟨δ, h5⟩ := split (hall.resolve_right (Bool.eq_false_iff.1 hrest))
        have h6 : W.pc t i ∈ cpLs := (take_kinds _ h5).2.resolve_right (by simp only; rw [show line (W.pc t i) = _ from hln]; simp)
        refine ⟨fun st hst b hb => ?_, .inr (.inr h6)⟩
        obtain ⟨_, _, _, _, _, _, _, _, h7, -⟩ := N.rec_cp hln hv
        rw [h7, List.mem_singleton] at hst; subst hst
        obtain ⟨_, -, h8⟩ := List.mem_map.1 hb; cases h8
      · rename_i hln
        rw [hln] at hall
        obtain ⟨q, h3, h4⟩ := List.any_eq_true.1 hall
        rw [Nat.beq_eq] at h4
        refine ⟨fun st hst b hb => ?_, .inl ((show q = W.pc t i from h4.symm) ▸ h3)⟩
        obtain ⟨_, _, _, r1, -, -, h7, told, pick, so, ok, h8⟩ := N.rec_tcLd hln hv
        rw [h7] at hst
        rcases List.mem_cons.1 hst with rfl | hst
        · rw [List.mem_singleton] at hb; cases hb
        · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hst
          obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hb
          rcases meet_stages h8 (j := j) (n := m) (by rw [hj]; exact hm) with h9 | ⟨-, h9⟩
          · intro l hl; rw [h9, env_meet] at hl; rw [List.mem_singleton.1 hl]; intro _ _ _ h; cases h
          · simp at h9
      · cases hf

/-- **Who touches a cell.** -/
theorem cell_use (TN : Sums W) (hl : W.H.In e (k.own (.cell c x y))) (hi : ¬W.H.IsInit e) (hx : x < 128) (hy : y < 512) : CU W c x y e := by
  rcases mine hl with ⟨v, h⟩ | ⟨t, -, ⟨i, j, z, h, hz⟩ | ⟨i0, b, n, z, h, hb, h0⟩⟩
  · exact absurd ⟨_, _, h⟩ hi
  · obtain ⟨i', m, rc, h1, hr, hm⟩ := own_pos h
    cases h1
    have hv := valid_of_ev h (by rintro rfl; cases hz) hr
    cases z with
    | acc b =>
      obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hm
      have h1 := List.mem_of_getElem? h1
      have h2 := List.mem_of_getElem? h2
      rcases tm_line hr (past_of h) hv with ⟨-, h3⟩ | h3 | h3 | ⟨h3, -⟩
      · exact (h3 st h1 b h2 _ hz _ _ _ rfl).elim
      · obtain ⟨h4, h5, rfl, cs, v, rfl, h6⟩ := cells_grant h h3 hz
        have hc : ld t.1 = ld c := by
          rcases (h6 _).1 hz with ⟨_, -, _, -, h7⟩ | ⟨_, -, _, -, h7⟩ <;> cases h7 <;> unfold ld <;> omega
        exact .grant h h3 h4 h5 hc (by rw [← hc]; exact h6)
      · have hne : ∀ c w m n, b.fp ≠ [k.own (.meet c w m n)] := fun c w m n h => by have hz : _ ∈ b.fp := hz; rw [h] at hz; cases List.mem_singleton.1 hz
        rcases free_ev h h3 hne with ⟨v, rfl⟩ | ⟨h4, rfl, ⟨v, rfl⟩ | ⟨cs, v, rfl, h6⟩⟩
        · cases List.mem_singleton.1 hz
        · cases List.mem_singleton.1 hz
        · have hc : t.1.val = c := by obtain ⟨_, -, _, -, h7⟩ := (h6 _).1 hz; cases h7; rfl
          exact .free h h3 h4 hc (by rw [← hc]; exact h6)
      · exact (h3 st h1 b h2 _ hz _ _ _ rfl).elim
    | meet l' o ins =>
      exfalso
      obtain ⟨-, h2, -⟩ := meets_at hr ⟨j, m, hm⟩
      have h3 : k.own _ = l' := List.mem_singleton.1 hz
      rw [h2] at h3; cases h3
    | _ => cases hz
  · clear h0
    obtain ⟨t, i, u, j, rc, b0, x', hr, g1, g2, g3, hfp, -, hrm, hws, hrd, hwr⟩ := unit_pos h (.inl ⟨_, hb⟩)
    have hz1 := g2
    obtain ⟨un, hu1, hu2⟩ := Option.bind_eq_some_iff.1 g1
    have hu2 := List.mem_of_getElem? hu2
    have hin : k.own (.cell c x y) ∈ b0.fp := hfp ▸ hb
    have hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1)) := by
      rcases (W.nx hr).next with hv | hf
      · exact hv
      · rw [((W.nx hr).fails rfl hf).1] at hu1; simp at hu1
    have hp : W.Past t i := past_of hz1
    have hpc : W.pc t i ∈ tcL ∨ W.pc t i ∈ mmaLs ∨ W.pc t i ∈ cpLs := by
      rcases tm_line hr hp hv with ⟨h1, -⟩ | h1 | h1 | ⟨-, h1⟩
      · exact (h1 un (List.mem_of_getElem? hu1) b0 hu2 _ hin _ _ _ rfl).elim
      · rw [no_unit hr hv (.inl h1)] at hu1; simp at hu1
      · rw [no_unit hr hv (.inr h1)] at hu1; simp at hu1
      · exact h1
    rcases hpc with hpc | hpc | hpc
    · obtain ⟨a1, n, r, r1, ls, f, a2, a3, a4, a5, ⟨kd, a6, a7⟩, e0, a8⟩ := tmLoad_at TN hr hp hv hpc
      subst e0
      obtain rfl : u = 0 := by have := (List.getElem?_eq_some_iff.1 hu1).1; simpa using this
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hu1; subst hu1
      simp only [List.getElem?_cons_zero, Option.bind_some, Option.some.injEq] at g3; subst g3
      obtain ⟨⟨l, j⟩, b1, rfl⟩ := List.mem_map.1 hu2
      obtain rfl : k.own (.cell c x y) = l := List.mem_singleton.1 hin
      have b2 := a8 _ (List.fst_mem_of_mem_zipIdx b1)
      have b3 : t.1.val = c := by obtain ⟨_, -, _, -, h⟩ := b2; cases h; rfl
      subst b3
      obtain ⟨fp, op⟩ := b
      obtain rfl : fp = _ := hfp
      obtain rfl := (hrd _ _ _).1 rfl
      exact .load h hz1 rfl a1 hpc a2 a3 ⟨a4, a5⟩ a6 a7 b2
    · obtain ⟨a1, a2, n, r, U, a3, a4, a5, a6, -, e0, a7⟩ := prod_at TN hr hp hv hpc
      subst e0
      have hu : u < 2 := by have := (List.getElem?_eq_some_iff.1 hu1).1; simpa using this
      rw [List.getElem?_map, List.getElem?_range hu, Option.map_some, Option.some.injEq] at hu1; subst hu1
      simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, List.getElem?_range hu, Option.map_some, Option.some.injEq] at g3; subst g3
      rcases (a7 u hu).all b0 hu2 with b1 | ⟨A, v, rfl, b1⟩ | ⟨D, v, rfl, b1⟩ | ⟨b2, D, v, rfl, b1⟩
      · exact (b1 _ hin _ _ _ rfl).elim
      · obtain ⟨a, b2, b3⟩ := b1 _ hin
        have b3 := (Prod.mk.inj b3).2
        injection b3 with b3 b4 b5
        exact .scal h hz1 a1 a2 (by rw [b3]; unfold ld; omega) hpc a3 a4 ⟨a5, a6⟩ (by
          rw [b5]
          rcases List.mem_append.1 b2 with b2 | b2
          · have := (scA_at a b2).2; omega
          · exact (scB_at a (scB_sub (by unfold r16; omega) a b2)).2.1) ⟨⟨a, b2, b4, b5⟩, by rw [hfp]; exact fun l hl => by obtain ⟨_, -, h⟩ := b1 l hl; exact ⟨_, _, _, h⟩⟩ ⟨v, (hrd _ _ _).1 rfl⟩
      · have b3 := (b1 _).1 hin
        obtain ⟨x', c1, y', c2, c3⟩ := id b3
        have c3 := (Prod.mk.inj c3).2
        injection c3 with c3 c4 c5
        subst c3
        exact .prod h hz1 a1 a2 (by unfold ld; omega) hpc a3 a4 ⟨a5, a6⟩ (by rw [hfp]; exact b1) b3 (.inl ⟨v, (hwr _ _).1 rfl⟩)
      · have b3 := (b1 _).1 hin
        obtain ⟨x', c1, y', c2, c3⟩ := id b3
        have c3 := (Prod.mk.inj c3).2
        injection c3 with c3 c4 c5
        subst c3
        exact .prod h hz1 a1 a2 (by unfold ld; omega) hpc a3 a4 ⟨a5, a6⟩ (by rw [hfp]; exact b1) b3 (.inr ⟨b2, v, (hrd _ _ _).1 rfl⟩)
    · obtain ⟨a1, a2, n, r, w, q, tq, L, f, a3, a4, a5, a6, -, -, -, -, -, e0, a7⟩ := cp_at TN hr hp hv hpc
      subst e0
      have hu : u < 8 := by have := (List.getElem?_eq_some_iff.1 hu1).1; simpa using this
      rw [List.getElem?_map, List.getElem?_range hu, Option.map_some, Option.some.injEq] at hu1; subst hu1
      simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, List.getElem?_range hu, Option.map_some, Option.some.injEq] at g3; subst g3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu2
      rcases hu2 with rfl | rfl
      · exact (SrcOf.nc W.set (a7 u hu) _ hin _ _ _ rfl).elim
      · obtain ⟨x', c1, y', c2, c3⟩ := mem_cpCells.1 hin
        have c3 := (Prod.mk.inj c3).2
        injection c3 with c3 c4 c5
        obtain ⟨fp, op⟩ := b
        obtain rfl : fp = _ := hfp
        have hq : u % 4 = x / 32 := by omega
        rw [← c3, hq] at h
        cases op with
        | copy q0 => exact .copy h hz1 a1 a2 (by rw [c3]; unfold ld; omega) hpc a3 a4 ⟨a5, a6⟩ (by omega)
        | write s v => cases (hwr s v).2 rfl
        | read s o v => cases (hrd s o v).2 rfl
        | rmw s q w v => cases hrm _ _ _ _ rfl
        | _ => simp at hws
end World
end Lachesis.MegaMoeEightGpus
