import Kernels.MegaMoe.EpiO6

/-! # Whatever the epilogue loads or copies out has been stored in the same round -/

namespace Lachesis.MegaMoe.Epi
open Lachesis.MegaMoe Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t : Thread k}

theorem flatMapM_len {α β : Type} {f : α → Option (List β)} {c : Nat} : ∀ {xs : List α} {ys : List β}, xs.flatMapM f = some ys → (∀ a ∈ xs, ∀ z, f a = some z → z.length = c) → ys.length = xs.length * c
  | [], ys, h, _ => by simp at h; simp [h]
  | a :: xs, ys, h, hg => by
    rw [List.flatMapM_cons] at h
    replace h := bind_iff.1 h; obtain ⟨z, h1, h⟩ := h
    replace h := bind_iff.1 h; obtain ⟨zs, h2, h⟩ := h
    cases h
    rw [List.length_append, hg a (.head _) z h1, flatMapM_len h2 fun b hb => hg b (.tail _ hb), List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- A transposed store that is done has an event past its meeting. -/
theorem stm_there {i n : Nat} {a : Src Nat} {xs : List (Src Nat)} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hd : W.Done t i) (hf : rc.fails = false) (hl : line (W.pc t i) = (none, .stmatrix n true a xs)) (hn : n = 1 ∧ xs.length = 1 ∨ n = 2 ∧ xs.length = 4) : ∃ (e : W.E) (j : Nat) (y : Ev Loc), W.H.ev e = .own t (t, i) j y ∧ 2 ≤ j ∧ y ≠ .fail := by
  have hv := good_valid hr hf
  have N := W.nx hr
  have h2 : ∃ st, rc.own[2]? = some st ∧ Ev.fail ∉ st := by
    obtain ⟨told, pick, h⟩ := N.step_of hl hv
    simp only [Instr.step] at h
    replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
    replace h := bind_iff.1 h; obtain ⟨ys, -, h⟩ := h
    split at h
    · replace h := bind_iff.1 h; obtain ⟨v, -, h⟩ := h
      rcases meet_two (by fullmask) h with ⟨l2, h3⟩ | h3
      · refine ⟨_, by rw [h3]; rfl, fun h4 => ?_⟩
        obtain ⟨_, -, h5⟩ := List.mem_map.1 h4; cases h5
      · exfalso
        have : rc.fails = true := by unfold StepOut.fails; rw [h3]; rfl
        rw [hf] at this; cases this
    · replace h := bind_iff.1 h; obtain ⟨v, -, h⟩ := h
      obtain ⟨u, h3, -⟩ := meet_gives (by fullmask) h hf
      cases h3
  obtain ⟨v, told, pick, rest, so, ls, ws, -, -, h5, h6, h7⟩ := stm_own N hl hv h2
  have hls : ls.length = xs.length * (4 / n) := by
    unfold Env.matrixCells at h5
    have := flatMapM_len (c := 4 / n) h5 fun a _ z hz => by rw [mapM_len hz, List.length_range]
    rw [this, List.length_range]
  have h0 : 0 < xs.length * (4 / n) := by rcases hn with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h] <;> decide
  obtain ⟨z, hz⟩ : ∃ z, (ls.zip ws)[0]? = some z := ⟨_, List.getElem?_eq_getElem (by rw [List.length_zip]; omega)⟩
  have h8 : ∃ y, (rc.own[2]?).bind (·[0]?) = some (.acc y) := by
    rw [h7]
    refine ⟨⟨z.1, .write .weak z.2⟩, ?_⟩
    change ((ls.zip ws).map _)[0]? = _
    rw [List.getElem?_map, hz]; rfl
  obtain ⟨y, h8⟩ := h8
  obtain ⟨e, he⟩ := hd ((own_of hr).2 h8)
  exact ⟨e, 2, _, he, le_rfl, by simp⟩

/-- **A lane that stands at a barrier has stored in its round what is its own to store.** -/
theorem stored (TN : Totals W N) {u : Thread k} {iu p kd r n o : Nat} {a : Int} (hi : iu < (W.runs u).length) (hp : W.Past u iu) (hb : W.pc u iu ∈ wgLs) (hs : tab segT (W.pc u iu) = some a) (hx : (p, kd, r) ∈ useL) (hw : puts kd = true) (hsp : tab segT p = some a)
    (hpath : if two kd then within path2 (W.pc u iu) = true else within path1 (W.pc u iu) = true) (hc : comes kd (wp u) (ln u) = true) (hn : n < num kd) (h1 : plc kd r (wp u) (ln u) 0 n ≤ o) (h2 : o < plc kd r (wp u) (ln u) 0 n + wid kd) :
    ∃ (x : W.E) (j : Nat), j < iu ∧ Use W u.1 o x u j p kd r a ∧ tk W u j = tk W u iu := by
  obtain ⟨j, hj, hpc, hT⟩ := visited hi hp hb hs hx hw hsp hpath hc
  have hjl : j < (W.runs u).length := by omega
  have hr := List.getElem?_eq_getElem hjl
  have hd : W.Done u j := hp j hj
  have hpj : W.Past u j := hp.mono hj.le
  have hf : (W.runs u)[j].fails = false := fine_all TN hr hd
  have hv := good_valid hr hf
  obtain ⟨b, b1, -, -, -, -, -, -, -, -, b2, b3⟩ := seg_of hx
  have hk7 : kd < 7 := by
    have : ∀ kd < 8, puts kd = true → kd < 7 := by decide
    exact this _ b2 hw
  have hk3 : kd ≠ 3 := by rintro rfl; cases hw
  have he : kd = 5 ∨ kd = 6 → ∃ (e : W.E) (j' : Nat) (y : Ev Loc), W.H.ev e = .own u (u, j) j' y ∧ 2 ≤ j' ∧ y ≠ .fail := fun hk => by
    have h := List.all_eq_true.1 ops_ok _ hx
    unfold opOk at h
    rw [Bool.and_eq_true] at h
    obtain ⟨-, h⟩ := h
    dsimp only at h
    split at h <;> rename_i hkd hl <;> first
      | (exfalso; omega)
      | (rw [Bool.and_eq_true] at h
         exact stm_there hr hd hf ((congrArg line hpc).trans hl) (.inl ⟨rfl, Nat.eq_of_beq_eq_true h.1⟩))
      | (simp only [Bool.and_eq_true] at h
         exact stm_there hr hd hf ((congrArg line hpc).trans hl) (.inr ⟨rfl, Nat.eq_of_beq_eq_true h.1.1⟩))
      | cases h
  obtain ⟨x, x1, x2, S⟩ := use_stg TN hr hpj hv hx hpc (by omega) he
  obtain rfl := x2 hk3
  obtain ⟨e, y, g1, g2⟩ := S.there hd hn
  obtain ⟨hwp, -, -⟩ := comes_at hjl hpj hx hpc
  obtain ⟨g3, -⟩ := geo hk7 b3 hwp (ln_lt u) hc x1 (fun _ => rfl) hn h1 h2
  exact ⟨e, j, hj, ⟨hjl, hpj, rfl, hx, hpc, hwp, hsp, by unfold Exec.In; simp only [Exec.fp, g1]; exact mem_piece.2 ⟨rfl, h1, h2⟩, g3, fun _ => ⟨0, x1, fun _ => rfl, S, n, hn, h1, h2, y, g1, g2⟩, fun h => by omega⟩, hT⟩

theorem wg_paths : ∀ p ∈ wgLs, within path1 p = true ∨ within path2 p = true := by decide
theorem line_of {kd r : Nat} {a : Nat} (h : lineOf kd r a = true) : ∃ p, (p, kd, r) ∈ useL ∧ tab segT p = some (a : Int) := by
  obtain ⟨⟨p, kd', r'⟩, h1, h2⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at h2
  obtain ⟨⟨rfl, rfl⟩, h3⟩ := h2
  exact ⟨p, h1, h3⟩

namespace Use
variable {c o : Nat} {e : W.E} {i p kd r : Nat} {a : Int}

/-- **What a use reads has its store** in the same task, one barrier before. -/
theorem fed (TN : Totals W N) (U : Use W c o e t i p kd r a) (hw : puts kd = false) : ∃ (x : W.E) (u : Thread k) (j p' kd' r' : Nat), Use W c o x u j p' kd' r' (a - 1) ∧ puts kd' = true ∧ tk W u j = tk W t i := by
  obtain ⟨f1, f2, f3, f4, -, -, f7, f8, -⟩ := U.facts
  have ha := f7 hw
  have hk := U.kind.1
  -- who stores the byte
  have hreg : (two kd = true ∧ 17408 ≤ o ∧ o < 37888) ∨ (two kd = false ∧ ((17408 ≤ o ∧ o < 27808) ∨ (204288 ≤ o ∧ o < 205568))) := by
    by_cases h7 : kd = 7
    · subst h7
      exact .inr ⟨rfl, .inl (who_low (g := (wp t - 8) / 4) (by have := U.warp; omega) U.kind.2 (U.cp rfl).1).2.2⟩
    · have h := (U.tells (by omega)).2.2
      cases h8 : two kd <;> rw [h8] at h
      · exact .inr ⟨rfl, by simpa using h⟩
      · exact .inl ⟨rfl, by simpa using h⟩
  have hfill := filled_all hreg
  -- its line in this round
  obtain ⟨kd', r', w', l', n', hwho⟩ : ∃ kd' r' w' l' n', who (two kd) o = (kd', r', w', l', n') := ⟨_, _, _, _, _, rfl⟩
  have hline : lineOf kd' r' (a.toNat - 1) = true := by
    have hr' : r' < lns kd' := by
      unfold filled at hfill; rw [hwho] at hfill
      simp only [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at hfill
      exact hfill.1.1.1.1.1.1.1.1.2
    obtain ⟨L1, L2⟩ := lines_all
    have hcase : kd = 1 ∨ kd = 3 ∨ kd = 4 ∨ kd = 7 := by
      have : ∀ kd < 8, puts kd = false → kd = 1 ∨ kd = 3 ∨ kd = 4 ∨ kd = 7 := by decide
      exact this _ hk hw
    have even : a % 2 = 1 → a.toNat - 1 ∈ [0, 2, 4] := fun h => by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    have odd : a % 2 = 0 → a.toNat - 1 ∈ [1, 3, 5] := fun h => by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    rcases hcase with rfl | rfl | rfl | rfl
    · have h := ((U.tells (by decide)).2.1 hw).1
      rw [hwho] at h
      obtain rfl : kd' = 0 := h
      have := List.all_eq_true.1 (List.all_eq_true.1 L1 _ (even f4)) r' (List.mem_range.2 hr')
      rw [Bool.and_eq_true] at this; exact this.1
    · have h := ((U.tells (by decide)).2.1 hw).1
      rw [hwho] at h
      obtain rfl : kd' = 2 := h
      have := List.all_eq_true.1 (List.all_eq_true.1 L2 _ (odd f4)) r' (List.mem_range.2 hr')
      rw [Bool.and_eq_true] at this; exact this.1
    · have h := ((U.tells (by decide)).2.1 hw).1
      rw [hwho] at h
      obtain rfl : kd' = 6 := h
      have := List.all_eq_true.1 (List.all_eq_true.1 L1 _ (even f4)) r' (List.mem_range.2 hr')
      rw [Bool.and_eq_true] at this; exact this.2
    · obtain ⟨h, h', -⟩ := who_low (g := (wp t - 8) / 4) (by have := U.warp; omega) U.kind.2 (U.cp rfl).1
      have hwho' : who false o = (kd', r', w', l', n') := hwho
      rw [hwho'] at h h'
      obtain rfl : kd' = 5 := h
      have := List.all_eq_true.1 (List.all_eq_true.1 L2 _ (odd f4)) r' (List.mem_range.2 hr')
      rw [Bool.and_eq_true, Bool.or_eq_true] at this
      refine this.2.resolve_left fun h9 => ?_
      obtain ⟨g1, g2⟩ := f8 rfl
      have h'' : r' / 5 = r := h'
      have h10 : r' / 5 = (a.toNat - 1) / 2 % 2 := by rw [h'', g1]; omega
      rw [h10, Nat.beq_refl] at h9; cases h9
  unfold filled at hfill
  rw [hwho] at hfill
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, Nat.beq_eq] at hfill
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, g8⟩, g9⟩, g10⟩, g11⟩ := hfill
  have g10 : two kd' = two kd := by revert g10; cases two kd' <;> cases two kd <;> intro h <;> first | rfl | cases h
  obtain ⟨p', q1, q2⟩ := line_of hline
  have q3 : ((a.toNat - 1 : Nat) : Int) = a - 1 := by omega
  rw [q3] at q2
  obtain ⟨u, u1, u2, u3⟩ := thread W c w' l' (by rw [← U.cta]; exact W.set.cta t) g5 g6
  -- that lane has come to the barrier before
  obtain ⟨e0, j0, y0, he0⟩ : ∃ (e0 : W.E) (j0 : Nat) (y0 : Ev Loc), W.H.ev e0 = .own t (t, i) j0 y0 := by
    by_cases h7 : kd = 7
    · subst h7; obtain ⟨-, i0, _, _, h, -⟩ := U.cp rfl; exact ⟨i0, _, _, h⟩
    · obtain ⟨j, y, h, -⟩ := U.ordinary (by omega); exact ⟨e, j, y, h⟩
  have hhalf : (wp t - 8) / 4 = (wp u - 8) / 4 := by rw [← U.half, u2, g11]
  have hwu : 8 ≤ wp u ∧ wp u < 16 := by rw [u2]; exact ⟨g4, g5⟩
  obtain ⟨iu, l1, l2, l3, l4, l5, -⟩ := heard_in he0 (u1.trans U.cta.symm) hhalf U.warp hwu (by rw [U.pc]; exact U.seg) ha
  have hpath : if two kd' then within path2 (W.pc u iu) = true else within path1 (W.pc u iu) = true := by
    rw [g10]
    cases h8 : two kd <;> rw [h8] at f3
    · rcases wg_paths _ l3 with h9 | h9
      · simpa using h9
      · exact (one_way (u1.trans U.cta.symm) U.warp hwu U.lt l1 U.past l2 l5.symm (by rw [U.pc]; simpa using f3) h9).elim
    · rcases wg_paths _ l3 with h9 | h9
      · exact (one_way (U.cta.trans u1.symm) hwu U.warp l1 U.lt l2 U.past l5 h9 (by rw [U.pc]; simpa using f3)).elim
      · simpa using h9
  obtain ⟨x, j, x1, x2, x3⟩ := stored (o := o) (n := n') TN l1 l2 l3 l4 q1 g9 q2 hpath (by rw [u2, u3]; exact g8) g7 (by rw [u2, u3]; exact g1) (by rw [u2, u3]; exact g2)
  exact ⟨x, u, j, p', kd', r', u1 ▸ x2, g9, x3.trans l5⟩
end Use
end Lachesis.MegaMoe.Epi
