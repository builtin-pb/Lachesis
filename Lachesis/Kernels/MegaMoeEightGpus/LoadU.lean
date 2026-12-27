import Kernels.MegaMoeEightGpus.LoadG2
import Kernels.MegaMoeEightGpus.LoadJ
import Kernels.MegaMoeEightGpus.LoadT5
import Kernels.MegaMoeEightGpus.OwnShut
import Kernels.MegaMoeEightGpus.StageC

/-! # Who uses a byte of the stages

A loader's copy in some step writes it, or the matrix unit reads it in some step. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem last_high : (lastUse.all fun p => shutL (clearB 114688 228352) [] p) = true := by decide +kernel
theorem loads_put : ∀ p ∈ loadLs, (∃ j ∈ [3, 4, 5, 6], (p, j) ∈ putCp) ∨ within restL p = true := by decide
theorem dom5803 : domOk 5803 [(5804, 6482)] = true := by decide +kernel
theorem last_dom : ∀ p ∈ lastUse, within [(5804, 6482)] p = true := by decide
theorem away_part {n v : Nat} (h : clearL n v = true) : clearB 114688 228352 n v = true := by
  unfold clearL clearB at h
  unfold clearB
  rw [Bool.and_eq_true] at h ⊢
  exact ⟨outside_sub h.1 (by decide) (by decide), h.2⟩
theorem puts_act : ∀ x ∈ putCp, x ∈ fullL ++ emptyL ++ [(2364, 0)] ∧ 24 ≤ x.1 := by decide

variable {k : Job} {C : Calls} {W : World k C}
namespace World

/-- **Event `e` fills a stage** of block `c` in step `g`, with what is of kind `j`. -/
structure Fills (W : World k C) (c j g : Nat) (e : W.E) (t : Thread k) (i : Nat) (i0 : W.E) (b : Access Loc W.E .unit) : Prop where
  issue : W.H.ev i0 = .own t (t, i) 0 (.issue .bulkMb)
  ev : W.H.ev e = .unit i0 b
  line : (W.pc t i, j) ∈ putCp
  cta : t.1.val = c
  step : stp W t i = g + 1
  op : (∃ q, b.op = .copy q) ∨ b.op = .write .weak 0
  fp : ∀ l ∈ b.fp, ∃ o, l = sm k c o
/-- **Event `e` takes from a stage** of block `c` in step `g`. -/
structure Takes (W : World k C) (c g : Nat) (e : W.E) (t : Thread k) (i δ : Nat) (i0 : W.E) (b : Access Loc W.E .unit) (a : AsyncOp) : Prop where
  issue : W.H.ev i0 = .own t (t, i) 0 (.issue a)
  kind : (∃ x y ws, a = .mma x y ws) ∨ ∃ x, a = .tcCp x
  ev : W.H.ev e = .unit i0 b
  line : (W.pc t i, δ) ∈ takeL
  who : wp t = 6 ∧ rk t = 0 ∧ ld t.1 = ld c
  step : stp W t i = g + 1
  op : ∃ o v, b.op = .read .weak (.feed o) v ∧ ∀ m, o ≠ .map m
  fp : ∀ l ∈ b.fp, ∃ o, l = sm k c o

/-- What a record of a copy into a stage has for a place of the array. -/
theorem fill_of (TN : Sums W) (TA : ToldAll W) {t : Thread k} {i j n o c : Nat} {e i0 : W.E} {y : Ev Loc} {b : Access Loc W.E .unit} (hx : (W.pc t i, j) ∈ putCp) (h0 : W.H.ev i0 = .own t (t, i) n y) (he : W.H.ev e = .unit i0 b) (hl : W.H.In e (sm k c o)) (ho : o < 229376) :
    ∃ g, W.InStage c g j o ∧ Fills W c j g e t i i0 b := by
  obtain ⟨t', i', u, m, rc, b0, x, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := unit_pos he (.inr ⟨t, _, _, _, h0⟩)
  rw [h0] at h3
  obtain ⟨rfl, -, rfl, rfl, rfl⟩ : t = t' ∧ t = t' ∧ i = i' ∧ n = 0 ∧ y = x := by simpa [and_assoc] using h3
  have hp := past_of h0
  have hi := (List.getElem?_eq_some_iff.1 h1).1
  have hv := valid_ev TA h0
  rw [(List.getElem?_eq_some_iff.1 h1).2] at hv
  obtain ⟨-, -, _, g, -, hg, -⟩ := act_round (puts_act _ hx).1 hi hp rfl
  obtain ⟨ls, ld', lf, u0, u1, k1, k2, k3, -⟩ := put_rec TN hx hi hp h1 hv hg
  have hlb : sm k c o ∈ b0.fp := by rw [← h5]; exact (in_unit he).1 hl
  rw [k1] at h2 h4
  have hy : y = .issue .bulkMb ∧ u = 0 := by
    match u, h4 with
    | 0, h4 => simp at h4; exact ⟨h4.symm, rfl⟩
    | u + 1, h4 => simp at h4
  obtain ⟨rfl, rfl⟩ := hy
  have hb : b0 ∈ [⟨ls, .read .weak (.feed .src) u0⟩, ⟨ld', .copy 0⟩, Access.signal (mb k t.1 (229472 + 8 * (g % 6))) (.mb 0 (-(W.bytesOf t.1 g j : Int))) u1] ++ (if lf.isEmpty then [] else [(⟨lf, .write .weak 0⟩ : Access Loc Nat .unit)]) := by
    simp only [List.getElem?_cons_zero, Option.bind_some] at h2; exact List.mem_of_getElem? h2
  have fin : ∀ {l0 : List Loc}, b0.fp = l0 → (∀ l ∈ l0, l ∈ ld' ∨ l ∈ lf) → ((∃ q, b.op = .copy q) ∨ b.op = .write .weak 0) → ∃ g, W.InStage c g j o ∧ Fills W c j g e t i i0 b := fun h1 h2 h3 => by
    obtain ⟨o', q1, q2⟩ := (k3 _).1 (h2 _ (h1 ▸ hlb))
    obtain ⟨rfl, rfl⟩ := sm_inj q1
    refine ⟨g, q2, h0, he, hx, rfl, hg, h3, fun l hl => ?_⟩
    rw [h5, h1] at hl
    obtain ⟨o', q4, -⟩ := (k3 _).1 (h2 l hl); exact ⟨o', q4⟩
  rcases List.mem_append.1 hb with hb | hb
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exfalso
      obtain ⟨v, l', hv, h⟩ := k2 _ hlb
      obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte hv
      rw [sm_def] at h; cases h
    · refine fin rfl (fun _ h => .inl h) (.inl ?_)
      have hwr : b.op.writes = true := h8
      rcases b with ⟨fp', op⟩
      cases op with
      | copy q => exact ⟨q, rfl⟩
      | read => cases hwr
      | write s v => cases (h10 s v).2 rfl
      | rmw s q w v => cases h7 s q w v rfl
    · exfalso
      have := (mem_mb.1 hlb).2; omega
  · split at hb
    · cases hb
    · rw [List.mem_singleton] at hb; subst hb
      exact fin rfl (fun _ h => .inr h) (.inr ((h10 _ _).1 rfl))

/-- What a line of the matrix unit's starts. -/
theorem take_issue {t : Thread k} {i δ u : Nat} {rc : Rec} {x : Ev Loc} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1))) (hx : (W.pc t i, δ) ∈ takeL) (h : (rc.own[0]?).bind (·[u]?) = some x) : ∃ a : AsyncOp, ((∃ x y ws, a = .mma x y ws) ∨ ∃ x, a = .tcCp x) ∧ x = .issue a := by
  have hk := List.all_eq_true.1 takes_ok _ hx
  unfold takeOk at hk
  rw [Bool.and_eq_true] at hk
  have hk := hk.2
  obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  have h1 := List.mem_of_getElem? h1
  have h2 := List.mem_of_getElem? h2
  split at hk
  · rename_i hln
    obtain ⟨_, _, _, _, -, -, -, -, g, -, -⟩ := (W.nx hr).rec_cp hln hv
    rw [g] at h1; rw [List.mem_singleton.1 h1] at h2
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 h2; exact ⟨_, .inr ⟨_, rfl⟩, rfl⟩
  · rename_i hln
    obtain ⟨_, _, _, _, _, _, -, -, -, rfl⟩ := (W.nx hr).rec_mma hln hv
    rw [List.mem_singleton.1 h1] at h2
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 h2; exact ⟨_, .inl ⟨_, _, _, rfl⟩, rfl⟩
  · cases hk

/-- What the matrix unit has for a place of the array. -/
theorem take_of (TN : Sums W) (TA : ToldAll W) {e i0 : W.E} {b : Access Loc W.E .unit} (he : W.H.ev e = .unit i0 b) (hw : b.op.writes = false) {c o : Nat} (hl : W.H.In e (sm k c o)) (h1 : 47104 ≤ o) :
    ∃ j, (3 ≤ j ∧ j ≤ 6) ∧ ∃ t i δ g a, W.InStage t.1 g j o ∧ Takes W c g e t i δ i0 b a := by
  obtain ⟨t, i, u, m, rc, b0, x, g1, g2, g3, g4, g5, g6, g7, g8, g9, -⟩ := unit_pos he (.inl ⟨_, by have := (in_unit he).1 hl; rwa [sm_def] at this⟩)
  obtain ⟨un, h10, h11⟩ := Option.bind_eq_some_iff.1 g2
  have hp := past_of g3
  have hi := (List.getElem?_eq_some_iff.1 g1).1
  have hv := valid_ev TA g3
  rw [(List.getElem?_eq_some_iff.1 g1).2] at hv
  have hlb : sm k c o ∈ b0.fp := by rw [← g5]; exact (in_unit he).1 hl
  rw [g8] at hw
  have h10' := List.mem_of_getElem? h10
  have h11' := List.mem_of_getElem? h11
  obtain ⟨δ, hx⟩ := read_line TA g1 hp hv h10' h11' hw hlb h1
  obtain ⟨r1, r2, ⟨o1, v, r3, r3'⟩, g, j, r4, r5, r6⟩ := take_at TN g1 hp hv hx h10' h11' hw hlb
  obtain ⟨a, ha, rfl⟩ : ∃ a, ((∃ x y ws, a = .mma x y ws) ∨ ∃ x, a = .tcCp x) ∧ x = .issue a := take_issue g1 hv hx g4
  exact ⟨j, r5, t, i, δ, g, a, r6, g3, ha, he, hx, r1, r4, ⟨o1, v, (g9 _ _ _).1 r3, r3'⟩, fun l hl => r2 l (g5 ▸ hl)⟩

/-- A use of a byte of the stages: a fill or a take of a step whose stage it is in. -/
def UseL (W : World k C) (c o : Nat) (e : W.E) : Prop := ∃ j, (3 ≤ j ∧ j ≤ 6) ∧ ((∃ t i i0 b g, W.InStage c g j o ∧ Fills W c j g e t i i0 b) ∨ ∃ t i δ g i0 b a, W.InStage t.1 g j o ∧ Takes W c g e t i δ i0 b a)

/-- **Whatever uses a byte of the stages** fills it or takes it, in a step whose stage it is; but for the bytes below 114,688, which are used again after the block's last barrier but one. -/
theorem stage_use (TN : Sums W) (TA : ToldAll W) {e : W.E} {c o : Nat} (hl : W.H.In e (sm k c o)) (hi : ¬W.H.IsInit e) (hm : W.H.IsMemOp e) (h1 : 47104 ≤ o) (h2 : o < 228352) (hold : o < 114688 → Old W e) : UseL W c o e := by
  have rd : ∀ {i0 : W.E} {b : Access Loc W.E .unit}, W.H.ev e = .unit i0 b → b.op.writes = false → UseL W c o e := fun he hw => by
    obtain ⟨j, hj, t, i, δ, g, a, h⟩ := take_of TN TA he hw hl h1
    exact ⟨j, hj, .inr ⟨t, i, δ, g, _, _, a, h⟩⟩
  have wr : ∀ {t : Thread k} {i n : Nat} {e0 : W.E} {y : Ev Loc}, i < (W.runs t).length → W.Past t i → W.pc t i ∈ loadLs → W.H.ev e0 = .own t (t, i) n y → (e0 = e ∨ W.H.issueOf e = some e0) → UseL W c o e := fun {t i n e0 y} hil hp hA h0 hroot => by
    rcases loads_put _ hA with ⟨j, hj, hx⟩ | h
    swap
    · rw [rest_no hil hp] at h; cases h
    refine ⟨j, (puts_full _ hx).2, .inl ?_⟩
    rcases hroot with rfl | hroot
    · exfalso
      obtain ⟨-, -, _, g, -, hg, -⟩ := act_round (puts_act _ hx).1 hil hp rfl
      obtain ⟨ls, ld', lf, u0, u1, k1, -⟩ := put_rec TN hx hil hp (List.getElem?_eq_getElem hil) (valid_ev TA h0) hg
      obtain ⟨i', n', rc, e1, hr, hn⟩ := own_pos h0
      cases e1
      rw [List.getElem?_eq_getElem hil] at hr
      rw [← Option.some.inj hr, k1] at hn
      obtain ⟨st, h3, h4⟩ := Option.bind_eq_some_iff.1 hn
      rw [List.mem_singleton.1 (List.mem_of_getElem? h3)] at h4
      rw [List.mem_singleton.1 (List.mem_of_getElem? h4)] at h0
      simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, h0] at hm
    · obtain ⟨b, hb⟩ := issue_unit hroot
      obtain ⟨g, h3, h5⟩ := fill_of TN TA hx h0 hb hl (by omega)
      exact ⟨t, i, e0, b, g, h3, h5⟩
  by_cases h65 : o < 114688
  · rcases shut TA (lo := 47104) (hi := 228352) (Ls := loadLs ++ lastUse) (fun p hp => (shutL_iff.1 (off_all hp)).imp_right fun h => ⟨_, fun _ _ h => h, h⟩) (by decide) (by decide) hl hi hm h1 h2 with ⟨t, i, hil, hp, hL, e0, n, y, h0, hroot⟩ | ⟨i0, b, he, hw⟩
    swap
    · exact rd he hw
    rcases List.mem_append.1 hL with hA | hB
    · exact wr hil hp hA h0 hroot
    · exfalso
      obtain ⟨t', i', ⟨e1, n', y', h3, h4⟩, h5⟩ := hold h65
      have e01 : e1 = e0 := by
        rcases h4 with rfl | h4 <;> rcases hroot with rfl | h6
        · rfl
        · obtain ⟨b, hb⟩ := issue_unit h6; rw [h3] at hb; cases hb
        · obtain ⟨b, hb⟩ := issue_unit h4; rw [h0] at hb; cases hb
        · rw [h4] at h6; exact Option.some.inj h6
      subst e01
      rw [h3] at h0
      obtain ⟨rfl, -, rfl, -⟩ : t' = t ∧ t' = t ∧ i' = i ∧ n' = n ∧ y' = y := by simpa [and_assoc] using h0
      have := (W.way t').dom dom5803 hil.le (last_dom _ hB) ((by decide : ∀ p ∈ lastUse, p < tlen) _ hB)
      omega
  · rcases shut TA (lo := 114688) (hi := 228352) (Ls := loadLs) (fun p hp => by
      rcases shutL_iff.1 (off_all hp) with h | h
      · rcases List.mem_append.1 h with h | h
        · exact .inl h
        · exact .inr ⟨_, fun _ _ h => h, List.all_eq_true.1 last_high p h⟩
      · exact .inr ⟨_, fun _ _ h => away_part h, h⟩) (by decide) (by decide) hl hi hm (by omega) h2 with ⟨t, i, hil, hp, hA, e0, n, y, h0, hroot⟩ | ⟨i0, b, he, hw⟩
    · exact wr hil hp hA h0 hroot
    · exact rd he hw
end World
end Lachesis.MegaMoeEightGpus
