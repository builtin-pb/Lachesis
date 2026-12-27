import Kernels.MegaMoe.LoadI
import Kernels.MegaMoe.LoadJ
import Kernels.MegaMoe.LoadK
import Kernels.MegaMoe.LoadT2
import Kernels.MegaMoe.LoadT3
import Kernels.MegaMoe.LoadT4
import Kernels.MegaMoe.LoadT5
import Kernels.MegaMoe.LoadT6
import Kernels.MegaMoe.OwnShut
import Kernels.MegaMoe.OwnShutT2
import Kernels.MegaMoe.Plain9

/-! # Who uses a byte of the stages

A loader's copy in some step writes it, or the matrix unit reads it in some step. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem off_all : ∀ p < len, offStage p = true := by
  intro p hp
  unfold len at hp
  have go : ∀ {a n : Nat}, ((List.range n).all fun j => offStage (a + j)) = true → a ≤ p → p < a + n → offStage p = true := fun {a n} h h1 h2 => by
    have := List.all_eq_true.1 h _ (List.mem_range.2 (show p - a < n by omega))
    rwa [Nat.add_sub_cancel' h1] at this
  rcases Nat.lt_or_ge p 1500 with h | h1
  · exact go offA (Nat.zero_le _) (by omega)
  rcases Nat.lt_or_ge p 1800 with h | h1
  · exact go offB0 h1 h
  rcases Nat.lt_or_ge p 2100 with h | h1
  · exact go offB1 h1 h
  rcases Nat.lt_or_ge p 2400 with h | h1
  · exact go offB2 h1 h
  rcases Nat.lt_or_ge p 2700 with h | h1
  · exact go offB3 h1 h
  rcases Nat.lt_or_ge p 3050 with h | h1
  · exact go offC0 h1 h
  rcases Nat.lt_or_ge p 3400 with h | h1
  · exact go offC1 h1 h
  rcases Nat.lt_or_ge p 3750 with h | h1
  · exact go offC2 h1 h
  rcases Nat.lt_or_ge p 3850 with h | h1
  · exact go offD0 h1 h
  rcases Nat.lt_or_ge p 3950 with h | h1
  · exact go offD1 h1 h
  rcases Nat.lt_or_ge p 4050 with h | h1
  · exact go offD2 h1 h
  rcases Nat.lt_or_ge p 4150 with h | h1
  · exact go offD3 h1 h
  rcases Nat.lt_or_ge p 4250 with h | h1
  · exact go offD4 h1 h
  rcases Nat.lt_or_ge p 4350 with h | h1
  · exact go offD5 h1 h
  rcases Nat.lt_or_ge p 4562 with h | h1
  · exact go offE0 h1 h
  rcases Nat.lt_or_ge p 4774 with h | h1
  · exact go offE1 h1 h
  rcases Nat.lt_or_ge p 4986 with h | h1
  · exact go offE2 h1 h
  rcases Nat.lt_or_ge p 5198 with h | h1
  · exact go offE3 h1 h
  rcases Nat.lt_or_ge p 5290 with h | h1
  · exact go offF0 h1 h
  rcases Nat.lt_or_ge p 5382 with h | h1
  · exact go offF1 h1 h
  rcases Nat.lt_or_ge p 5474 with h | h1
  · exact go offF2 h1 h
  rcases Nat.lt_or_ge p 5566 with h | h1
  · exact go offF3 h1 h
  rcases Nat.lt_or_ge p 5658 with h | h1
  · exact go offF4 h1 h
  rcases Nat.lt_or_ge p 5750 with h | h1
  · exact go offF5 h1 h
  rcases Nat.lt_or_ge p 5842 with h | h1
  · exact go offF6 h1 h
  exact go offF7 h1 (by omega)
/-- The lines at which the stages are filled; and those behind the last barrier. -/
def loadA : List Nat := loadLs.take 16
def loadB : List Nat := loadLs.drop 16
theorem loads_split : ∀ p ∈ loadLs, p ∈ loadA ∨ p ∈ loadB := by decide
theorem loadB_high : (loadB.all fun p => shutL (clearB 65536 204288) [] p) = true := by decide +kernel
theorem loadA_put : ∀ p ∈ loadA, (∃ j ∈ [3, 4, 5, 6], (p, j) ∈ putCp) ∨ within restL p = true := by decide
theorem dom5430 : domOk 5430 [(5431, 5872)] = true := by decide +kernel
theorem loadB_dom : ∀ p ∈ loadB, within [(5431, 5872)] p = true := by decide
theorem away_part {n v : Nat} (h : clearB 37888 204288 n v = true) : clearB 65536 204288 n v = true := by
  unfold clearB at h ⊢
  rw [Bool.and_eq_true] at h ⊢
  exact ⟨outside_sub h.1 (by decide) (by decide), h.2⟩

/-- A product reads no map of a tensor. -/
theorem mma_ops {e : Env Nat Loc} {ss : List (Lachesis.Side Loc)} {x : Mma} {h : Nat} {rs : List (List Loc × AsyncOperand)} (hr : e.mmaReads x ss h = some rs) : ∀ p ∈ rs, ∀ m, p.2 ≠ .map m := by
  unfold Env.mmaReads at hr
  simp only [Option.bind_eq_bind] at hr
  obtain ⟨cc, -, hr⟩ := Option.bind_eq_some_iff.1 hr
  intro p hp m
  split at hr
  all_goals
    obtain ⟨as, has, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨bs, hbs, hr⟩ := Option.bind_eq_some_iff.1 hr
    split at hr
  all_goals
    obtain ⟨cs, hcs, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨fs, hfs, hr⟩ : ∃ fs : List (List Loc × AsyncOperand), (∀ p ∈ fs, ∀ m, p.2 ≠ .map m) ∧ some (as :: bs ++ cs ++ fs) = some rs := by
      split at hr
      · exact ⟨[], by simp, by simpa using hr⟩
      · obtain ⟨fa, -, hr⟩ := Option.bind_eq_some_iff.1 hr
        obtain ⟨fb, -, hr⟩ := Option.bind_eq_some_iff.1 hr
        refine ⟨_, ?_, by simpa only [Option.pure_def, Option.bind_some] using hr⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false]
        rintro q (rfl | rfl) <;> simp
    simp only [Option.some.injEq] at hr
    subst hr
    rcases List.mem_append.1 hp with hp | hp
    swap
    · exact hfs p hp m
    rcases List.mem_cons.1 hp with rfl | hp
    · simp only [Option.map_eq_some_iff] at has
      obtain ⟨_, -, rfl⟩ := has; simp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨c', -, hpc⟩ := mapM_mem hbs p hp
      simp only [Option.map_eq_some_iff] at hpc
      obtain ⟨_, -, rfl⟩ := hpc; simp
    · first
      | (simp only [Option.map_eq_some_iff] at hcs
         obtain ⟨ds, -, rfl⟩ := hcs
         split at hp
         · cases hp
         · rw [List.mem_singleton.1 hp]; simp)
      | (cases hcs; cases hp)

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}
namespace World

/-- **Event `e` fills a stage** of block `c` in step `g`, with what is of kind `j`. -/
structure Fills (W : World k d C) (c j g : Nat) (e : W.E) (t : Thread k) (i : Nat) (i0 : W.E) (b : Access Loc W.E .unit) : Prop where
  issue : W.H.ev i0 = .own t (t, i) 0 (.issue .bulkMb)
  ev : W.H.ev e = .unit i0 b
  line : (W.pc t i, j) ∈ putCp
  cta : t.1.val = c
  step : stp W t i = g + 1
  op : (∃ q, b.op = .copy q) ∨ b.op = .write .weak 0
  fp : ∀ l ∈ b.fp, ∃ o, l = sm c o
/-- **Event `e` takes from a stage** of block `c` in step `g`. -/
structure Takes (W : World k d C) (c g : Nat) (e : W.E) (t : Thread k) (i δ : Nat) (i0 : W.E) (b : Access Loc W.E .unit) (a : AsyncOp) : Prop where
  issue : W.H.ev i0 = .own t (t, i) 0 (.issue a)
  kind : (∃ x y ws, a = .mma x y ws) ∨ ∃ x, a = .tcCp x
  ev : W.H.ev e = .unit i0 b
  line : (W.pc t i, δ) ∈ takeL
  who : wp t = 6 ∧ rk t = 0 ∧ ld t.1 = ld c
  step : stp W t i = g + 1
  op : ∃ o v, b.op = .read .weak (.feed o) v ∧ ∀ m, o ≠ .map m
  fp : ∀ l ∈ b.fp, ∃ o, l = sm c o

/-- What a record of a copy into a stage has for a place of the array. -/
theorem fill_of {N : Nat → Nat} (TN : Totals W N) {t : Thread k} {i j n o c : Nat} {e i0 : W.E} {y : Ev Loc} {b : Access Loc W.E .unit} (hx : (W.pc t i, j) ∈ putCp) (h0 : W.H.ev i0 = .own t (t, i) n y) (he : W.H.ev e = .unit i0 b) (hl : W.H.In e (sm c o)) (ho : o < 205568) :
    ∃ g, stOff j (g % 5) ≤ o ∧ o < stOff j (g % 5) + W.bytesOf c g j ∧ Fills W c j g e t i i0 b := by
  obtain ⟨t', i', u, m, rc, b0, x, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := unit_pos he
  rw [h0] at h3
  obtain ⟨rfl, -, rfl, rfl, rfl⟩ : t = t' ∧ t = t' ∧ i = i' ∧ n = 0 ∧ y = x := by simpa [and_assoc] using h3
  have hp := past_of h0
  obtain ⟨hi, hr⟩ := List.getElem?_eq_some_iff.1 h1
  subst hr
  obtain ⟨g, hg⟩ := in_step (List.mem_append_left _ (List.mem_append_left _ (puts_full _ hx).1)) ((by decide : ∀ x ∈ putCp, 24 ≤ x.1) _ hx) hi hp rfl
  obtain ⟨ls, ld', lf, u0, u1, k1, k2, k3, -⟩ := put_rec TN hx hi hp (valid_ev TN h0) hg
  have hfp : W.H.fp e = b0.fp := by simp only [Exec.fp, he, h5]
  have hlb : sm c o ∈ b0.fp := by rw [← hfp]; exact hl
  rw [k1] at h2 h4
  have hy : y = .issue .bulkMb ∧ u = 0 := by
    match u, h4 with
    | 0, h4 => simp at h4; exact ⟨h4.symm, rfl⟩
    | u + 1, h4 => simp at h4
  obtain ⟨rfl, rfl⟩ := hy
  have hb : b0 ∈ [⟨ls, .read .weak (.feed .src) u0⟩, ⟨ld', .copy 0⟩, Access.signal (mb t.1 (205664 + 8 * (g % 5))) (.mb 0 (-(W.bytesOf t.1 g j : Int))) u1] ++ (if lf.isEmpty then [] else [(⟨lf, .write .weak 0⟩ : Access Loc Nat .unit)]) := by
    simp only [List.getElem?_cons_zero, Option.bind_some] at h2; exact List.mem_of_getElem? h2
  have fin : ∀ {l0 : List Loc}, b0.fp = l0 → (∀ l ∈ l0, l ∈ ld' ∨ l ∈ lf) → ((∃ q, b.op = .copy q) ∨ b.op = .write .weak 0) → ∃ g, stOff j (g % 5) ≤ o ∧ o < stOff j (g % 5) + W.bytesOf c g j ∧ Fills W c j g e t i i0 b := fun h1 h2 h3 => by
    obtain ⟨o', q1, q2, q3⟩ := (k3 _).1 (h2 _ (h1 ▸ hlb))
    obtain ⟨rfl, rfl⟩ := sm_inj q1
    refine ⟨g, q2, q3, h0, he, hx, rfl, hg, h3, fun l hl => ?_⟩
    rw [h5, h1] at hl
    obtain ⟨o', q4, -⟩ := (k3 _).1 (h2 l hl); exact ⟨o', q4⟩
  rcases List.mem_append.1 hb with hb | hb
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exfalso
      obtain ⟨v, hv⟩ := k2 _ hlb
      obtain ⟨_, _, _, _, _, h⟩ := allocLoc_byte hv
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
theorem take_issue {t : Thread k} {i δ u : Nat} {rc : Rec} {x : Ev Loc} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1))) (hx : (W.pc t i, δ) ∈ takeL) (h : (rc.own[0]?).bind (·[u]?) = some x) : ∃ a : AsyncOp, ((∃ x y ws, a = .mma x y ws) ∨ ∃ x, a = .tcCp x) ∧ x = .issue a := by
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

/-- And what it reads is no map. -/
theorem take_op {t : Thread k} {i δ : Nat} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1))) (hx : (W.pc t i, δ) ∈ takeL) {un : List (Access Loc Nat .unit)} (h1 : un ∈ rc.unit) {fp : List Loc} {s : Strength Rd} {m : Nat} {v : Val} (h2 : ⟨fp, .read s (.feed (.map m)) v⟩ ∈ un) : False := by
  have hk := List.all_eq_true.1 takes_ok _ hx
  unfold takeOk at hk
  rw [Bool.and_eq_true] at hk
  have hk := hk.2
  split at hk
  · rename_i hln
    obtain ⟨_, _, _, _, -, -, -, -, -, -, g⟩ := (W.nx hr).rec_cp hln hv
    obtain ⟨_, -, _, -, _, _, _, rfl, -⟩ := g un h1
    simp at h2
  · rename_i hln
    obtain ⟨_, ss, rs, _, _, _, -, -, h, rfl⟩ := (W.nx hr).rec_mma hln hv
    obtain ⟨h0, h3, rfl⟩ := List.mem_map.1 h1
    obtain ⟨h4, -⟩ := h h0 (List.mem_range.1 h3)
    rcases List.mem_append.1 h2 with h2 | h2
    · obtain ⟨⟨⟨fp', op⟩, j⟩, h5, h6⟩ := List.mem_map.1 h2
      simp only [Access.mk.injEq, Op.read.injEq, Use.feed.injEq] at h6
      exact mma_ops h4 _ (List.fst_mem_of_mem_zipIdx h5) m h6.2.2.1
    · split at h2 <;> simp at h2
  · cases hk

/-- What the matrix unit has for a place of the array. -/
theorem take_of {N : Nat → Nat} (TN : Totals W N) {e i0 : W.E} {b : Access Loc W.E .unit} (he : W.H.ev e = .unit i0 b) (hw : b.op.writes = false) {c o : Nat} (hl : W.H.In e (sm c o)) (h1 : 37888 ≤ o) :
    ∃ j ∈ [3, 4, 5, 6], ∃ t i δ g a, stOff j (g % 5) ≤ o ∧ o < stOff j (g % 5) + W.bytesOf t.1 g j ∧ Posted W t.1 (g / 16) 5 (W.ρ t i 16708) ∧ Takes W c g e t i δ i0 b a := by
  obtain ⟨t, i, u, m, rc, b0, x, g1, g2, g3, g4, g5, g6, g7, g8, g9, -⟩ := unit_pos he
  obtain ⟨un, h10, h11⟩ := Option.bind_eq_some_iff.1 g2
  have hp := past_of g3
  obtain ⟨hi, hr⟩ := List.getElem?_eq_some_iff.1 g1
  subst hr
  have hv := valid_ev TN g3
  have hfp : W.H.fp e = b0.fp := by simp only [Exec.fp, he, g5]
  have hlb : sm c o ∈ b0.fp := by rw [← hfp]; exact hl
  rw [g8] at hw
  have h10' := List.mem_of_getElem? h10
  have h11' := List.mem_of_getElem? h11
  obtain ⟨δ, hx⟩ := read_line TN g1 hp hv h10' h11' hw hlb h1
  obtain ⟨⟨r1, r2, r3⟩, r4, j, r5, r6, r7⟩ := take_at TN g1 hp hv hx h10' h11' hw hlb
  obtain ⟨g, s1, s2, s3, s4⟩ := take_step TN hx hi hp r2 r1
  rw [s2] at r6 r7
  obtain ⟨a, ha, hx'⟩ : ∃ a, ((∃ x y ws, a = .mma x y ws) ∨ ∃ x, a = .tcCp x) ∧ x = .issue a := take_issue g1 hv hx g4
  subst hx'
  refine ⟨j, r5, t, i, δ, g, a, r6, ?_, s3, g3, ha, he, hx, ⟨r2, r1, r3⟩, s1, ?_, fun l hl => ?_⟩
  · unfold bytesOf; split at r7
    · rw [ite_eq_left ‹_›, ← s4]; exact r7
    · rw [ite_eq_right ‹_›]; exact r7
  · rcases unit_shape W.set (W.nx g1) hv h10' h11' with ⟨o1, v, h⟩ | ⟨n, h⟩ | ⟨c', _, _, _, h, -⟩ | ⟨⟨u', v, h⟩, -⟩
    · refine ⟨o1, v, (g9 _ _ _).1 h, ?_⟩
      rintro m rfl
      rcases b0 with ⟨fp0, op0⟩
      simp only at h; subst h
      exact take_op g1 hv hx h10' h11'
    · rw [h] at hw; cases hw
    · rw [h] at hw; cases hw
    · rw [h] at hw; cases hw
  · rw [g5] at hl; exact r4 l hl

/-- **Whatever uses a byte of the stages** fills it or takes it, in a step whose stage it is; but for the bytes below 65,536, which are used again after the block's last barrier. -/
theorem stage_use {N : Nat → Nat} (TN : Totals W N) {e : W.E} {c o : Nat} (hl : W.H.In e (sm c o)) (hi : ¬W.H.IsInit e) (hm : W.H.IsMemOp e) (h1 : 37888 ≤ o) (h2 : o < 204288) (hold : o < 65536 → Old W e) :
    ∃ j ∈ [3, 4, 5, 6], (∃ t i i0 b g, stOff j (g % 5) ≤ o ∧ o < stOff j (g % 5) + W.bytesOf c g j ∧ Fills W c j g e t i i0 b) ∨
      ∃ t i δ g i0 b a, stOff j (g % 5) ≤ o ∧ o < stOff j (g % 5) + W.bytesOf t.1 g j ∧ Posted W t.1 (g / 16) 5 (W.ρ t i 16708) ∧ Takes W c g e t i δ i0 b a := by
  have rd : ∀ {i0 : W.E} {b : Access Loc W.E .unit}, W.H.ev e = .unit i0 b → b.op.writes = false → ∃ j ∈ [3, 4, 5, 6], (∃ t i i0 b g, stOff j (g % 5) ≤ o ∧ o < stOff j (g % 5) + W.bytesOf c g j ∧ Fills W c j g e t i i0 b) ∨
      ∃ t i δ g i0 b a, stOff j (g % 5) ≤ o ∧ o < stOff j (g % 5) + W.bytesOf t.1 g j ∧ Posted W t.1 (g / 16) 5 (W.ρ t i 16708) ∧ Takes W c g e t i δ i0 b a := fun he hw => by
    obtain ⟨j, hj, t, i, δ, g, a, h⟩ := take_of TN he hw hl h1
    exact ⟨j, hj, .inr ⟨t, i, δ, g, _, _, a, h⟩⟩
  have wr : ∀ {t : Thread k} {i n : Nat} {e0 : W.E} {y : Ev Loc}, i < (W.runs t).length → W.Past t i → W.pc t i ∈ loadA → W.H.ev e0 = .own t (t, i) n y → (e0 = e ∨ W.H.issueOf e = some e0) → ∃ j ∈ [3, 4, 5, 6], (∃ t i i0 b g, stOff j (g % 5) ≤ o ∧ o < stOff j (g % 5) + W.bytesOf c g j ∧ Fills W c j g e t i i0 b) ∨
      ∃ t i δ g i0 b a, stOff j (g % 5) ≤ o ∧ o < stOff j (g % 5) + W.bytesOf t.1 g j ∧ Posted W t.1 (g / 16) 5 (W.ρ t i 16708) ∧ Takes W c g e t i δ i0 b a := fun {t i n e0 y} hil hp hA h0 hroot => by
    rcases loadA_put _ hA with ⟨j, hj, hx⟩ | h
    swap
    · rw [rest_no hil hp] at h; cases h
    refine ⟨j, hj, .inl ?_⟩
    rcases hroot with rfl | hroot
    · exfalso
      obtain ⟨g, hg⟩ := in_step (List.mem_append_left _ (List.mem_append_left _ (puts_full _ hx).1)) ((by decide : ∀ x ∈ putCp, 24 ≤ x.1) _ hx) hil hp rfl
      obtain ⟨ls, ld', lf, u0, u1, k1, -⟩ := put_rec TN hx hil hp (valid_ev TN h0) hg
      obtain ⟨i', n', rc, e1, hr, hn⟩ := own_pos h0
      cases e1
      rw [List.getElem?_eq_getElem hil] at hr
      rw [← Option.some.inj hr, k1] at hn
      obtain ⟨st, h3, h4⟩ := Option.bind_eq_some_iff.1 hn
      rw [List.mem_singleton.1 (List.mem_of_getElem? h3)] at h4
      rw [List.mem_singleton.1 (List.mem_of_getElem? h4)] at h0
      simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, h0] at hm
    · obtain ⟨b, hb⟩ := issue_unit hroot
      obtain ⟨g, h3, h4, h5⟩ := fill_of TN hx h0 hb hl (by omega)
      exact ⟨t, i, e0, b, g, h3, h4, h5⟩
  by_cases h65 : o < 65536
  · rcases shut TN (lo := 37888) (hi := 204288) (Ls := loadLs) (fun p hp => (shutL_iff.1 (off_all p hp)).imp_right fun h => ⟨_, fun _ _ h => h, h⟩) (by decide) (by decide) hl hi hm h1 h2 with ⟨t, i, hil, hp, hL, e0, n, y, h0, hroot⟩ | ⟨i0, b, he, hw⟩
    swap
    · exact rd he hw
    rcases loads_split _ hL with hA | hB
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
      have := (W.way t').dom dom5430 hil.le (loadB_dom _ hB) ((W.way t').pc_lt hil)
      omega
  · rcases shut TN (lo := 65536) (hi := 204288) (Ls := loadA) (fun p hp => by
      rcases shutL_iff.1 (off_all p hp) with h | h
      · rcases loads_split p h with h | h
        · exact .inl h
        · exact .inr ⟨_, fun _ _ h => h, List.all_eq_true.1 loadB_high p h⟩
      · exact .inr ⟨_, fun _ _ h => away_part h, h⟩) (by decide) (by decide) hl hi hm (by omega) h2 with ⟨t, i, hil, hp, hA, e0, n, y, h0, hroot⟩ | ⟨i0, b, he, hw⟩
    · exact wr hil hp hA h0 hroot
    · exact rd he hw
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.stage_use
