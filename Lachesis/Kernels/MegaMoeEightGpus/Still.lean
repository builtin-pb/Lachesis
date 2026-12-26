import Kernels.MegaMoeEightGpus.Spec
import Kernels.MegaMoeEightGpus.Keep

/-! # Nothing writes the parameters; and where an access comes from -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {ρ : Valuation} {s s' : State} {r : Rec} {t : Thread k}

/-- The lines that may reach a parameter only read, or start copies or products, which reach none. -/
def nearPar : Instr Nat → Bool
  | .ld .. | .spin .. | .waitLoop .. | .commit .. | .mma .. | .tcCp .. => true
  | _ => false
theorem kinds : ((List.range len).all fun p => farPar (line p).2 || nearPar (line p).2 && (line p).1.isNone) = true := by decide +kernel

theorem side_np (h : Setup k C) {ss : List (Lachesis.Side Loc)} (hs : (env k t).sides = some ss) : ∀ c ∈ ss, ∀ l l', c.tm l = some l' → ¬Par k l → ¬Par k l' := by
  have W := blind_within h t
  exact sides_nm (ev := blind (env k t)) W hs

/-- No access that writes is at a parameter. -/
theorem par_kept (h : Setup k C) (N : Nx (env k t) ρ s r s') (hv : Valid (env k t) s r s') {fp : List Loc} (hh : Holds r fp true) {l : Loc} (hl : l ∈ fp) : ¬Par k l := by
  have hw := List.all_eq_true.1 kinds s.pc (List.mem_range.2 N.lt)
  rw [Bool.or_eq_true] at hw
  rcases hw with hw | hw
  · obtain ⟨h1, h2⟩ := blind_foot h hv fun g i hc => by rw [N.fetch] at hc; rw [show line s.pc = (g, i) from Option.some.inj hc] at hw; exact hw
    rcases hh with ⟨st, h3, b, h4, rfl, -⟩ | ⟨u, h3, b, h4, rfl, -⟩
    · exact h2 st h3 b h4 l hl
    · exact h1 u h3 b h4 l hl
  · generalize hln : line s.pc = ln at hw; obtain ⟨g, i⟩ := ln
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hw
    obtain ⟨hw, rfl⟩ := hw
    cases i <;> first | (cases hw; done) | skip
    case ld sem sp n ds a =>
      exfalso
      obtain ⟨v, ls, u, pk, -, -, rfl, -⟩ := N.rec_ld hln hv
      rcases hh with ⟨st, h2, b, h3, rfl, hw3⟩ | ⟨_, h2, -⟩
      · rw [List.mem_singleton.1 h2] at h3
        obtain ⟨_, -, h6⟩ := List.mem_map.1 h3
        injection h6 with h6; subst h6
        have := hw3.2 rfl; cases this
      · cases h2
    case waitLoop o0 sc x a ph q body p0 pos hint =>
      obtain ⟨v, ls, vq, u0, u1, -, -, -, rfl⟩ := N.rec_wait hln hv
      exfalso
      rcases hh with ⟨st, h2, b, h3, rfl, hw3⟩ | ⟨_, h2, -⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        have := hw3.2 rfl
        rcases h2 with rfl | rfl <;> (injection List.mem_singleton.1 h3 with h3; subst h3; cases this)
      · cases h2
    case spin sem sp n x a body p pos =>
      exfalso
      obtain ⟨told, pick, h1⟩ := N.step_of hln hv
      simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨v, -, ls, h1, _, -, _, -, rfl, -⟩ := h1
      rcases hh with ⟨st, h2, b, h3, rfl, hw3⟩ | ⟨_, h2, -⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        have := hw3.2 rfl
        rcases h2 with rfl | rfl <;> (injection List.mem_singleton.1 h3 with h3; subst h3; cases this)
      · cases h2
    case commit a m =>
      have hm : m.isSome := by
        have := List.all_eq_true.1 wr_forms s.pc (List.mem_range.2 N.lt)
        rw [hln] at this; cases m <;> [cases this; rfl]
      obtain ⟨m, rfl⟩ := Option.isSome_iff_exists.1 hm
      obtain ⟨v, vm, us, -, -, h1, h2⟩ := N.rec_commit hln hv
      rcases hh with ⟨st, h3, b, h4, rfl, -⟩ | ⟨un, h3, b, h4, rfl, -⟩
      · rw [h2] at h3; rw [List.mem_singleton.1 h3] at h4
        obtain ⟨_, -, h5⟩ := List.mem_map.1 h4; cases h5
      · obtain ⟨⟨⟨dw, ad⟩, u⟩, h5, h6⟩ := mapM_mem h1 _ h3
        have hdw : dw = .cluster := by
          have := List.fst_mem_of_mem_zipIdx h5
          simp only [Env.dests, List.mem_map] at this
          obtain ⟨_, -, h⟩ := this; cases h; rfl
        subst hdw
        replace h6 := bind_iff.1 h6
        obtain ⟨a1, -, h6⟩ := h6
        replace h6 := bind_iff.1 h6
        obtain ⟨l1, h7, h6⟩ := h6
        cases h6
        rw [List.mem_singleton.1 h4] at hl
        obtain ⟨j, -, h8⟩ := mem_bytes h7 hl
        exact win_np h (by decide) h8
    case mma kd a o a1 aT b i ms sc en =>
      obtain ⟨x, ss, rs, ds, v, u, -, h2, h3, rfl⟩ := N.rec_mma hln hv
      rcases hh with ⟨st, h4, b, h5, rfl, -⟩ | ⟨un, h4, b, h5, rfl, hw3⟩
      · rw [List.mem_singleton.1 h4] at h5
        obtain ⟨_, -, h6⟩ := List.mem_map.1 h5; cases h6
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h4
        rw [List.mem_range] at hj
        obtain ⟨-, c, h6, h7⟩ := h3 j hj
        have hbw := hw3.2 rfl
        rcases List.mem_append.1 h5 with h5 | h5
        · obtain ⟨_, -, rfl⟩ := List.mem_map.1 h5; cases hbw
        · split at h5
          · cases h5
          · obtain rfl := List.mem_singleton.1 h5
            obtain ⟨⟨r1, n1⟩, -, h8⟩ := mapM_mem h7 l hl
            replace h8 := bind_iff.1 h8
            obtain ⟨l1, h9, h8⟩ := h8
            exact side_np h h2 c (List.mem_of_getElem? h6) _ _ h8 (win_np h (by decide) h9)
    case tcCp sh a o q =>
      obtain ⟨v, w, dc, ss, -, -, -, h2, h3, -, h4⟩ := N.rec_cp hln hv
      rcases hh with ⟨st, h5, b, h6, rfl, -⟩ | ⟨un, h5, b, h6, rfl, hw3⟩
      · rw [h3] at h5; rw [List.mem_singleton.1 h5] at h6
        obtain ⟨_, -, h6⟩ := List.mem_map.1 h6; cases h6
      · obtain ⟨c, hc, q, -, ls, cs, u, rfl, -, xs, h7, h8⟩ := h4 un h5
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h6
        rcases h6 with rfl | rfl
        · have := hw3.2 rfl; cases this
        · obtain ⟨l0, h9, h10⟩ := mapM_mem h8 l hl
          obtain ⟨_, -, h11⟩ := mapM_mem h7 l0 h9
          exact side_np h h2 c hc _ _ h10 (win_np h (by decide) h11)

variable {W : World k C}
namespace World

/-- **Where an access of the launch's comes from**: a record that a step of its thread made, which holds it. The place is one that the launch alone names. -/
theorem source {e : W.E} {l : Front.Loc} (hl : W.H.In e (k.own l)) (hn : ∀ i b, l ≠ .heap i b := by intro _ _ h; cases h) (hi : ¬W.H.IsInit e) {w : Bool} (hw : W.H.Writes e ↔ w = true) (hm : W.H.IsMemOp e) :
    ∃ (t : Thread k) (i : Nat) (rc : Rec) (fp : List Loc), (W.runs t)[i]? = some rc ∧ Valid (env k t) (W.st t i) rc (W.st t (i + 1)) ∧ Holds rc fp w ∧ k.own l ∈ fp ∧ W.Past t i ∧ ∃ e0 j y, W.H.ev e0 = .own t (t, i) j y ∧ (e0 = e ∨ W.H.issueOf e = some e0) := by
  rcases mine hl hn with ⟨v, h⟩ | ⟨t, -, ⟨i, j, x, hev, hlx⟩ | ⟨i0, b, n0, x0, hev, hlb, h0⟩⟩
  · exact absurd ⟨_, _, h⟩ hi
  · obtain ⟨i', n, rc, h1, hr, hx⟩ := own_pos hev
    cases h1
    cases x with
    | acc b =>
      refine ⟨t, i, rc, b.fp, hr, valid_of_ev hev (by simp) hr, .inl ?_, hlx, past_of hev, e, j, _, hev, .inl rfl⟩
      obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hx
      refine ⟨st, List.mem_of_getElem? h1, b, List.mem_of_getElem? h2, rfl, ?_⟩
      rw [← hw]
      simp only [Exec.Writes, Exec.acc?, hev]
      cases b with | mk fp op => cases op <;> simp [Op.writes, Op.mapR]
    | _ => simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, hev] at hm
  · obtain ⟨t, n, u, j, rc, b0, x, hr, h1, h2, h3, h4, h5, h6, h7, -⟩ := unit_pos hev (.inl ⟨_, hlb⟩)
    have hv : Valid (env k t) (W.st t n) rc (W.st t (n + 1)) := by
      obtain ⟨un, h8, h9⟩ := Option.bind_eq_some_iff.1 h1
      have N := W.nx hr
      rcases N.next with hv | hf
      · exact hv
      · rw [(N.fails rfl hf).1] at h8; simp at h8
    refine ⟨t, n, rc, b.fp, hr, hv, .inr ?_, hlb, past_of h2, i0, 0, x, h2, .inr (by simp [Exec.issueOf, hev])⟩
    obtain ⟨un, h8, h9⟩ := Option.bind_eq_some_iff.1 h1
    refine ⟨un, List.mem_of_getElem? h8, b0, List.mem_of_getElem? h9, h4.symm, ?_⟩
    rw [← h7, ← hw]
    simp only [Exec.Writes, Exec.acc?, hev]
    simp

/-- A parameter's bytes keep what the host put there. -/
theorem par_init {w e : W.E} {n : String} {j : Nat} (h : W.H.rf w (k.own (.byte n none j)) e) : W.H.IsInit w := by
  by_contra hi
  obtain ⟨hw, -, hl, -⟩ := W.ha.wf.rf_wf _ _ _ h
  obtain ⟨t, i, rc, fp, hr, hv, hh, hlf, -⟩ := source hl (hi := hi) (w := true) (hw := by simp [hw]) (hm := .inr hw)
  exact par_kept W.set (W.nx hr) hv hh hlf ⟨_, _, rfl⟩
end World
end Lachesis.MegaMoeEightGpus
