import Kernels.MegaMoe.Plain9
import Kernels.MegaMoe.Main

/-! # A run goes right, from its places -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call}

namespace World
variable {W : World k d C}

/-- An access of no place, a tile's part beyond its map's end, is one of data. -/
theorem empties (hF : W.H.Fed) {e : W.E} (hi : ¬W.H.IsInit e) (hm : W.H.IsMemOp e) (hfp : W.H.fp e = []) : W.H.Data e ∧ (W.H.Writes e → (W.H.wv e).owed = false) := by
  cases hev : W.H.ev e with
  | init l v => exact absurd ⟨_, _, hev⟩ hi
  | own t r j x =>
    exfalso
    obtain ⟨i, n, rc, rfl, hr, hx⟩ := own_pos hev
    cases x with
    | acc b =>
      obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hx
      refine (own_shape W.set (W.nx hr) (valid_of_ev hev (by simp) hr) (List.mem_of_getElem? h1) (List.mem_of_getElem? h2)).1 ?_
      simpa only [Exec.fp, hev, Ev.fp] using hfp
    | _ => simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, hev] at hm
  | unit i0 b =>
    obtain ⟨t, n, u, j, rc, b0, x, hr, h1, -, -, h4, -, h6, h7, h8, h9⟩ := unit_pos hev
    obtain ⟨hv, un, h10, h11⟩ := unit_valid hr h1
    have hb : b0.fp = [] := by rw [← h4]; simpa only [Exec.fp, hev] using hfp
    rcases unit_shape W.set (W.nx hr) hv (List.mem_of_getElem? h10) (List.mem_of_getElem? h11) with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, h, -⟩ | ⟨-, h, -⟩
    · have h := (h8 _ _ _).1 h
      obtain ⟨fp, op⟩ := b; simp only at h; subst h
      exact ⟨.unit_read hev, by simp [Exec.Writes, Exec.acc?, hev, Op.writes]⟩
    · have h := (h9 _ _).1 h
      obtain ⟨fp, op⟩ := b; simp only at h; subst h
      exact ⟨.unit_write hev, fun _ => by simp [Exec.wv, Exec.acc?, hev, Val.owed]⟩
    · obtain ⟨fp, op⟩ := b
      have hw : op.writes = true := by rw [show op.writes = b0.op.writes from h7, h]; rfl
      cases op with
      | copy q =>
        obtain ⟨b1, i1, o, v, g1, g2⟩ := copy_from hev
        obtain ⟨m, g3⟩ := hF.value W.ha (r := q) (by simp [Exec.Reads, Exec.acc?, g1, g2, Op.reads]) (by simp [Exec.obj, Exec.acc?, g1, g2, Op.obj])
        have g4 : W.H.wv e = W.H.rv q := by simp [Exec.wv, hev, Exec.acc?]
        exact ⟨.copy hev, fun _ => by rw [g4, g3]; rfl⟩
      | read => cases hw
      | write s m => have := (h9 s m).2 rfl; rw [h] at this; cases this
      | rmw s q w v => have := h6 s q w v rfl; rw [h] at this; cases this
    · exact absurd hb h

/-- **A barrier's update is at a word among the barriers.** -/
theorem update_at {a : W.E} (h : W.H.mbUpdate a) : ∃ c o, 205632 ≤ o ∧ o < 205936 ∧ W.H.In a (sm c o) := by
  have hu : ∃ u, W.H.upd? a = some u ∧ mbI u = true := by
    rcases h with ⟨_, _, h⟩ | h
    · exact ⟨_, h, rfl⟩
    · exact ⟨_, h, rfl⟩
  obtain ⟨u, hu, hmb⟩ := hu
  cases hev : W.H.ev a with
  | init l v => simp [Exec.upd?, Exec.acc?, hev] at hu
  | own t r j x =>
    obtain ⟨i, n, rc, rfl, hr, hx⟩ := own_pos hev
    cases x with
    | acc b =>
      obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hx
      have hS := (own_shape W.set (W.nx hr) (valid_of_ev hev (by simp) hr) (List.mem_of_getElem? h1) (List.mem_of_getElem? h2)).2
      obtain ⟨sm', w, v, hop⟩ : ∃ sm' w v, b.op = .rmw sm' u w v := by
        obtain ⟨fp, op⟩ := b
        cases op <;> simp [Exec.upd?, Exec.acc?, hev, Op.mapR] at hu ⊢
        exact hu
      obtain ⟨c, o, h3, h4, h5⟩ := named_at (List.getElem?_eq_some_iff.1 hr).1 (past_of hev) (hS _ _ _ _ hop hmb)
      exact ⟨c, o, h3, h4, by simpa only [Exec.In, Exec.fp, hev, Ev.fp] using h5⟩
    | _ => simp [Exec.upd?, Exec.acc?, hev] at hu
  | unit i0 b =>
    obtain ⟨t, n, u', j, rc, b0, x, hr, h1, hi0, -, h4, -, h6, h7, h8, h9⟩ := unit_pos hev
    obtain ⟨hv, un, h10, h11⟩ := unit_valid hr h1
    obtain ⟨sm', w, v, hop⟩ : ∃ sm' w v, b.op = .rmw sm' u w v := by
      obtain ⟨fp, op⟩ := b
      cases op <;> simp [Exec.upd?, Exec.acc?, hev] at hu ⊢
      exact hu
    have hop := h6 _ _ _ _ hop
    rcases unit_shape W.set (W.nx hr) hv (List.mem_of_getElem? h10) (List.mem_of_getElem? h11) with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, h, -⟩ | ⟨-, -, h⟩
    · rw [hop] at h; cases h
    · rw [hop] at h; cases h
    · rw [hop] at h; cases h
    · obtain ⟨c, o, h3, h4', h5⟩ := named_at (List.getElem?_eq_some_iff.1 hr).1 (past_of hi0) h
      exact ⟨c, o, h3, h4', by simp only [Exec.In, Exec.fp, hev]; rw [h4]; exact h5⟩

theorem no_cancels (e : W.E) (l : Loc) : ¬W.H.CancelIn e l := by
  rintro ⟨-, i, r, -, ha⟩
  unfold Exec.asyncOp at ha
  split at ha
  · next t q j c he =>
    cases ha
    obtain ⟨m, n, rc, rfl, hr, hx⟩ := own_pos he
    obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hx
    exact (valid_of_ev he (by simp) hr).noCancel (W.set.noCancel t) st (List.mem_of_getElem? h1) _ (List.mem_of_getElem? h2)
  · cases ha

/-- **Every place that anything touches is safe.** -/
theorem all_safe {N : Nat → Nat} (TN : Totals W N) (hx : (k.prog d).Executes W.runs W.H) (R : Rooms W) {e : W.E} {l : Loc} (hi : ¬W.H.IsInit e) (hl : W.H.In e l) : Safe W l := by
  classical
  by_cases hm : ∃ c w μ n, l = .meet c w μ n
  · obtain ⟨c, w, μ, n, rfl⟩ := hm; exact safe_meet W c w μ n
  by_cases hg : Good l
  · rcases hg with ⟨c, hc, o, ho, rfl⟩ | ⟨c, hc, x, h1, y, h2, rfl⟩ | ⟨c, hc, h2, rfl | rfl⟩ | ⟨a, x, rfl⟩
    · have ho : o < 205940 := ho
      by_cases h1 : o < 65536; · exact R.front c o (Nat.zero_le _) h1
      by_cases h2 : o < 114688; · exact R.tokens c o (by omega) h2
      by_cases h3 : o < 196608; · exact R.weights c o (by omega) h3
      by_cases h4 : o < 201728; · exact R.tokenScales c o (by omega) h4
      by_cases h5 : o < 204288; · exact R.weightScales c o (by omega) h5
      by_cases h6 : o < 205568; · exact R.largest c o (by omega) h6
      by_cases h7 : o < 205632; · exact R.slots c o (by omega) h7
      by_cases h8 : o < 205664; · exact R.pulls.1 c o (by omega) h8
      by_cases h9 : o < 205776; · exact R.stages.1 c o (by omega) h9
      by_cases h10 : o < 205904; · exact R.copies.1 c o (by omega) h10
      by_cases h11 : o < 205936; · exact R.tasks.1 c o (by omega) h11
      exact R.column c o (by omega) ho
    · exact R.cells c hc x h1 y h2
    · exact R.allocator c hc h2
    · exact R.hand c hc
    · rcases heap_event TN hl hi with ⟨o, ⟨r, h1, h2, h3⟩, h4⟩ | ⟨j, h1, h2⟩ | ⟨-, ⟨o, h1, h2, h3⟩ | ⟨y, h1, j, h2, h3⟩⟩
      · simp only [regs, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at h2 h3
        · exact R.grid _ _ h2 h3 h4
        · exact R.taken _ _ h2 h3 h4
        · exact R.last _ _ h2 h3 h4
        · exact R.counts _ _ h2 h3 h4
        · exact R.totals _ _ h2 h3 h4
        · exact R.ready _ _ h2 h3 h4
        · exact R.filled _ _ h2 h3 h4
        · exact R.idle _ _ h2 h3 h4
        · exact R.halves _ _ h2 h3 h4
        · exact R.stored _ _ h2 h3 h4
        · exact R.cleared _ _ h2 h3 h4
        · exact R.tables _ _ h2 h3 h4
        · exact R.owners _ _ h2 h3 h4
        · by_cases g1 : o < 235567872; · exact R.pool _ _ h2 g1 h4
          by_cases g2 : o < 246381312; · exact R.poolScales _ _ (by omega) g2 h4
          by_cases g3 : o < 246465792; · exact R.poolWeights _ _ (by omega) g3 h4
          by_cases g4 : o < 289719552; · exact R.middle _ _ (by omega) g4 h4
          by_cases g5 : o < 300532992; · exact R.middleScales _ _ (by omega) g5 h4
          exact R.results _ _ (by omega) h3 h4
      · rw [W.set.arr_loc .output h1] at h2; cases h2; exact R.output _ h1
      · exact safe_rows TN hx _ _ h1 h2 h3
      · rw [W.set.arr_loc y h2] at h3; cases h3; exact safe_host TN hx h1 h2
  obtain ⟨t, i, j, n, b, rc, -, hr, hv, -, hb, hlb, h⟩ := at_word hl hi hg fun c w μ n e => hm ⟨c, w, μ, n, e⟩
  obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hb
  have h1 := List.mem_of_getElem? h1
  have h2 := List.mem_of_getElem? h2
  rcases h with ⟨_, _, _, hln⟩ | hw
  · obtain ⟨_, _, _, _, -, h3, h7, -⟩ := (W.nx hr).rec_ld hln hv
    rw [h7, List.mem_singleton] at h1; subst h1
    obtain ⟨⟨fp, _⟩, h5, h8⟩ := List.mem_map.1 h2
    injection h8 with h8; subst h8
    obtain ⟨_, -, h9⟩ := mem_elems h3 (List.fst_mem_of_mem_zipIdx h5) hlb
    obtain ⟨q, -, -, h11⟩ := KLaunch.param_locate k W.set.dec.nonshared h9
    exact safe_par hx hl hi ⟨_, _, h11⟩
  · rcases (words_rec (W.nx hr) hv (g := (line (W.st t i).pc).1) rfl hw).2 st h1 b h2 with h3 | ⟨c, b', h3⟩ | ⟨c, m, h3⟩ | ⟨-, v, rfl⟩
    · rw [h3, List.mem_singleton] at hlb; exact absurd ⟨_, _, _, _, hlb⟩ hm
    · rw [h3, List.mem_singleton] at hlb; subst hlb; exact safe_bar W c b'
    · rw [h3, List.mem_singleton] at hlb; subst hlb; exact safe_round W c m
    · rw [List.mem_singleton] at hlb; subst hlb; exact safe_wg W TN hx _ _
end World

/-- **Where every part of memory is safe, nothing goes wrong in a run, and nothing is left open at its end.** -/
theorem whole {W : World k d C} {N : Nat → Nat} (TN : Totals W N) (hx : (k.prog d).Executes W.runs W.H) (R : Rooms W) :
    (¬W.H.Race ∧ W.H.Fed ∧ ¬W.H.Invalid ∧ ¬W.H.UnwaitedPhase) ∧ ((k.prog d).Complete W.runs → ¬W.H.OutsideLifetime ∧ ¬W.H.Leak) := by
  obtain ⟨h1, h2, h3, h4⟩ := hx.checked W.ha (k.init_owed d) no_cancels (fun hF _ hi hm hfp => empties hF hi hm hfp) fun hi _ hl => all_safe TN hx R hi hl
  refine ⟨⟨h1, h2, h3, ?_⟩, h4⟩
  rintro ⟨a, hmb, hpos, hn⟩
  obtain ⟨c, o, h5, h6, h7⟩ := update_at hmb
  suffices h : Waited W a from hn (h hpos)
  by_cases g1 : o < 205664; · exact R.pulls.2 c o a h5 g1 hmb h7
  by_cases g2 : o < 205776; · exact R.stages.2 c o a (by omega) g2 hmb h7
  by_cases g3 : o < 205904; · exact R.copies.2 c o a (by omega) g3 hmb h7
  exact R.tasks.2 c o a (by omega) h6 hmb h7

/-- **What was open of a run's rightness** (`Rest`), from its parts. -/
theorem Rest.of_rooms (told : ∀ W : World k d C, Totals W (rowsOf C (rows k))) (rooms : ∀ W : World k d C, (k.prog d).Executes W.runs W.H → Rooms W) (short : ∃ n, ∀ W : World k d C, (k.prog d).Executes W.runs W.H → ∀ t, (W.runs t).length ≤ n) (no_hang : ¬(k.prog d).Hangs) : Rest k d C where
  told := told
  short := short
  right W hx := (whole (told W) hx (rooms W hx)).1
  closed W hx := (whole (told W) hx (rooms W hx)).2
  no_hang := no_hang
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.whole
#print axioms Lachesis.MegaMoe.Rest.of_rooms
