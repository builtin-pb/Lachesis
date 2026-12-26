import Kernels.MegaMoe.Short4
import Kernels.MegaMoe.Farewell

/-! # The poll's turns -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- Two accesses of one word in the device's scope are atomic with each other. -/
theorem atomic_gpu {a b : W.E} {t t' : Thread k} {r r' : Thread k × Nat} {j j' : Nat} {fp : List Loc} {x y : Op Empty .thread} (ha : W.H.ev a = .own t r j (.acc ⟨fp, x⟩)) (hb : W.H.ev b = .own t' r' j' (.acc ⟨fp, y⟩)) (hx : x.scope? = some .gpu) (hy : y.scope? = some .gpu) : W.H.AtomicWith a b :=
  .inl (.of_acc ha hb (.inr ⟨by simp [ScopeIncludes, scope?, acc?, ha, hx], by simp [ScopeIncludes, scope?, acc?, hb, hy]⟩) (by rintro v rfl; cases hx) (by rintro v rfl; cases hy))

theorem atom_wv {e : W.E} {t : Thread k} {r : Thread k × Nat} {j x n : Nat} {fp : List Loc} {sm : Strength (Rd × Wr)} (h : W.H.ev e = .own t r j (.acc ⟨fp, .rmw sm (.atom (.alu (.xor 64)) [x] 8) none (.num n)⟩)) : W.H.Writes e ∧ ∃ m < 2 ^ 64, W.H.wv e = .num m :=
  ⟨by simp [Exec.Writes, Exec.acc?, h, Op.writes, Op.mapR], _, Nat.mod_lt _ (by decide), by simp [Exec.wv, Exec.acc?, h, Op.mapR]; rfl⟩

namespace World
/-- Write `w` is the mark that a thread makes on block `b`'s word in its record `m`. -/
def MarkAt (W : World k d C) (b : Nat) (w : W.E) (u : Thread k) (m : Nat) : Prop := W.pc u m = 4918 ∧ ∃ x n, W.H.ev w = .own u (u, m) 0 (.acc ⟨W.marks b, .rmw (.strong (.relaxed, .release) .gpu) (.atom (.alu (.xor 64)) [x] 8) none (.num n)⟩)
/-- Read `e` is the poll of block `b`'s word in record `i`, and gives `n`. -/
def PollAt (W : World k d C) (b : Nat) (e : W.E) (t : Thread k) (i n : Nat) : Prop := W.pc t i = 1483 ∧ ∃ c, W.H.ev e = .own t (t, i) 1 (.acc ⟨W.marks b, .read (.strong .acquire .gpu) (.wait c) (.num n)⟩)

theorem loader_before {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 1483) : Fore W t i := by
  have hw := la_warp hi hp (by omega)
  have T := W.way t
  have := T.pot la_fore hi.le (T.pc_lt hi) (a := 0) (by rw [show (W.st t i).pc = 1483 from hpc]; decide)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
  have h0 : ∀ m ≤ i, cntL (barLs 9) (W.st t) m = 0 := fun m => by
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have n1 : (W.st t m).pc ∉ barLs 9 := fun h => by
        have key : ∀ K, (W.st t m).pc = K → 0 < cnt (W.st t) K i := fun K hK => by
          have h1 := T.cnt_mono (K := K) hm; have h2 : cnt (W.st t) K (m + 1) = cnt (W.st t) K m + 1 := by simp only [cnt]; rw [ite_eq_left hK]
          omega
        simp only [barLs, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h <;> have := key _ h <;> omega
      simp only [cntL, n1, ite_false]; exact ih (by omega)
  unfold Fore
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  exact ⟨h0 i le_rfl, by rw [hpc]; decide⟩

theorem mark_in {b : Nat} {w : W.E} {u : Thread k} {m : Nat} (h : W.MarkAt b w u m) (l : Loc) : W.H.In w l ↔ l ∈ W.marks b := by
  obtain ⟨-, x, n, h⟩ := h
  unfold Exec.In; rw [(atom_facts h).1]
theorem poll_in {b n : Nat} {e : W.E} {t : Thread k} {i : Nat} (h : W.PollAt b e t i n) (l : Loc) : W.H.In e l ↔ l ∈ W.marks b := by
  obtain ⟨-, x, h⟩ := h
  unfold Exec.In; rw [(read_facts h).1]

/-- **Whose write a poll reads**: the host's zero, or one mark's. -/
theorem poll_src {b n i : Nat} {e : W.E} {t : Thread k} (hb : b < 88) (h : W.PollAt b e t i n) :
    (n % 2 ^ 64 = 0 ∧ ∀ w l, W.H.rf w l e → W.H.IsInit w) ∨ ∃ w u m, W.MarkAt b w u m ∧ ¬W.H.IsInit w ∧ ∀ l, W.H.In e l → W.H.rf w l e := by
  have hin := poll_in h
  obtain ⟨hpc, c, h1⟩ := h
  obtain ⟨i', _, rc, g, hrc, -⟩ := own_pos h1
  cases g
  have hi := (List.getElem?_eq_some_iff.1 hrc).1
  have hp := past_of h1
  obtain ⟨f1, f2, f3⟩ := read_facts h1
  have src : ∀ {w l}, W.H.rf w l e → W.H.IsInit w ∨ ∃ u m, W.MarkAt b w u m := fun {w l} hrf => by
    obtain ⟨hw, -, hl, hl'⟩ := W.ha.wf.rf_wf _ _ _ hrf
    by_cases hiw : W.H.IsInit w
    · exact .inl hiw
    right
    obtain ⟨j2, k1, k2⟩ := marks_mem hb ((hin l).1 hl')
    obtain ⟨u, m, j', x, rc, g1, g2, g3, g4, g5, g6 | ⟨y, g6, g7, g8, g9⟩ | ⟨-, g6, -⟩⟩ := writer hl hiw hw k2 (by omega)
    · obtain ⟨st, k3, k4⟩ := g5
      obtain ⟨sm, k5⟩ := zero_write W g2 g3 g6.1 k3 k4
      rcases x with ⟨fp, op⟩
      simp only at k5; subst k5
      have c2 : W.H.tcgen05 w = false := by simp [Exec.tcgen05, g1]
      have p2 : W.H.proxy w = .generic := proxy_own g1 (by simp)
      exact (W.ha.not_cause_rf hrf (W.ha.base_cause (grid_cross h1 g1 (loader_before hi hp hpc) g6.2 (by simp [Exec.tcgen05, h1]) c2) (proxy_own h1 (by simp)) p2)).elim
    · have hy := (by decide : ∀ x ∈ putL, x.2.2 ≤ 8426240 ∨ 8426944 ≤ x.2.1 ∨ x.1 = 4918) y g6
      have hpu : W.pc u m = 4918 := by omega
      obtain ⟨rfl, b', x', n', z, q1, -, q2⟩ := mark_ev g1 (by simp) hpu
      have : l ∈ W.marks b' := (mark_in ⟨hpu, x', n', q2⟩ l).1 hl
      obtain ⟨j3, k3, k4⟩ := marks_mem q1 this
      have := KLaunch.allocLoc_inj k2 k4
      obtain rfl : b' = b := by omega
      exact ⟨u, m, hpu, x', n', q2⟩
    · omega
  rcases one_source W.ha f2 (fun {w l} hrf => (src hrf).imp_right fun ⟨u, m, g⟩ => ⟨by obtain ⟨-, x, n', g⟩ := g; exact atomic_gpu h1 g rfl rfl, fun l' hl' => (mark_in g l').2 ((hin l').1 hl')⟩) with h0 | ⟨w, hwi, hw⟩
  · refine .inl ⟨Nat.le_zero.1 (byte_le (w := 8) (b := 0) (Nat.mod_lt _ (by decide)) fun i0 hi0 => .inl ?_), h0⟩
    obtain ⟨-, h64, -⟩ := buf_room W
    obtain ⟨e0, l, hrf, hal, g1 | ⟨t', j2, j', x, rc, g1, -⟩⟩ := byte_from W f1 f2 f3 (by omega) (by omega) hi0
    · have hz := KLaunch.Holds.init W.set.admits (W.set.host.words.2 (8426240 + 8 * b + i0) (by omega) (by omega)) (j := 0) (l := l) (by decide) (by
        rw [show inBuffer k (8426240 + 8 * b + i0) + 0 = bufA k + 8426240 + 8 * b + i0 by unfold inBuffer; change bufA k + _ + 0 = _; omega]; exact hal)
      have := g1.2 _ hz
      rw [show (2 : Nat) ^ 64 = 256 ^ 8 by norm_num]
      interval_cases i0 <;> omega
    · exact (not_init_own g1 (h0 _ _ hrf)).elim
  · obtain ⟨l0, hl0⟩ : ∃ l0, l0 ∈ W.marks b := by
      obtain ⟨l0, k3, -⟩ := (gl_at W (v := bufA k + 8426240 + 8 * b) (w := 8) (by omega) (by omega)).2 0 (by decide)
      exact ⟨l0, List.mem_of_getElem? k3⟩
    obtain ⟨u, m, g⟩ := (src (hw l0 ((hin l0).2 hl0))).resolve_left hwi
    exact .inr ⟨w, u, m, g, hwi, hw⟩

/-- A poll that reads one mark reads what the mark wrote. -/
theorem poll_value {b n i m m' : Nat} {e w : W.E} {t u : Thread k} (hb : b < 88) (h : W.PollAt b e t i n) (hw : W.MarkAt b w u m) (hall : ∀ l, W.H.In e l → W.H.rf w l e) (hm : W.H.wv w = .num m') (h64 : m' < 2 ^ 64) : n = m' := by
  obtain ⟨-, c, h1⟩ := h
  obtain ⟨-, x, n', g⟩ := hw
  obtain ⟨f1, f2, f3⟩ := read_facts h1
  have hrv : W.H.rv e = W.H.wv w := W.ha.rv_eq f2 hall ((atom_facts g).1.trans f1.symm) (.inr ⟨_, 8, hm, fun l hl => ?_, ?_⟩)
  · rw [f3, hm] at hrv; exact Val.num.inj hrv
  · rw [f1] at hl
    obtain ⟨j, -, h5⟩ := marks_mem hb hl
    obtain ⟨_, _, _, _, _, _, _, hsp, -⟩ := id W.he
    obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte h5
    rw [hsp]; rfl
  · have := (gl_at W (v := bufA k + 8426240 + 8 * b) (w := 8) (by omega) (by omega)).1
    rw [f1, show (W.marks b).length = 8 from this]; exact h64

/-- **A later poll of a thread reads no older write.** -/
theorem no_back {b n n' i i' m : Nat} {e e' w w0 : W.E} {t u : Thread k} {l l' : Loc} (h : W.PollAt b e t i n) (h' : W.PollAt b e' t i' n') (hii : i < i') (hw : W.MarkAt b w u m) (h1 : W.H.rf w l e) (h2 : W.H.rf w0 l' e') (hco : W.H.co w0 w) : False := by
  have hin := poll_in h'
  have hin' := mark_in hw
  obtain ⟨hpc', c', e2⟩ := h'
  obtain ⟨-, c, e1⟩ := h
  obtain ⟨hpw, x, v, e3⟩ := hw
  have ne : e' ≠ w := by
    rintro rfl
    rw [e2] at e3; injection e3 with _ _ _ q; injection q with q; injection q with _ q; cases q
  let S : Set W.E := {e, e', w}
  have rd (x : S) : ∃ t r j y, W.H.ev x = .own t r j (.acc ⟨W.marks b, y⟩) ∧ y.scope? = some .gpu := by
    obtain ⟨x, rfl | rfl | rfl⟩ := x
    · exact ⟨_, _, _, _, e1, rfl⟩
    · exact ⟨_, _, _, _, e2, rfl⟩
    · exact ⟨_, _, _, _, e3, rfl⟩
  let x1 : S := ⟨e, by simp [S]⟩
  let x2 : S := ⟨e', by simp [S]⟩
  let x3 : S := ⟨w, by simp [S]⟩
  have a : W.H.po (x1 : W.E) x2 ∨ W.H.Com (x1 : W.E) x2 := .inl (po e1 e2 (.inl hii))
  have b' : W.H.po (x2 : W.E) x3 ∨ W.H.Com (x2 : W.E) x3 := .inr (.inr (.inr ⟨w0, l', h2, (hin' l').2 ((hin l').1 (W.ha.wf.rf_wf _ _ _ h2).2.2.2), ne, hco⟩))
  have c : W.H.po (x3 : W.E) x1 ∨ W.H.Com (x3 : W.E) x1 := .inr (.inl ⟨l, h1⟩)
  exact W.ha.scPerLoc S (fun a b => by
    obtain ⟨_, _, _, _, g1, g2⟩ := rd a
    obtain ⟨_, _, _, _, g3, g4⟩ := rd b
    exact atomic_gpu g1 g3 g2 g4) x1 (.tail (.tail (.single a) b') c)
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.no_back
