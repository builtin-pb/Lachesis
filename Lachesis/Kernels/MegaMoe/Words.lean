import Kernels.MegaMoe.Put
import Kernels.MegaMoe.Pull3
import Kernels.MegaMoe.RowsV2

/-! # What a word at the head of the buffer may be

An expert's word is the host's; a word of the table of rows is a row and one, or 0. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem bits8 (n i : Nat) : bits n (8 * i) 8 = n / 256 ^ i % 256 := by
  unfold bits; rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
theorem byte_le {w : Nat} : ∀ {a b : Nat}, a < 256 ^ w → (∀ i < w, a / 256 ^ i % 256 = 0 ∨ a / 256 ^ i % 256 = b / 256 ^ i % 256) → a ≤ b := by
  induction w with
  | zero => intro a b h _; simp at h; omega
  | succ w ih =>
    intro a b h hb
    have h0 := hb 0 (by omega)
    simp only [Nat.pow_zero, Nat.div_one] at h0
    have h1 : a / 256 ≤ b / 256 := ih (by rw [Nat.pow_succ] at h; omega) fun i hi => by
      have := hb (i + 1) (by omega)
      rwa [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    omega

/-- The bytes of a range of the device's memory, by place. -/
theorem gl_at (W : World k d C) {v w : Nat} (h1 : bufA k ≤ v) (h2 : v + w ≤ bufA k + 371311872) : (gl k v w).length = w ∧ ∀ i < w, ∃ l, (gl k v w)[i]? = some l ∧ k.allocLoc 1 (v + i) = some l := by
  obtain ⟨-, h3, h4⟩ := W.set.gl_get (buf_room W).1 h1 h2
  refine ⟨h3, fun i hi => ?_⟩
  obtain ⟨l, hl⟩ : ∃ l, (gl k v w)[i]? = some l := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  exact ⟨l, hl, ((h4 i l).1 hl).2⟩

/-- What a store at a clearing line writes is 0. -/
theorem zero_write (W : World k d C) {t : Thread k} {i : Nat} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1))) (hz : zeroSt (W.pc t i) = true) {st : List (Ev Loc)} (hst : st ∈ rc.own) {b : Access Loc Empty .thread} (hb : Ev.acc b ∈ st) : ∃ sm, b.op = .write sm 0 := by
  have N := W.nx hr
  unfold zeroSt at hz
  split at hz
  swap
  · cases hz
  rename_i sm w a xs hl
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨v, -, ls, -, ys, hys, rfl, -⟩ := h
  simp only [List.mem_singleton] at hst; subst hst
  obtain ⟨⟨l, y⟩, h5, h6⟩ := List.mem_map.1 hb
  injection h6 with h6; subst h6
  obtain ⟨x, hx, hxy⟩ := mapM_mem hys _ (List.of_mem_zip h5).2
  obtain ⟨tm, g1, g2⟩ := (Option.any_eq_true _ _).1 (List.all_eq_true.1 hz x hx)
  have := rd_ok N.win N.lt32 N.on.2 g1
  rw [hxy, ← strip_eval, sameT_eq g2] at this
  have : y = 0 := Option.some.inj this
  subst this
  exact ⟨sm, by simp⟩

/-- A store of one word. -/
theorem one_write (W : World k d C) {t : Thread k} {i : Nat} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1))) {sm : Strength Wr} {w : Nat} {a x : Src Nat} (hl : line (W.pc t i) = (none, .st sm (.sp .global) w a [x])) {st : List (Ev Loc)} (hst : st ∈ rc.own) {b : Access Loc Empty .thread} (hb : Ev.acc b ∈ st) :
    ∃ v y, (W.st t i).val (env k d t) a = some v ∧ (W.st t i).val (env k d t) x = some y ∧ v % w = 0 ∧ (bufA k ≤ v → v + w ≤ bufA k + 371311872 → b.fp = gl k v w) ∧ b.op = .write sm (y % 2 ^ (8 * w)) := by
  have N := W.nx hr
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨v, h1, ls, h2, ys, hys, rfl, -⟩ := h
  simp only [List.mem_singleton] at hst; subst hst
  simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hys
  obtain ⟨y, h3, _, rfl, rfl⟩ := hys
  obtain ⟨⟨l, y'⟩, h5, h6⟩ := List.mem_map.1 hb
  injection h6 with h6; subst h6
  have hy : y' = y := List.mem_singleton.1 (List.of_mem_zip h5).2
  subst hy
  have hz : v % w = 0 := by
    replace h2 := bind_iff.1 h2
    obtain ⟨_, h7, -⟩ := h2
    have h7 := guard_iff.1 h7
    rw [W.set.global, List.length_singleton, Nat.mul_one] at h7
    by_contra hc
    unfold KLaunch.allocLoc at h7
    simp [hc] at h7
  refine ⟨v, y', h1, h3, hz, fun g1 g2 => ?_, rfl⟩
  have h8 := (List.of_mem_zip h5).1
  simp only [Env.elems, List.length_singleton, List.range_one, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h2
  obtain ⟨_, -, l', h9, _, rfl, rfl⟩ := h2
  rw [List.mem_singleton.1 h8]
  have h10 := (W.set.gl_get (buf_room W).1 g1 g2).1
  simp only [Nat.zero_mul, Nat.add_zero, W.set.global] at h9
  exact Option.some.inj (h9.symm.trans h10)

namespace World
/-- What a read is, as the kit asks it. -/
theorem read_facts {e : W.E} {t : Thread k} {r : Thread k × Nat} {j n : Nat} {fp : List Loc} {sm : Strength Rd} {u : Use .thread} (h : W.H.ev e = .own t r j (.acc ⟨fp, .read sm u (.num n)⟩)) : W.H.fp e = fp ∧ W.H.Reads e ∧ W.H.rv e = .num n :=
  ⟨by simp only [Exec.fp, h, Ev.fp], by simp [Exec.Reads, Exec.acc?, h, Op.reads, Op.mapR], by simp [Exec.rv, Exec.acc?, h, Op.rv?, Op.mapR]⟩

/-- **Each byte that a load of a word at the head gives**, by who wrote it: the host, a line that clears, or a line in its table. -/
theorem byte_from (W : World k d C) {r : W.E} {v w n : Nat} (hfp : W.H.fp r = gl k v w) (hrd : W.H.Reads r) (hn : W.H.rv r = .num n) (h1 : bufA k ≤ v) (h2 : v + w ≤ bufA k + 192314112) {i : Nat} (hi : i < w) :
    ∃ (e : W.E) (l : Loc), W.H.rf e l r ∧ k.allocLoc 1 (v + i) = some l ∧
      ((W.H.IsInit e ∧ ∀ x, (k.prog d).init l = .num x → n / 256 ^ i % 256 = x % 256) ∨
        ∃ (t : Thread k) (j j' : Nat) (b : Access Loc Empty .thread) (rc : Rec), W.H.ev e = .own t (t, j) j' (.acc b) ∧ (W.runs t)[j]? = some rc ∧ Valid (env k d t) (W.st t j) rc (W.st t (j + 1)) ∧ W.Past t j ∧ (∃ st ∈ rc.own, Ev.acc b ∈ st) ∧
          (∀ m, W.H.wv e = .num m → ∀ q, b.fp[q]? = some l → n / 256 ^ i % 256 = m / 256 ^ q % 256) ∧
          (zeroSt (W.pc t j) = true ∧ v + i < bufA k + 192106752 ∨ (∃ x ∈ putL, x.1 = W.pc t j ∧ bufA k + x.2.1 ≤ v + i ∧ v + i < bufA k + x.2.2) ∨ W.pc t j = 335 ∧ bufA k + 21140224 ≤ v + i ∧ v + i < bufA k + 22246144)) := by
  obtain ⟨-, hg⟩ := gl_at W h1 (h2.trans (by omega))
  obtain ⟨l, hl, hal⟩ := hg i hi
  have hin : W.H.In r l := by unfold Exec.In; rw [hfp]; exact List.mem_of_getElem? hl
  obtain ⟨e, hrf⟩ := W.ha.wf.rf_total r l hrd hin
  refine ⟨e, l, hrf, hal, ?_⟩
  obtain ⟨hw', -, hl1, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
  have hsp : (W.H.space l).bits = 8 := by
    obtain ⟨_, _, _, _, _, _, _, hsp, -⟩ := id W.he
    obtain ⟨_, A, _, _, _, rfl⟩ := allocLoc_byte hal
    rw [hsp]; rfl
  have parts : ∀ q x, (W.H.fp e)[q]? = some l → (W.H.wv e).part 8 q = some x → n / 256 ^ i % 256 = x := fun q x h3 h4 => by
    rcases W.ha.wf.rv_wf r hrd with ⟨ho, -⟩ | ⟨-, hp⟩
    · rw [hn] at ho; cases ho
    · have := (hp e l hrf).2 i q x (by rw [hfp]; exact hl) h3 (by rw [hsp]; exact h4)
      rw [hn, hsp, Val.part, Option.some.injEq, bits8] at this; exact this
  by_cases hiw : W.H.IsInit e
  · refine .inl ⟨hiw, fun x hx => ?_⟩
    obtain ⟨l', z, hz⟩ := hiw
    obtain rfl : l' = l := by simpa [Exec.In, Exec.fp, hz, eq_comm] using hl1
    refine parts 0 (x % 256) (by simp [Exec.fp, hz]) ?_
    rw [show W.H.wv e = .num x by simp only [Exec.wv, hz, Exec.acc?, W.he.initial_value hz, hx]]
    simp [Val.part, bits]
  · refine .inr ?_
    have ho : v + i - bufA k < 192314112 := by omega
    have hal' : k.allocLoc 1 (bufA k + (v + i - bufA k)) = some l := by rw [show bufA k + (v + i - bufA k) = v + i by omega]; exact hal
    obtain ⟨t, j, j', b, rc, hev, hr, hv, hp, hst, -, hgw, y, hy, v', j2, g1, g2, g3, g4⟩ := head_write hl1 hiw hw' hal' ho
    refine ⟨t, j, j', b, rc, hev, hr, hv, hp, hst, fun m hm q hq => parts q _ (by simp only [Exec.fp, hev]; exact hq) (by rw [hm, Val.part, bits8]), ?_⟩
    rcases put_by (List.getElem?_eq_some_iff.1 hr).1 hp hgw hy g1 g2 g4 ho with ⟨h3, h4⟩ | ⟨x, h3, h4, h5, h6⟩ | ⟨h3, h4, h5⟩
    · exact .inl ⟨h3, by omega⟩
    · exact .inr (.inl ⟨x, h3, h4, by omega, by omega⟩)
    · exact .inr (.inr ⟨h3, by omega, by omega⟩)

/-- **An expert's word is the host's.** -/
theorem expert_word (W : World k d C) {r : W.E} {w n row : Nat} (hrow : row < rows k) (hw : w ≤ 8) (hfp : W.H.fp r = gl k (bufA k + 192106752 + 8 * row) w) (hrd : W.H.Reads r) (hn : W.H.rv r = .num n) : n % 256 ^ w = C.expert row % 256 ^ w := by
  have hr := (out_room W).2.2.2
  have h := (W.set.host.experts row hrow).2
  have key : ∀ i < w, n / 256 ^ i % 256 = C.expert row / 256 ^ i % 256 := fun i hi => by
    obtain ⟨e, l, -, hal, h1 | ⟨t, j, j', b, rc, -, -, -, -, -, -, h1⟩⟩ := byte_from W hfp hrd hn (by omega) (by omega) hi
    · have := h1.2 _ (KLaunch.Holds.init W.set.admits h (show i < 8 by omega) (by rw [show inBuffer k (192106752 + 8 * row) + i = bufA k + 192106752 + 8 * row + i by unfold inBuffer; change bufA k + _ + i = _; omega]; exact hal))
      rw [this, Nat.mod_mod]
    · exfalso
      rcases h1 with ⟨-, h1⟩ | ⟨x, h1, -, h2, h3⟩ | ⟨-, -, h1⟩
      · omega
      · have := (by decide : ∀ x ∈ putL, x.2.2 ≤ 192106752 ∨ 192314112 ≤ x.2.1) x h1
        omega
      · omega
  have h2 : ∀ x, x % 256 ^ w = x % 2 ^ (8 * w) := fun x => by rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
  rw [h2, h2]
  refine num_eq_of_parts (k := 8) (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.mod_lt _ (Nat.two_pow_pos _)) fun i hi => ?_
  have low : ∀ x, bits (x % 2 ^ (8 * w)) (8 * i) 8 = x / 256 ^ i % 256 := fun x => by
    rw [bits8, ← h2]
    have : 256 ^ w = 256 ^ i * 256 ^ (w - i) := by rw [← Nat.pow_add]; congr 1; omega
    rw [this, Nat.mod_mul_right_div_self, show 256 ^ (w - i) = 256 * 256 ^ (w - i - 1) by rw [← Nat.pow_succ']; congr 1; omega, Nat.mod_mul_right_mod]
  rw [low, low]; exact key i hi
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.expert_word
