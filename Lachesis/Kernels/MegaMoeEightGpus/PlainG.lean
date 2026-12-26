import Kernels.MegaMoeEightGpus.Plain3
import Kernels.MegaMoeEightGpus.Rounds
import Kernels.MegaMoeEightGpus.Halt
import Kernels.MegaMoeEightGpus.Bars
import Kernels.MegaMoeEightGpus.CountR
import Kernels.MegaMoeEightGpus.Moves
import Proofs.Kit.RegisterRound

/-! # The words of a block's named barriers, and the rounds of a warpgroup's register count

Each thread of the block asks once for registers: warps 0 to 3 at line 288, warps 4 to 7 at 283, the others at 3249; and one that has ended has asked. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- A group's line. -/
def maxL (g : Nat) : Nat := bif Nat.beq g 0 then 288 else bif Nat.beq g 1 then 283 else 3249
def maxLs : List Nat := [283, 288, 3249]
/-- The lines from a group's on, from which no way leads back to it. -/
def maxS (g : Nat) : List (Nat × Nat) := match g with | 0 => [(289, 1088), (6486, 6492)] | 1 => [(284, 6502)] | _ => [(3250, 6483), (6486, 6487), (6492, 6502)]
def shutS (S : List (Nat × Nat)) : Bool := S.all fun (a, b) => (List.range (b - a)).all fun j => (Warp.succs (a + j) (line (a + j)).1 (line (a + j)).2).all fun q => within S q
theorem shuts : ∀ g < 4, shutS (maxS g) = true := by decide +kernel
theorem maxS_at : ∀ g < 4, maxL g ∈ maxLs ∧ within (maxS g) (maxL g + 1) = true ∧ within (maxS g) (maxL g) = false ∧ maxL g + 1 < tlen := by decide

/-- Lines behind a group's: behind line 284 for the second, to which its warps come by line 283 alone. -/
def maxD (g : Nat) : List (Nat × Nat) := match g with | 0 => [(289, 1088), (6487, 6492)] | 1 => [(285, 6502)] | _ => [(3250, 6483), (6492, 6502)]
theorem dom0 : domOk 288 (maxD 0) = true := by decide +kernel
theorem dom1 : domOk 284 (maxD 1) = true := by decide +kernel
theorem dom2 : domOk 3249 (maxD 2) = true := by decide +kernel
theorem pot1 : ∀ r ∈ List.range' 8 8, ∀ q < tlen, potR (tab [(0, 284, 0), (284, 285, 1)]) [(283, 1)] r q = true := tabR_ok (by decide +kernel)
theorem exits_at : ((predT 6486).all fun p => Nat.ble 24 p && Nat.blt p 6486 && (List.range 32).all fun j => !(roleAt p).testBit j || within (maxD (j / 8)) p) = true ∧ roleAt 6502 = 0 := by decide +kernel
theorem max_lines : ((List.range len).all fun p => match line p with | (g, .setmaxnreg) => g.isNone && maxLs.any (Nat.beq p) && (List.range 32).all fun j => !(roleAt p).testBit j || Nat.beq (maxL (j / 8)) p | (_, .relinquish) | (_, .casSpin ..) => false | (_, .bar _ _ f) => decide (f = .sync) | _ => !maxLs.any (Nat.beq p)) = true := by decide +kernel
/-- Where a line may end a thread. -/
theorem ends : ((List.range tlen).all fun p => match line p with | (none, .exit) => Nat.beq p 6486 || Nat.beq p 6502 | (_, .trap) => true | (_, .bra q) => Nat.blt q tlen && Nat.blt (p + 1) tlen && (match line p with | (none, _) | (some (_, true), _) => true | _ => false) | (_, i) => Lachesis.MegaMoeEightGpus.plain i && Nat.blt (p + 1) tlen) = true := by decide +kernel

/-! ## Registers given up and asked for -/

theorem mask_all (W : World k C) (t : Thread k) : (env k t).wgLanes = 2 ^ 128 - 1 := by
  rw [env_wgLanes]
  change (((List.range 128).filter fun j => t.2.val / 128 * 128 + j < k.ℓ.nthreads).map (2 ^ ·)).sum = _
  have := W.set.tid t
  rw [List.filter_eq_self.2 fun j hj => by rw [List.mem_range] at hj; rw [decide_eq_true_eq]; have := W.set.nthreads; omega]
  decide

/-- **Only the line that asks for registers touches a group's word.** -/
theorem foot_wg (h : Setup k C) {t : Thread k} {s z : State} {r : Rec} (hb : (line s.pc).2 ≠ .setmaxnreg) (hv : Valid (env k t) s r z) : AllIn (fun l => ∀ c g, l ≠ k.own (.wg c g)) r := by
  refine foot (ev := { env k t with wg := none }) ?_ (valid_in (e := env k t) rfl (fun g => by cases g <;> rfl) (fun g i hc told pick => ?_) hv)
  · constructor
    · intro w al n l h; obtain ⟨p, rfl, hd⟩ := locate_data (t := t) h; intro c b e; cases e; cases hd
    · intro f hf al n l h; obtain ⟨_, _, rfl⟩ := (env_multi t).1 f hf h; intro c b e; cases e
    · intro m c b e; change (env k t).bar m = _ at e; rw [env_bar] at e; cases e
    · intro m c b e; change (env k t).round m = _ at e; rw [env_round] at e; cases e
    · intro m n c b e; change (env k t).meet m n = _ at e; rw [env_meet] at e; cases e
    · intro l h c b e; obtain ⟨_, _, rfl⟩ := alloc_at (t := t) h; cases e
    · intro l h; cases h
    · intro p h c b e; rw [pair_hand (t := t) h] at e; cases e
    · intro p h l l' h' c b e; obtain ⟨_, _, _, rfl⟩ := peer_cell (t := t) h h'; cases e
  · rw [(h.text t).at (List.getElem?_eq_some_iff.1 hc).1] at hc
    rw [Option.some.inj hc] at hb
    cases i
    case waitLoop | spin | casSpin => refine loops_in ?_ ?_ ?_ <;> rfl
    all_goals first | exact absurd rfl hb | rfl

/-- A thread's own round: its record's third stage. -/
theorem max_rec {ρ : Valuation} {s s' : State} {r : Rec} {t : Thread k} (N : Nx (env k t) ρ s r s') (hv : Valid (env k t) s r s') {g : Guard Nat} (hl : line s.pc = (g, .setmaxnreg)) {j n : Nat} {b : Access Loc Empty .thread} (hb : (r.own[j]?).bind (·[n]?) = some (.acc b)) {c q : Nat} (hm : k.own (.wg c q) ∈ b.fp) :
    c = t.1 ∧ q = t.2 / 128 ∧ j = 2 ∧ r.own[2]? = some [.acc b] ∧ ∃ v, b = ⟨[k.own (.wg t.1 (t.2 / 128))], .rmw .weak (.wg s.pc (t.2 % 128) (env k t).wgLanes) none v⟩ := by
  have hgd := List.all_eq_true.1 guarded s.pc (List.mem_range.2 N.lt)
  rw [hl] at hgd
  obtain rfl : g = none := by cases g <;> first | rfl | cases hgd
  obtain ⟨told, pick, h1⟩ := N.step_of hl hv
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
  obtain ⟨l, hl', h1⟩ := h1
  rw [env_wg] at hl'
  obtain rfl := Option.some.inj hl'
  rcases meet_stages h1 hb with h | ⟨h2, h⟩
  · rw [h, List.mem_singleton, env_meet] at hm; cases hm
  obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le h2
  rw [Nat.add_sub_cancel_left] at h
  have hj : j' = 0 ∧ n = 0 := by
    rcases j' with _ | j' <;> rcases n with _ | n <;> simp at h ⊢
  obtain ⟨rfl, rfl⟩ := hj
  simp only [List.getElem?_cons_zero, Option.bind_some, Option.some.injEq, Ev.acc.injEq] at h
  subst h
  rw [List.mem_singleton] at hm; cases hm
  refine ⟨rfl, rfl, rfl, ?_, told.own 2, by rw [env_tid]⟩
  rcases meet_two h1 with ⟨l2, -, h3⟩ | h3
  · rw [h3]; rfl
  · rw [h3] at hb; simp at hb

/-- **The rounds of a pair.** -/
theorem World.safe_round (W : World k C) (c m : Nat) : W.H.Protected (k.own (.cround c m)) (k.prog.Complete W.X.all) := Counted.safe (round_counted W c m) (by rw [own_space]; rfl)

namespace World
/-- **The words of a block's named barriers.** -/
theorem safe_bar (W : World k C) (c : Nat) (b : BarId) : W.H.Protected (k.own (.bar c b)) (k.prog.Complete W.X.all) := by
  have R := bar_rules W
  have mode {a : W.E} (hi : ¬W.H.IsInit a) (hl : W.H.In a (k.own (.bar c b))) : W.H.Reads a ∧ W.H.obj a = true ∧ W.H.fp a = [k.own (.bar c b)] := by
    rcases bar_event hl hi with ⟨_, _, _, _, _, -, -, -, -, -, -, -, D⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, -, D⟩ <;>
      exact ⟨by simp [Exec.Reads, acc?, D, Op.reads], by simp [Exec.obj, acc?, D, Op.obj, Upd.obj, Cond.obj], fp_bar D⟩
  have st {a : W.E} (hi : ¬W.H.IsInit a) (hl : W.H.In a (k.own (.bar c b))) : ∃ m S, W.H.rv a = (Mode.bar (barN b) (barN b)).state m S := by
    obtain ⟨z0, hz⟩ := bar_word hl hi
    obtain ⟨h1, h2, h3⟩ := mode hi hl
    have hr : Plan.Reading W.H z0 a := ⟨h1, hi, .inl h2, (bar_event hl hi).elim (fun h => hz.arr a h) fun h => hz.wait a h⟩
    obtain ⟨s, hs⟩ := hz.source R W.ha hr (R.earlier W.ha _)
    have ih : (barP W).EarlierGood W.H a := fun _ _ => R.good W.ha _
    obtain ⟨m, S, hh⟩ := ih.history R W.ha hz hr hs
    exact ⟨m, S, hh.read W.ha hz hr hs⟩
  refine .resource (by rw [own_space]; rfl) (fun _ hi hl => ⟨(mode hi hl).1, (mode hi hl).2.1⟩) (fun _ _ hi hj hl hm => .inr ⟨(mode hi hl).2.1, (mode hj hm).2.1, fun l => by rw [Exec.In, Exec.In, (mode hi hl).2.2, (mode hj hm).2.2]⟩) (fun {a} hi hl op hop => ?_) fun _ a hw hi hl _ => ?_
  · rcases bar_event hl hi with ⟨m, p, h⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, -, D⟩
    · exact ((R.good W.ha a).arr h).defined op hop
    · obtain ⟨m, S, hs⟩ := st hi hl
      simp [Exec.rv, acc?, D, Op.mapR, Op.rv?] at hs
      subst hs
      simp [acc?, D, Op.mapR] at hop; subst hop
      simp [Op.defined, Cond.eval, Mode.state]
  · rcases bar_event hl hi with ⟨m, p, h⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, -, D⟩
    · obtain ⟨m', S, hh⟩ := ((R.good W.ha a).arr h).history
      rw [hh.value]; rfl
    · simp [Exec.Writes, acc?, D, Op.writes] at hw
theorem wg_event {e : W.E} {c g : Nat} (hl : W.H.In e (k.own (.wg c g))) (hi : ¬W.H.IsInit e) : ∃ (t : Thread k) (i : Nat) (v : Val) (rc : Rec), t.1.val = c ∧ t.2.val / 128 = g ∧ (W.runs t)[i]? = some rc ∧ W.Past t i ∧ W.pc t i = maxL g ∧ (∃ y, rc.own[2]? = some [y]) ∧ W.H.ev e = .own t (t, i) 2 (.acc ⟨[k.own (.wg c g)], .rmw .weak (.wg (maxL g) (t.2 % 128) (2 ^ 128 - 1)) none v⟩) := by
  have ne : ∀ {t : Thread k} {i : Nat} {rc : Rec}, (W.runs t)[i]? = some rc → Valid (env k t) (W.st t i) rc (W.st t (i + 1)) → (line (W.pc t i)).2 ≠ .setmaxnreg → (∀ un ∈ rc.unit, ∀ b ∈ un, k.own (.wg c g) ∉ b.fp) ∧ ∀ st ∈ rc.own, ∀ b, Ev.acc b ∈ st → k.own (.wg c g) ∉ b.fp := fun hr hv h =>
    have F := foot_wg W.set h hv
    ⟨fun un h1 b h2 h3 => F.1 un h1 b h2 _ h3 _ _ rfl, fun st h1 b h2 h3 => F.2 st h1 b h2 _ h3 _ _ rfl⟩
  have unit_ : ∀ {t : Thread k} {i : Nat} {rc : Rec}, (W.runs t)[i]? = some rc → Valid (env k t) (W.st t i) rc (W.st t (i + 1)) → (line (W.pc t i)).2 = .setmaxnreg → rc.unit = [] ∧ line (W.st t i).pc = (none, .setmaxnreg) := fun {t i rc} hr hv h => by
    have N := W.nx hr
    have hgd := List.all_eq_true.1 guarded _ (List.mem_range.2 N.lt)
    obtain ⟨g0, i0, hln⟩ : ∃ g0 i0, line (W.st t i).pc = (g0, i0) := ⟨(line _).1, (line _).2, rfl⟩
    rw [show line (W.pc t i) = (g0, i0) from hln] at h
    simp only at h; subst h
    rw [hln] at hgd
    obtain rfl : g0 = none := by cases g0 <;> first | rfl | cases hgd
    obtain ⟨told, pick, h1⟩ := N.step_of hln hv
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
    obtain ⟨_, -, h1⟩ := h1
    exact ⟨meet_unit h1, hln⟩
  rcases mine hl with ⟨v, h⟩ | ⟨t, -, ⟨i, j, x, hev, hx⟩ | ⟨i0, b, n, x, hev, hx, h0⟩⟩
  · exact absurd ⟨_, _, h⟩ hi
  swap
  · exfalso
    obtain ⟨t', n', u, j, rc, b0, x', hr, h1, h2, -, h4, -⟩ := unit_pos hev (.inl ⟨_, hx⟩)
    obtain ⟨un, g1, g2⟩ := Option.bind_eq_some_iff.1 h1
    have N := W.nx hr
    have hv : Valid (env k t') (W.st t' n') rc (W.st t' (n' + 1)) := by
      rcases N.next with hv | hf
      · exact hv
      · rw [(N.fails rfl hf).1] at g1; simp at g1
    by_cases hs : (line (W.pc t' n')).2 = .setmaxnreg
    · rw [(unit_ hr hv hs).1] at g1; simp at g1
    · exact (ne hr hv hs).1 un (List.mem_of_getElem? g1) b0 (List.mem_of_getElem? g2) (by rw [← h4]; exact hx)
  obtain ⟨i', n, rc, h1, hr, hx'⟩ := own_pos hev
  cases h1
  have hv := valid_of_ev hev (by rintro rfl; cases hx) hr
  have hp := past_of hev
  have N := W.nx hr
  have hil := (List.getElem?_eq_some_iff.1 hr).1
  have hs : (line (W.pc t i)).2 = .setmaxnreg := by
    by_contra hs
    cases x with
    | acc b =>
      obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hx'
      exact (ne hr hv hs).2 st (List.mem_of_getElem? h1) b (List.mem_of_getElem? h2) hx
    | meet l o y =>
      obtain ⟨-, h2, -⟩ := meets_at hr ⟨_, _, hx'⟩
      simp only [Ev.fp, List.mem_singleton] at hx
      rw [h2] at hx; cases hx
    | _ => cases hx
  have hln := (unit_ hr hv hs).2
  obtain ⟨b, rfl⟩ : ∃ b, x = .acc b := by
    cases x with
    | acc b => exact ⟨b, rfl⟩
    | meet l o y =>
      obtain ⟨-, h2, -⟩ := meets_at hr ⟨_, _, hx'⟩
      simp only [Ev.fp, List.mem_singleton] at hx
      rw [h2] at hx; cases hx
    | _ => cases hx
  obtain ⟨rfl, rfl, rfl, h3, v, rfl⟩ := max_rec N hv hln hx' hx
  have h0 := List.all_eq_true.1 max_lines (W.st t i).pc (List.mem_range.2 N.lt)
  rw [hln] at h0
  simp only [Bool.and_eq_true] at h0
  obtain ⟨⟨-, h4⟩, h5⟩ := h0
  have h24 : 24 ≤ W.pc t i ∧ W.pc t i < 6503 := by
    obtain ⟨p, h6, h7⟩ := List.any_eq_true.1 h4
    rw [Nat.beq_eq] at h7; change 24 ≤ (W.st t i).pc ∧ (W.st t i).pc < 6503; rw [h7]; exact (by decide : ∀ p ∈ maxLs, 24 ≤ p ∧ p < 6503) p h6
  have hrl := role hil hp h24
  have hwp : wp t = t.2.val / 32 := rfl
  have hw16 := W.wp_lt t; have hr2 := rk_lt t
  have h6 := List.all_eq_true.1 h5 (2 * wp t + rk t) (List.mem_range.2 (by omega))
  rw [show (roleAt (W.st t i).pc).testBit (2 * wp t + rk t) = true from hrl, Bool.not_true, Bool.false_or, Nat.beq_eq, show (2 * wp t + rk t) / 8 = t.2.val / 128 by omega] at h6
  rw [mask_all W, ← h6] at hev
  exact ⟨t, i, v, rc, rfl, rfl, hr, hp, h6.symm, ⟨_, h3⟩, hev⟩

/-- A thread behind its line stays there. -/
theorem shut_in {t : Thread k} {S : List (Nat × Nat)} (h : shutS S = true) {i j : Nat} (hij : i ≤ j) (hj : j < (W.runs t).length) (hs : within S (W.pc t i) = true) : within S (W.pc t j) = true := by
  induction j, hij using Nat.le_induction with
  | base => exact hs
  | succ j hij ih =>
    have h1 := ih (by omega)
    obtain ⟨⟨a, b⟩, h2, h3⟩ := List.any_eq_true.1 h1
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h3
    have h4 := List.all_eq_true.1 (List.all_eq_true.1 h _ h2) (W.pc t j - a) (List.mem_range.2 (by omega))
    rw [show a + (W.pc t j - a) = W.pc t j by omega] at h4
    rcases (W.way t).goes (i := j) (by omega) with h5 | ⟨h5, -⟩
    · exact absurd ((W.way t).pc_in hj) (by omega)
    · exact List.all_eq_true.1 h4 _ h5
theorem max_once {t : Thread k} {g i j : Nat} (hg : g < 4) (hi : i < (W.runs t).length) (hj : j < (W.runs t).length) (h1 : W.pc t i = maxL g) (h2 : W.pc t j = maxL g) : i = j := by
  have key : ∀ {i j : Nat}, i < j → j < (W.runs t).length → W.pc t i = maxL g → W.pc t j = maxL g → False := fun {i j} hij hj h1 h2 => by
    obtain ⟨a1, a2, a3, -⟩ := maxS_at g hg
    have N := W.nx (List.getElem?_eq_getElem (show i < (W.runs t).length by omega))
    have hl : line (W.st t i).pc = ((line (maxL g)).1, .setmaxnreg) := by
      rw [show (W.st t i).pc = maxL g from h1]
      have : ∀ p ∈ maxLs, (line p).2 = .setmaxnreg := by decide +kernel
      rw [← this _ a1]
    have h3 := N.straight hl rfl (.inl rfl)
    have h4 : within (maxS g) (W.pc t (i + 1)) = true := by
      change within (maxS g) (W.st t (i + 1)).pc = true
      rw [h3, show (W.st t i).pc = maxL g from h1]; exact a2
    have := shut_in (shuts g hg) hij hj h4
    rw [h2, a3] at this; cases this
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact (key h hj h1 h2).elim
  · exact h
  · exact (key h hi h2 h1).elim

/-- **A thread that has ended has been at its line.** -/
theorem max_done {t : Thread k} (hp : W.Past t (W.runs t).length) (he : (env k t).code.length ≤ (W.last t).pc) (hf : ∀ (i : Nat) (r : Rec), (W.runs t)[i]? = some r → r.fails = false) : ∃ i < (W.runs t).length, W.pc t i = maxL (t.2.val / 128) := by
  have T := W.way t
  have hc := (W.set.text t).cases
  have hlast : (env k t).code.length ≤ W.pc t (W.runs t).length := by change _ ≤ (W.st t _).pc; rw [T.last]; exact he
  have hg : t.2.val / 128 < 4 := by have := W.set.tid t; omega
  have hsk : skip (env k t) < (W.runs t).length := by
    by_contra h
    rcases Nat.lt_or_ge (W.runs t).length (skip (env k t)) with h1 | h1
    · have := T.before h1 le_rfl
      have h2 : skip (env k t) ≤ 2 := by unfold skip; split <;> omega
      change (env k t).code.length ≤ (W.st t _).pc at hlast; omega
    · have := T.at_skip h1
      rw [show skip (env k t) = (W.runs t).length by omega] at this
      change (env k t).code.length ≤ (W.st t _).pc at hlast; omega
  obtain ⟨n, hn⟩ : ∃ n, (W.runs t).length = n + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hil : n < (W.runs t).length := by omega
  have hsn : skip (env k t) ≤ n := by omega
  have hlt := T.lt_text hsn hil
  have N := W.nx (List.getElem?_eq_getElem hil)
  have hfn := hf n _ (List.getElem?_eq_getElem hil)
  rw [hn] at hlast
  have hend : W.pc t n = 6486 ∨ W.pc t n = 6502 := by
    have h0 := List.all_eq_true.1 ends _ (List.mem_range.2 hlt)
    replace hlast : 6503 ≤ (W.st t (n + 1)).pc := by change _ ≤ (W.st t (n + 1)).pc at hlast; omega
    unfold tlen at h0
    obtain ⟨g, i, hl⟩ : ∃ g i, line (W.st t n).pc = (g, i) := ⟨_, _, rfl⟩
    rw [hl] at h0
    split at h0
    · rw [Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq] at h0; exact h0
    · rename_i heq; cases heq
      exfalso
      rcases N.next with hv | hv
      · obtain rfl : g = none := by
          have := List.all_eq_true.1 guarded _ (List.mem_range.2 N.lt)
          rw [hl] at this; cases g <;> first | rfl | cases this
        obtain ⟨told, pick, h1⟩ := N.step_of hl hv
        cases h1
      · rw [(N.fails hl hv).1] at hfn; cases hfn
    · rename_i q heq; cases heq
      simp only [hl, Bool.and_eq_true, blt_dec, decide_eq_true_eq] at h0
      obtain ⟨⟨h1, h2⟩, h3⟩ := h0
      split at h3
      · rename_i heq; cases heq
        have := (N.goes hl).1; omega
      · rename_i heq; cases heq
        obtain ⟨_, -, h4, -⟩ := N.branch hl
        split at h4 <;> omega
      · cases h3
    · rename_i heq; cases heq
      rw [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at h0
      have := N.straight hl h0.1 (.inr hfn); omega
  have hp' := hp.mono hil.le
  have hne : skip (env k t) ≠ n := fun h => by
    have := T.at_skip (by omega); rw [h] at this; change (W.st t n).pc = _ ∨ (W.st t n).pc = _ at hend; omega
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  subst hm
  have hwp : wp t = t.2.val / 32 := rfl
  have hw16 := W.wp_lt t; have hr2 := rk_lt t
  have hend : W.pc t (m + 1) = 6486 := by
    refine hend.resolve_right fun h => ?_
    have := role hil hp' (by rw [h]; decide)
    rw [h, exits_at.2, Nat.zero_testBit] at this; cases this
  obtain ⟨-, h1⟩ := T.came (i := m) (by omega) hlt (by change W.pc t (m + 1) ≠ 0; omega)
  rw [show (W.st t (m + 1)).pc = 6486 from hend] at h1
  replace h1 : W.pc t m ∈ predT 6486 := h1
  have h2 := List.all_eq_true.1 exits_at.1 _ h1
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h2
  have hm' : m < (W.runs t).length := by omega
  have hrl := role hm' (hp.mono hm'.le) ⟨h2.1.1, by omega⟩
  have h3 := List.all_eq_true.1 h2.2 (2 * wp t + rk t) (List.mem_range.2 (by omega))
  rw [hrl, Bool.not_true, Bool.false_or, show (2 * wp t + rk t) / 8 = t.2.val / 128 by omega] at h3
  have hml : W.pc t m < tlen := by unfold tlen; omega
  have back : ∀ {K : Nat} {D : List (Nat × Nat)}, domOk K D = true → within D (W.pc t m) = true → ∃ i < m, W.pc t i = K := fun h4 h5 => by
    obtain ⟨i, h6, h7, -⟩ := T.since_dom h4 hm'.le h5 hml
    exact ⟨i, h6, h7⟩
  generalize hq : t.2.val / 128 = g at hg h3 ⊢
  match g, hg with
  | 0, _ => obtain ⟨i, h4, h5⟩ := back dom0 h3; exact ⟨i, by omega, h5⟩
  | 2, _ => obtain ⟨i, h4, h5⟩ := back dom2 h3; exact ⟨i, by omega, h5⟩
  | 3, _ => obtain ⟨i, h4, h5⟩ := back dom2 h3; exact ⟨i, by omega, h5⟩
  | 1, _ =>
    obtain ⟨i, h4, h5⟩ := back dom1 h3
    have h6 := potR_at (t := t) (pot1 (2 * wp t + rk t) (List.mem_range'_1.2 (by omega))) (i := i) (by omega) (hp.mono (by omega)) (a := 1) (by rw [h5]; decide) (by rw [h5]; rfl)
    have h7 : cnt (W.st t) 283 i ≠ 0 := by
      intro h8; simp [weigh, h8] at h6
    obtain ⟨x, h8⟩ := Nat.exists_eq_succ_of_ne_zero h7
    obtain ⟨i', h9, h10, -⟩ := T.last_visit h8
    exact ⟨i', by omega, h10⟩

theorem init_wg (K : Job) {c g : Nat} : K.prog.init (K.own (.wg c g)) = .wg 0 0 := by
  show ((some K.κ.val).bind (K.S.launches[·]?)).elim _ _ = _
  rw [show (some K.κ.val).bind (K.S.launches[·]?) = some K.g from List.getElem?_eq_getElem K.κ.isLt]; rfl

/-- **The words of a group's rounds**, where no line fails. -/
theorem safe_wg (W : World k C) (hx : k.prog.Executes W.X.all W.H) (hf : ∀ (u : Thread k) (i : Nat) (r : Rec), (W.runs u)[i]? = some r → r.fails = false) (c g : Nat) : W.H.Protected (k.own (.wg c g)) (k.prog.Complete W.X.all) := by
  classical
  have fin : Set.Finite {e | ¬W.H.IsInit e} := W.he.finite_noninitial
  let bit : W.E → Nat := fun e => match W.H.ev e with | .own t _ _ _ => (t : k.Th).2.2.val % 128 | _ => 0
  obtain ⟨A, hA⟩ : ∃ A : Finset W.E, ∀ a, a ∈ A ↔ ¬W.H.IsInit a ∧ W.H.In a (k.own (.wg c g)) := by
    have : Set.Finite {e | ¬W.H.IsInit e ∧ W.H.In e (k.own (.wg c g))} := fin.subset fun e h => h.1
    exact ⟨this.toFinset, fun a => by simp⟩
  have at_ : ∀ {a}, a ∈ A → _ := fun {a} h => wg_event ((hA a).1 h).2 ((hA a).1 h).1
  have hbit : ∀ {a : W.E} {t : Thread k} {r : k.Th × Nat} {j : Nat} {y : Ev Loc}, W.H.ev a = .own t r j y → bit a = t.2.val % 128 := fun h => by simp only [bit, h]
  have hmask : ∀ b, (2 ^ 128 - 1).testBit b = decide (b < 128) := fun b => Nat.testBit_two_pow_sub_one 128 b
  have ini : ∀ w, W.H.IsInit w → W.H.In w (k.own (.wg c g)) → W.H.wv w = .wg 0 0 := fun w ⟨l, v, hw⟩ hl => by
    obtain rfl : l = k.own (.wg c g) := by simpa [Exec.In, Exec.fp, hw, eq_comm] using hl
    rw [show W.H.wv w = v by simp [Exec.wv, hw, Exec.acc?], W.he.initial_value hw]; exact init_wg k
  obtain ⟨R1, R2⟩ := Exec.register_round (G := W.H) W.ha (l := k.own (.wg c g)) (A := A) (site := maxL g) (mask := 2 ^ 128 - 1) (bit := bit) ini
    (fun w _ hl => (Classical.em (W.H.IsInit w)).imp_right fun h => (hA w).2 ⟨h, hl⟩)
    (fun a ha => by
      obtain ⟨t, i, v, rc, -, -, -, -, -, -, D⟩ := at_ ha
      exact ⟨t, (t, i), 2, v, by rw [hbit D]; exact D⟩)
    (fun a ha => by
      obtain ⟨t, i, v, rc, -, -, -, -, -, -, D⟩ := at_ ha
      rw [hbit D, hmask]; exact decide_eq_true (Nat.mod_lt _ (by decide)))
    (fun a ha b hb he => by
      obtain ⟨t, i, v, rc, hc, hq, hr, -, hpc, ⟨y, h2⟩, D⟩ := at_ ha
      obtain ⟨t', i', v', rc', hc', hq', hr', -, hpc', -, D'⟩ := at_ hb
      rw [hbit D, hbit D'] at he
      obtain rfl : t = t' := Prod.ext (Fin.ext (hc.trans hc'.symm)) (Fin.ext (by omega))
      have hg : g < 4 := by have := W.set.tid t; omega
      obtain rfl := max_once hg (List.getElem?_eq_some_iff.1 hr).1 (List.getElem?_eq_some_iff.1 hr').1 hpc hpc'
      exact own_one hr h2 D D')
  have mode : ∀ {a : W.E}, ¬W.H.IsInit a → W.H.In a (k.own (.wg c g)) → W.H.Reads a ∧ W.H.obj a = true ∧ W.H.fp a = [k.own (.wg c g)] := fun hi hl => by
    obtain ⟨t, i, v, rc, -, -, -, -, -, -, D⟩ := wg_event hl hi
    exact ⟨by simp [Exec.Reads, acc?, D, Op.reads], by simp [Exec.obj, acc?, D, Op.obj, Upd.obj], fp_own_lone D (by rintro _ hl; rw [List.mem_singleton.1 hl]; infer_instance)⟩
  refine .resource (by rw [own_space]; rfl) (fun _ hi hl => ⟨(mode hi hl).1, (mode hi hl).2.1⟩) (fun _ _ hi hj hl hm => .inr ⟨(mode hi hl).2.1, (mode hj hm).2.1, fun l => by rw [Exec.In, Exec.In, (mode hi hl).2.2, (mode hj hm).2.2]⟩)
    (fun {a} hi hl => R1 a ((hA a).2 ⟨hi, hl⟩)) fun hdone a hw hi hl hlast => ?_
  rw [R2 ?_ a ((hA a).2 ⟨hi, hl⟩) hlast]; rfl
  obtain ⟨t0, -, -, -, hc, hq, -⟩ := wg_event hl hi
  intro b hb
  rw [hmask, decide_eq_true_eq] at hb
  have hn := W.set.nthreads
  have hq4 : g < 4 := by have := W.set.tid t0; omega
  let t : Thread k := (t0.1, ⟨128 * g + b, by rw [hn]; omega⟩)
  choose z hz hzend using fun u : Thread k => hdone.run (fun u i c => hdone.not_cancels (fun t => W.X.no_cancel t) u i c) (k.th u)
  choose st ρ T using fun u : Thread k => W.set.taped u (run_issues (hz u))
  let W' : World k C := { W with last := z, st := st, ρ := ρ, tape := T }
  have hend : (env k t).code.length ≤ (W'.last t).pc := List.getElem?_eq_none_iff.1 (hzend t)
  obtain ⟨i, hi, hpc⟩ := max_done (W := W') (t := t) (fun m _ => W'.done_of hx t m) hend (hf t)
  have htg : t.2.val / 128 = g := by change (128 * g + b) / 128 = g; omega
  have htb : t.2.val % 128 = b := by change (128 * g + b) % 128 = b; omega
  rw [htg] at hpc
  have hr := List.getElem?_eq_getElem hi
  have N := W'.nx hr
  have hl : line (W'.st t i).pc = ((line (maxL g)).1, .setmaxnreg) := by
    rw [show (W'.st t i).pc = maxL g from hpc]
    have : ∀ p ∈ maxLs, (line p).2 = .setmaxnreg := by decide +kernel
    rw [← this _ (maxS_at g hq4).1]
  have hg0 : (line (maxL g)).1 = none := (by decide +kernel : ∀ p ∈ maxLs, (line p).1 = none) _ (maxS_at g hq4).1
  rw [hg0] at hl
  have hff := hf t i _ hr
  have hv : Valid (env k t) (W'.st t i) (W'.runs t)[i] (W'.st t (i + 1)) := N.next.resolve_right fun h => by
    have h1 := (N.fails hl h).1
    change (W.runs t)[i] = _ at h1
    rw [h1] at hff; cases hff
  obtain ⟨told, pick, h1⟩ := N.step_of hl hv
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
  obtain ⟨l, hl', h1⟩ := h1
  rw [env_wg] at hl'
  obtain rfl := Option.some.inj hl'
  have hown : ∃ y v, (W'.runs t)[i].own[2]? = some [y] ∧ y = .acc ⟨[k.own (.wg t.1 (t.2 / 128))], .rmw .weak v none (told.own 2)⟩ := by
    rcases meet_two h1 with ⟨l2, -, h3⟩ | h3
    · rw [h3]; exact ⟨_, _, rfl, rfl⟩
    · rw [StepOut.fails, h3] at hff; simp at hff
  obtain ⟨y, u, h3, rfl⟩ := hown
  obtain ⟨a', ha'⟩ := hx.own_event (t := t) (i := i) (k := 2) (j := 0) ((own_of hr).2 (by rw [h3]; rfl))
  refine ⟨a', (hA a').2 ⟨not_init_own ha', ?_⟩, by rw [hbit ha', htb]⟩
  refine (in_own ha').2 ?_
  simp only [Ev.fp, htg]
  rw [List.mem_singleton]; exact congrArg (fun c => k.own (Loc.wg c g)) hc.symm
end World
end Lachesis.MegaMoeEightGpus
