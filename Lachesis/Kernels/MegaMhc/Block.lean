import Kernels.MegaMhc.Truth
import Kernels.MegaMhc.Base
import Proofs.Kit.Warp.Footprint
import Proofs.Kit.Realizable.Front.LayoutLookup
import Proofs.Kit.Round

/-! # The barrier of a block

All 768 threads of a block meet at barrier 0, at line 462 before the first turn and at line 4179 at the end. What a thread did before the first is known to every thread past it, whoever they are and wherever else they have been: nothing is asked here of the threads' routes. -/

namespace Lachesis.MegaMhc
open Front Flow Exec Warp

set_option maxRecDepth 100000

/-! ## What touches a barrier's word -/

section
variable {k : Job} {t : Thread k} (h : Setup k) {s s' : State} {r : StepOut Loc} {i : Instr Nat}

/-- No access of a record is at `l`. -/
def Free (r : StepOut Loc) (l : Loc) : Prop := (∀ us ∈ r.unit, ∀ b ∈ us, l ∉ b.fp) ∧ ∀ st ∈ r.own, ∀ b, Ev.acc b ∈ st → l ∉ b.fp

/-- The surroundings without the barriers. -/
def numb (e : Env Nat Loc) : Env Nat Loc := { e with bar := fun _ => e.round 0 }
/-- The surroundings without the allocator. -/
def dry (e : Env Nat Loc) : Env Nat Loc := { e with alloc := none }

def isBar : Instr Nat → Bool | .bar .. => true | _ => false
def isAlloc : Instr Nat → Bool | .alloc .. | .dealloc .. | .relinquish => true | _ => false

theorem close_same {s : State} {e e' : Env Nat Loc} (hv : TState.val e' = TState.val e) : ∀ (b : LoopBody Nat) (ws : List Nat), closeBody e' s ws b = closeBody e s ws b
  | [], _ => rfl
  | (o, d, xs) :: b, ws => by simp only [closeBody, close_same hv b, hv]

theorem numb_step (hi : isBar i = false) (told : Lachesis.Told) (pick : Pick) : Instr.step (numb (env k t)) s told pick i = Instr.step (env k t) s told pick i := by
  have hv : TState.val (numb (env k t)) = TState.val (env k t) := rfl
  cases i <;> first | cases hi; done | rfl | (simp only [Instr.step, Cond.loop, iter, hv, close_same hv]; rfl)
theorem dry_step (hi : isAlloc i = false) (told : Lachesis.Told) (pick : Pick) : Instr.step (dry (env k t)) s told pick i = Instr.step (env k t) s told pick i := by
  have hv : TState.val (dry (env k t)) = TState.val (env k t) := rfl
  cases i <;> first | cases hi; done | rfl | (simp only [Instr.step, Cond.loop, iter, hv, close_same hv]; rfl)

/-- A step of other surroundings whose places are not at `l` has no access there. -/
theorem free_of {e' : Env Nat Loc} (hp : e'.pair = none) (hm : e'.multi = []) {told : Lachesis.Told} {pick : Pick} (ht : i.step e' s told pick = some (r, s')) {l : Loc} (hP : ∀ {wr}, ¬Placed e' i wr l) (hM : ∀ m n, e'.meet m n ≠ l) : Free r l := by
  obtain ⟨hu, pre, sync, post, e, hs, h1, h2⟩ := instr_fp hp ht hm
  refine ⟨fun us hus b hb hl => hP (hu us hus b hb _ hl), ?_⟩
  have key : ∀ {sy la b}, Beside (Placed e' i) e' s (i.maskAt e' s) sy la (.acc b) → l ∉ b.fp := by
    intro sy la b hb hl
    rcases hb with hb | ⟨-, -, hb, -⟩
    · exact hP (hb _ hl)
    · rw [hb, List.mem_singleton] at hl; exact hM _ _ hl.symm
  intro st hst b hb
  rw [e] at hst
  rcases List.mem_append.1 hst with hst | hst
  · rcases List.mem_append.1 hst with hst | hst
    · exact key (h1 st hst _ hb)
    · rcases hs with rfl | ⟨x, ord, told, rfl⟩
      · cases hst
      · cases ord <;> simp [syncEvs, meetEv] at hst <;> rcases hst with rfl | rfl <;> simp at hb <;> subst hb <;> intro hl <;> simp at hl <;> exact hM _ _ hl.symm
  · exact key (h2 st hst _ hb)

theorem no_locate {w : Win} {al v : Nat} {κ : Option Nat} {l : Front.Loc} (hl : (env k t).locate w al v = some (κ, l)) : Realizable.Layout.Data w l := by
  rw [env_locate] at hl
  obtain ⟨l0, h1, h2⟩ := Option.map_eq_some_iff.1 hl
  obtain rfl : l0 = l := congrArg Prod.snd h2
  exact Realizable.Layout.locate h1

include h
theorem free_bar (hi : isBar i = false) (ht : Took (env k t) s i r s') (κ : Option Nat) (c : Nat) (n : BarId) : Free r (κ, .bar c n) := by
  obtain ⟨told, pick, ht⟩ := ht
  rw [← numb_step hi] at ht
  refine free_of (e' := numb (env k t)) (h.pair t) (h.no_multi (t := t)) ht (fun {wr} => ?_) fun m n => by rw [show (numb (env k t)).meet m n = (env k t).meet m n from rfl, env_meet]; simp
  rintro (⟨w, al, v, hl, -⟩ | ⟨b, hl⟩ | ⟨m, hl⟩ | hl | hl)
  · exact (no_locate (k := k) (t := t) hl).not_bar
  · rw [show (numb (env k t)).bar b = (env k t).round 0 from rfl, env_round] at hl; simp at hl
  · rw [show (numb (env k t)).round m = (env k t).round m from rfl, env_round] at hl; simp at hl
  · rw [show (numb (env k t)).alloc = (env k t).alloc from rfl, h.alloc] at hl; simp at hl
  · rw [show (numb (env k t)).wg = (env k t).wg from rfl, env_wg] at hl; simp at hl

theorem free_alloc (hi : isAlloc i = false) (ht : Took (env k t) s i r s') (κ : Option Nat) (c n : Nat) : Free r (κ, .alloc c n) := by
  obtain ⟨told, pick, ht⟩ := ht
  rw [← dry_step hi] at ht
  refine free_of (e' := dry (env k t)) (h.pair t) (h.no_multi (t := t)) ht (fun {wr} => ?_) fun m n => by rw [show (dry (env k t)).meet m n = (env k t).meet m n from rfl, env_meet]; simp
  rintro (⟨w, al, v, hl, -⟩ | ⟨b, hl⟩ | ⟨m, hl⟩ | hl | hl)
  · have := no_locate (k := k) (t := t) hl
    simp [Realizable.Layout.Data, Realizable.Cell, Realizable.Byte] at this
  · rw [show (dry (env k t)).bar b = (env k t).bar b from rfl, env_bar] at hl; simp at hl
  · rw [show (dry (env k t)).round m = (env k t).round m from rfl, env_round] at hl; simp at hl
  · cases hl
  · rw [show (dry (env k t)).wg = (env k t).wg from rfl, env_wg] at hl; simp at hl

omit h in
/-- What holds of a line's record holds where the line fails. -/
theorem next_of {P : StepOut Loc → Prop} (h0 : P ⟨[], []⟩) (hf : ∀ {r}, P r → P r.fail) {g : Guard Nat} (hc : (env k t).code[s.pc]? = some (g, i)) (hn : Next (env k t) s r s') (hP : ∀ {s r s'}, Took (env k t) s i r s' → P r) : P r := by
  have key : ∀ {s1 q z'}, Valid (env k t) s1 q z' → s1.pc = s.pc → P q := by
    intro s1 q z' hv hp
    unfold Valid at hv
    rw [hp, hc] at hv
    rcases post_of_step hv with ⟨_, told, pick, hs⟩ | ⟨_, rfl, _⟩
    · exact hP ⟨told, pick, hs⟩
    · exact h0
  rcases hn with hv | hv
  · exact key hv rfl
  · cases hv with
    | error => exact hf h0
    | unset _ _ fill does _ => exact hf (key does rfl)

omit h in
theorem Free.fail {l : Loc} (h : Free r l) : Free r.fail l := by
  refine ⟨h.1, fun st' hs b hb => ?_⟩
  rcases List.mem_append.1 hs with hs | hs
  · exact h.2 st' hs b hb
  · rw [List.mem_singleton] at hs; subst hs; simp at hb

/-- The lines at barrier 0; no other barrier's line is for it. -/
def meetsAll (p : Nat) : Bool := Nat.beq p 462 || Nat.beq p 4179

omit h in
theorem bars_ok : ((List.range 4188).all fun p => match line p with
    | (none, .bar (.imm b) (.imm n) .sync) => Nat.blt b 16 && Nat.blt n (2 ^ 32) && Nat.beq (n % 32) 0 && (Nat.beq b 0 == meetsAll p) && (!meetsAll p || Nat.beq n 0)
    | (_, .bar ..) => false
    | _ => !meetsAll p) = true := by decide +kernel

/-- **What a line does at barrier 0**: nothing, or it is one of the two there and its thread arrives and waits. -/
theorem at_bar {rs : List (StepOut Loc)} {st : Nat → State} (T : Tape (env k t) rs st) {i : Nat} (hr : rs[i]? = some r) :
    (∀ κ c, Free r (κ, .bar c 0)) ∨
    meetsAll (st i).pc = true ∧ ∃ ins u1 v1 u v, r = ⟨met k t (st i) 0 false ins u1 v1 ++ [[.acc ⟨[k.own (.bar t.1.val 0)], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 768 1) none u⟩],
      [.acc ⟨[k.own (.bar t.1.val 0)], .read (.strong .acquire .cta) (.wait (.past u.phase)) v⟩]], []⟩ := by
  have hn := T.next hr
  generalize st (i + 1) = z at hn
  obtain ⟨⟨g, i0⟩, hc⟩ := next_line hn
  obtain ⟨hl, hf⟩ := h.coded t _ _ hc
  have hlt := (List.getElem?_eq_some_iff.1 hc).1
  have hb := List.all_eq_true.1 bars_ok (st i).pc (List.mem_range.2 (by rw [h.length] at hlt; unfold tlen at hlt; split at hlt <;> omega))
  rw [← hl] at hb
  cases hi : isBar i0 with
  | true =>
    cases i0 <;> first | cases hi; done | skip
    split at hb
    · next b n he =>
      cases he
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hb
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hb
      have M := At.bar h (b := b) (n := n) ⟨⟨_, hc, rfl⟩, rfl, hn⟩ h1 h2 h3
      obtain ⟨-, ins, ⟨-, u1, v1, rest, rfl, u, v, rfl⟩ | ⟨-, rfl⟩⟩ := M
      · by_cases hb0 : b = 0
        · subst hb0
          rw [show Nat.beq 0 0 = true from rfl] at h4
          rw [← h4] at h5
          obtain rfl : n = 0 := by simpa using h5
          exact .inr ⟨h4.symm, ins, u1, v1, u, v, rfl⟩
        · left
          intro κ c
          refine ⟨by simp, ?_⟩
          intro st hs b' hb'
          simp only [met, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl | rfl <;> simp at hb' <;> subst hb' <;> simp <;> intros <;> intro h0 <;> exact hb0 h0
      · left; simp [Free, missed]
    · cases hb
    · next hx => exact (hx _ _ _ _ rfl).elim
  | false => exact .inl fun κ c => next_of (P := (Free · _)) (by simp [Free]) Free.fail hc hn fun ht => free_bar h hi ht κ c 0

/-- **Whoever fails at a line of barrier 0 goes nowhere**: that line's end is its thread's. -/
theorem stuck_bar {rs : List (StepOut Loc)} {st : Nat → State} (T : Tape (env k t) rs st) {i : Nat} (hr : rs[i]? = some r) (hp : meetsAll (st i).pc = true) (hi : i + 1 < rs.length) :
    ∃ ins u1 v1 u v, r = ⟨met k t (st i) 0 false ins u1 v1 ++ [[.acc ⟨[k.own (.bar t.1.val 0)], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 768 1) none u⟩],
      [.acc ⟨[k.own (.bar t.1.val 0)], .read (.strong .acquire .cta) (.wait (.past u.phase)) v⟩]], []⟩ := by
  have hn := T.next hr
  obtain ⟨⟨g, i0⟩, hc⟩ := next_line hn
  obtain ⟨hl, hf⟩ := h.coded t _ _ hc
  have hlt := (List.getElem?_eq_some_iff.1 hc).1
  have hb := List.all_eq_true.1 bars_ok (st i).pc (List.mem_range.2 (by rw [h.length] at hlt; unfold tlen at hlt; split at hlt <;> omega))
  rw [← hl, hp] at hb
  split at hb
  · next b n he =>
    cases he
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, beq_iff_eq, Bool.or_eq_true, Bool.not_true, Bool.false_eq_true, false_or] at hb
    obtain ⟨⟨-, rfl⟩, rfl⟩ := hb
    have A : At (env k t) (st i) (.bar (.imm 0) (.imm 0) .sync) [0, 0] r (st (i + 1)) := ⟨⟨_, hc, rfl⟩, rfl, hn⟩
    have hw : weight (env k t) = 1 := by unfold weight; rw [h.peers t]; simp
    have hs : ∀ told pick, (Instr.bar (.imm 0) (.imm 0) .sync).step (env k t) (st i) told pick = meetStep (env k t) (st i) (.bar (.imm 0) (.imm 0) .sync) 0 false told pick (barEvs (k.own (.bar t.1.val 0)) (0, none) 0 768 1 true (told.own 2) (told.own 3)) (some (st i)) (ArgOk 0 told.ins) := by
      intro told pick
      have e : (BarForm.sync != (BarForm.arrive : BarForm Nat)) = true := rfl
      have hid : (st i).barId (env k t) (.imm 0) = some 0 := rfl
      have hv : ∀ s : State, s.val (env k t) (.imm 0) = some 0 := fun _ => rfl
      have hc : (env k t).barCount 0 true = some 768 := by simp [Env.barCount, h.ctaSize t]
      simp only [Instr.step, hid, hv, Nat.zero_mod, e, hc, hw, env_bar, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl
    obtain ⟨told, pick, h1⟩ := A.took ⟨told0, .all, _, _, by
      rw [hs]; simp only [meetStep, Instr.mask, show (st i).val (env k t) (.imm full) = some full from rfl, show full % 2 ^ 32 = full from rfl, h.names, guard, Option.bind_eq_bind, Option.bind_some, ↓reduceIte, Option.pure_def]; rfl⟩
    rw [hs] at h1
    obtain ⟨-, rfl, h2⟩ := meetStep_read h1
    cases hk : (MeetOk (st i) told.ins && ArgOk 0 told.ins) with
    | true => exact ⟨told.ins, told.own 0, told.own 1, told.own 2, told.own 3, by
        rw [show (Instr.bar (.imm 0) (.imm 0) .sync).maskAt (env k t) (st i) = full from rfl, h.sync]; simp [hk, barEvs]⟩
    | false =>
      exfalso
      obtain ⟨l, h3⟩ := next_line (T.next (List.getElem?_eq_getElem hi))
      have h4 := (List.getElem?_eq_some_iff.1 h3).1
      rw [← h2, hk] at h4
      simp [TState.past, Instr.holds] at h4
  · cases hb
  · cases hb
end

/-! ## How often a thread has come to it -/

def crossed (st : Nat → State) : Nat → Nat
  | 0 => 0
  | i + 1 => crossed st i + if meetsAll (st i).pc then 1 else 0

section
variable {st : Nat → State}
theorem crossed_mono {i j : Nat} (h : i ≤ j) : crossed st i ≤ crossed st j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact ih.trans (Nat.le_add_right _ _)
theorem crossed_lt {i j : Nat} (hi : meetsAll (st i).pc = true) (h : i < j) : crossed st i < crossed st j := by
  have := crossed_mono (st := st) h
  simp only [crossed, hi, ite_true] at this; omega
theorem crossed_inj {i j : Nat} (hi : meetsAll (st i).pc = true) (hj : meetsAll (st j).pc = true) (h : crossed st i = crossed st j) : i = j := by
  rcases Nat.lt_trichotomy i j with h1 | h1 | h1
  · have := crossed_lt hi h1; omega
  · exact h1
  · have := crossed_lt hj h1; omega
theorem crossed_at {n : Nat} : ∀ {i : Nat}, n < crossed st i → ∃ j < i, meetsAll (st j).pc = true ∧ crossed st j = n
  | 0, h => absurd h (Nat.not_lt_zero _)
  | i + 1, h => by
    by_cases h1 : n < crossed st i
    · obtain ⟨j, h2, h3⟩ := crossed_at h1; exact ⟨j, by omega, h3⟩
    · unfold crossed at h
      split at h
      · next h2 => exact ⟨i, Nat.lt_succ_self _, h2, by omega⟩
      · omega
end

/-! ## The word -/

namespace Guide
variable {S : Launches} {X : Run S} (W : Guide X)

/-- A thread's arrival at the word and its wait, as record `i` of its has them. -/
def comes (u : Threads S) (v : Val) : Ev Loc := .acc ⟨[((some u.1.val, .bar u.2.1.val 0) : Loc)], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 768 1) none v⟩
def stays (u : Threads S) (p : Nat) (v : Val) : Ev Loc := .acc ⟨[((some u.1.val, .bar u.2.1.val 0) : Loc)], .read (.strong .acquire .cta) (.wait (.past p)) v⟩

/-- **Who is at the word**: a thread of the block, at one of the two lines. -/
theorem bar_ev {e : X.E} {κ : Fin S.launches.length} {c : Nat} (hl : X.H.In e ((some κ.val, .bar c 0) : Loc)) (hi : ¬X.H.IsInit e) :
    ∃ u i, u.1 = κ ∧ u.2.1.val = c ∧ meetsAll (W.st u i).pc = true ∧ ((∃ v, X.H.ev e = .own u (u, i) 2 (comes u v)) ∨ ∃ p v, X.H.ev e = .own u (u, i) 3 (stays u p v)) := by
  obtain ⟨name, -, -, hn, -⟩ := X.he
  have lone : (sid S).Lone ((some κ.val, .bar c 0) : Loc) := Launches.lone nofun
  cases he : X.H.ev e with
  | init l v => exact (hi ⟨l, v, he⟩).elim
  | unit i0 b =>
    exfalso
    obtain ⟨u, n, v, j, r, b0, -, hr, h5, -, h7⟩ := Prog.unit_name hn he
    obtain ⟨un, h8, h9⟩ := Option.bind_eq_some_iff.1 h5
    unfold Exec.In at hl
    rw [fp_unit he, show b.fp = b0.fp from congrArg Access.fp h7] at hl
    rcases at_bar (X.setup u.1) (W.tape u) hr with h1 | ⟨-, _, _, _, _, _, rfl⟩
    · exact (h1 _ _).1 un (List.mem_of_getElem? h8) b0 (List.mem_of_getElem? h9) (lone.mem.1 hl)
    · simp at h8
  | own u q k x =>
    obtain ⟨n, j, rfl, -, h4⟩ := Prog.own_name hn he
    obtain ⟨r, hr, h5⟩ := Option.bind_eq_some_iff.1 h4
    obtain ⟨st, h6, h7⟩ := Option.bind_eq_some_iff.1 h5
    unfold Exec.In at hl
    rw [fp_own he] at hl
    replace hl := lone.mem.1 hl
    have hx := List.mem_of_getElem? h7
    cases x with
    | acc b =>
      rcases at_bar (X.setup u.1) (W.tape u) hr with h1 | ⟨hp, ins, u1, v1, w, v, rfl⟩
      · exact ((h1 _ _).2 st (List.mem_of_getElem? h6) b hx hl).elim
      · have fin : ((some κ.val, .bar c 0) : Loc) = (some u.1.val, .bar u.2.1.val 0) → u.1 = κ ∧ u.2.1.val = c := fun h => by
          simp only [Prod.mk.injEq, Option.some.injEq, Loc.bar.injEq, and_true] at h; exact ⟨Fin.ext h.1.symm, h.2.symm⟩
        rcases k with _ | _ | _ | _ | k <;> simp [met] at h6 <;> subst h6 <;> simp at hx <;> subst hx <;> replace hl := List.mem_singleton.1 hl
        · exact absurd (congrArg Prod.snd hl) (by simp)
        · exact absurd (congrArg Prod.snd hl) (by simp)
        · obtain ⟨h1, h2⟩ := fin hl; exact ⟨u, n, h1, h2, hp, .inl ⟨_, rfl⟩⟩
        · obtain ⟨h1, h2⟩ := fin hl; exact ⟨u, n, h1, h2, hp, .inr ⟨_, _, rfl⟩⟩
    | meet m o ins =>
      exfalso
      obtain ⟨-, h1⟩ := Warp.next_meets ((W.tape u).next hr)
      obtain ⟨μ, -, h2⟩ := h1 m o ins ⟨k, j, by rw [h6]; exact h7⟩
      obtain rfl := List.mem_singleton.1 hl
      rw [show (S.prog.env u).meet μ _ = _ from env_meet (k := ⟨S, u.1⟩) u.2 μ _] at h2
      exact absurd (congrArg Prod.snd h2) (by simp)
    | _ => cases hl

/-- How often a thread had come to the word before an event of its. -/
noncomputable def turn (e : X.E) : Nat := match X.H.ev e with
  | .own _ r _ _ => crossed (W.st r.1) r.2
  | _ => 0

theorem turn_own {e : X.E} {u : Threads S} {i k : Nat} {x : Ev Loc} (h : X.H.ev e = .own u (u, i) k x) : W.turn e = crossed (W.st u) i := by unfold turn; rw [h]

/-- One event is at each stage of a record that has one place there. -/
theorem same_ev {a b : X.E} {u : Threads S} {i k : Nat} {x y : Ev Loc} (hs : ∀ j z, ownAt X.all u i k j = some z → j = 0) (ha : X.H.ev a = .own u (u, i) k x) (hb : X.H.ev b = .own u (u, i) k y) : a = b := by
  obtain ⟨name, inj, -, hn, -⟩ := X.he
  have one {e z} (he : X.H.ev e = .own u (u, i) k z) : name e = .own u i k 0 := by
    obtain ⟨n, j, eq, hname, ho⟩ := Prog.own_name hn he
    obtain rfl : i = n := congrArg Prod.snd eq
    rw [hname, hs j _ ho]
  exact inj ((one ha).trans (one hb).symm)

/-- A record of a thread that is not its last, at one of the two lines, has the arrival and the wait. -/
theorem came {u : Threads S} {i : Nat} (hp : meetsAll (W.st u i).pc = true) (hi : i + 1 < (X.all u).length) :
    ∃ w v, ownAt X.all u i 2 0 = some (comes u w) ∧ ownAt X.all u i 3 0 = some (stays u w.phase v) := by
  have hr := List.getElem?_eq_getElem (show i < (X.all u).length by omega)
  obtain ⟨ins, u1, v1, w, v, h⟩ := stuck_bar (X.setup u.1) (W.tape u) hr hp hi
  rw [h] at hr
  exact ⟨w, v, by simp [ownAt, hr, met, comes], by simp [ownAt, hr, met, stays]⟩

theorem po_of {a b : X.E} {u : Threads S} {i i' k k' : Nat} {x y : Ev Loc} (ha : X.H.ev a = .own u (u, i) k x) (hb : X.H.ev b = .own u (u, i') k' y) (h : i < i' ∨ i = i' ∧ k < k') : X.H.po a b := by
  obtain ⟨_, _, _, _, hro, _⟩ := X.he
  exact Prog.po_own hro ha hb h
theorem lt_of {a : X.E} {u : Threads S} {i k : Nat} {x : Ev Loc} (ha : X.H.ev a = .own u (u, i) k x) : i < (X.all u).length := by
  obtain ⟨name, -, -, hn, -⟩ := X.he
  obtain ⟨n, j, eq, -, ho⟩ := Prog.own_name hn ha
  obtain rfl : i = n := congrArg Prod.snd eq
  obtain ⟨r, hr, -⟩ := Option.bind_eq_some_iff.1 ho
  exact (List.getElem?_eq_some_iff.1 hr).1

theorem cta_of (u : Threads S) : X.H.cta u = (u.1.val, u.2.1.val) := by
  obtain ⟨_, _, _, _, _, hc, _⟩ := X.he
  rw [hc]; rfl

theorem arrives {κ : Fin S.launches.length} {c : Nat} {u : Threads S} {a : X.E} (ha : X.H.Arrives ((some κ.val, .bar c 0) : Loc) 0 768 1 u a) :
    ∃ i v, u.1 = κ ∧ u.2.1.val = c ∧ meetsAll (W.st u i).pc = true ∧ X.H.ev a = .own u (u, i) 2 (comes u v) := by
  have lone : (sid S).Lone ((some κ.val, .bar c 0) : Loc) := Launches.lone nofun
  obtain ⟨-, -, hl, hi⟩ := BarWord.arr_ev ha
  obtain ⟨r, k, v, he⟩ := ha
  obtain ⟨u', i, h1, h2, h3, ⟨v', h4⟩ | ⟨p, v', h4⟩⟩ := W.bar_ev hl hi
  · obtain rfl : u = u' := (Event.own.inj (he.symm.trans h4)).1
    exact ⟨i, v', h1, h2, h3, h4⟩
  · have := he.symm.trans h4
    simp [stays] at this

open Classical in
/-- **Barrier 0 is a word of the block's 768 threads.** -/
theorem word (κ : Fin S.launches.length) (c : Nat) (hc : c < 148) : X.H.BarWord ((some κ.val, .bar c 0) : Loc) (κ.val, c) 0 768 (fun _ => 1) W.turn := by
  have lone : (sid S).Lone ((some κ.val, .bar c 0) : Loc) := Launches.lone nofun
  have at2 {u : Threads S} {i : Nat} {e : X.E} {k : Nat} {z : Ev Loc} (h : X.H.ev e = .own u (u, i) k z) (hz : (∃ v, z = comes u v) ∨ ∃ p v, z = stays u p v) : ∀ j z', ownAt X.all u i k j = some z' → j = 0 := by
    intro j z' h1
    obtain ⟨name, -, -, hn, -⟩ := X.he
    obtain ⟨n, j', eq, -, h2⟩ := Prog.own_name hn h
    obtain rfl : i = n := congrArg Prod.snd eq
    obtain ⟨r, hr, h3⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨st, h4, h5⟩ := Option.bind_eq_some_iff.1 h3
    unfold ownAt at h2
    rw [hr, Option.bind_some, h4, Option.bind_some] at h2
    rcases at_bar (X.setup u.1) (W.tape u) hr with h6 | ⟨hp, ins, u1, v1, w, v, rfl⟩
    · exfalso
      rcases hz with ⟨v, rfl⟩ | ⟨p, v, rfl⟩ <;> exact (h6 _ _).2 st (List.mem_of_getElem? h4) _ (List.mem_of_getElem? h2) (List.mem_singleton_self _)
    · rcases k with _ | _ | _ | _ | k <;> simp [met] at h4 <;> subst h4
      · rcases hz with ⟨v, rfl⟩ | ⟨p, v, rfl⟩ <;> rcases j' with _ | _ | j' <;> simp [comes, stays] at h2
      · rcases hz with ⟨v, rfl⟩ | ⟨p, v, rfl⟩ <;> rcases j' with _ | j' <;> simp [comes, stays] at h2
      all_goals (rcases j with _ | j; · rfl) <;> simp at h5
  refine ⟨?_, ?_, ⟨Finset.univ.sup (fun u => (X.all u).length), ?_⟩, ?_, ?_, fun _ _ => Nat.one_pos, ?_⟩
  · rintro w ⟨l, v, he⟩ hl
    unfold Exec.In at hl
    rw [show X.H.fp w = [l] by simp [Exec.fp, he], List.mem_singleton] at hl
    subst hl
    rw [show X.H.wv w = v by simp [Exec.wv, he], X.he.initial_value he]
    change ((some κ.val).bind (S.launches[·]?)).elim Val.leftover (fun g => g.ℓ.init g.d (.bar c 0)) = _
    rw [show (some κ.val).bind (S.launches[·]?) = some S.launches[κ] from List.getElem?_eq_getElem κ.isLt]; rfl
  · intro e hl hi
    obtain ⟨u, i, rfl, rfl, -, ⟨v, h⟩ | ⟨p, v, h⟩⟩ := W.bar_ev hl hi
    · exact ⟨u, cta_of u, .inl ⟨_, _, _, h⟩⟩
    · exact ⟨u, cta_of u, .inr ⟨_, _, _, _, h⟩⟩
  · intro u a ha
    obtain ⟨i, v, -, -, hp, he⟩ := W.arrives ha
    rw [W.turn_own he]
    have h1 : ∀ i, crossed (W.st u) i ≤ i := fun i => by induction i with | zero => exact Nat.le_refl _ | succ i ih => unfold crossed; split <;> omega
    exact lt_of_lt_of_le (lt_of_le_of_lt (h1 i) (lt_of he)) (Finset.le_sup (f := fun u => (X.all u).length) (Finset.mem_univ u))
  · intro u a b ha hb h
    obtain ⟨i, v, -, -, hp, he⟩ := W.arrives ha
    obtain ⟨j, w, -, -, hq, hf⟩ := W.arrives hb
    rw [W.turn_own he, W.turn_own hf] at h
    obtain rfl := crossed_inj hp hq h
    exact same_ev (at2 he (.inl ⟨_, rfl⟩)) he hf
  · intro u a ha h0
    obtain ⟨i, v, rfl, rfl, hp, he⟩ := W.arrives ha
    rw [W.turn_own he] at h0 ⊢
    obtain ⟨j, hj, h1, h2⟩ := crossed_at (st := W.st u) (i := i) (n := crossed (W.st u) i - 1) (by omega)
    have hi := lt_of he
    obtain ⟨w, v', h3, h4⟩ := W.came h1 (by omega)
    obtain ⟨a', ha'⟩ := X.back he (.inl hj) h3
    obtain ⟨b, hb⟩ := X.back he (.inl hj) h4
    refine ⟨a', b, ⟨_, _, _, ha'⟩, ?_, ?_, ?_, ?_⟩
    · rw [W.turn_own ha']; omega
    · rw [show X.H.rv a' = w by simp [Exec.rv, Exec.acc?, ha', Op.rv?, comes]]; exact ⟨_, _, _, hb⟩
    · exact po_of ha' hb (.inr ⟨rfl, by decide⟩)
    · exact po_of hb he (.inl hj)
  · let into := fun v : Fin S.launches[κ].ℓ.nthreads => (⟨κ, ⟨c, by rw [(X.setup κ).nctas]; exact hc⟩, v⟩ : Threads S)
    have inj : Function.Injective into := fun _ _ he => Fin.ext (congrArg (fun u : Threads S => u.2.2.val) he)
    refine (Finset.sum_congr (s₂ := Finset.univ.image into) ?_ fun _ _ => rfl).trans ?_
    · ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, cta_of]
      constructor
      · rcases u with ⟨κ', c', i⟩
        intro he
        obtain ⟨hk, hb⟩ := Prod.mk.inj he
        obtain rfl : κ' = κ := Fin.ext hk
        exact ⟨i, congrArg (fun c' => (⟨κ', c', i⟩ : Threads S)) (Fin.ext hb.symm)⟩
      · rintro ⟨u, rfl⟩; rfl
    rw [Finset.sum_image inj.injOn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, show S.launches[κ].ℓ.nthreads = 768 from (X.setup κ).nthreads]; rfl

/-- **What the barrier orders**: a thread that has passed it `n + 1` times has returned from a wait `q` there, before which each thread of its block has arrived, `n` times past already; what that one did till then is before `q`. -/
theorem opened {u : Threads S} {e : X.E} {i k : Nat} {z : Ev Loc} (he : X.H.ev e = .own u (u, i) k z) {n : Nat} (hn : n < crossed (W.st u) i) :
    ∃ g < i, meetsAll (W.st u g).pc = true ∧ crossed (W.st u) g = n ∧ ∃ q v, X.H.ev q = .own u (u, g) 3 (stays u n v) ∧
      ∀ v : Threads S, v.1 = u.1 → v.2.1.val = u.2.1.val → ∃ g' a w, meetsAll (W.st v g').pc = true ∧ crossed (W.st v) g' = n ∧ X.H.ev a = .own v (v, g') 2 (comes v w) ∧ X.H.Sync a q ∧
        ∀ {x : X.E} {i' k' : Nat} {y : Ev Loc}, X.H.ev x = .own v (v, i') k' y → i' < g' → X.H.tcgen05 x = false → X.H.BasePath x q := by
  obtain ⟨g, h1, h2, h3⟩ := crossed_at hn
  have hi := lt_of he
  obtain ⟨w, v, h4, h5⟩ := W.came h2 (by omega)
  obtain ⟨a, ha⟩ := X.back he (.inl h1) h4
  obtain ⟨q, hq⟩ := X.back he (.inl h1) h5
  have B := W.word u.1 u.2.1.val ((X.setup u.1).cta u.2)
  have lone : (sid S).Lone ((some u.1.val, .bar u.2.1.val 0) : Loc) := Launches.lone nofun
  have hp := B.phase X.ha (t := u) (a := a) ⟨_, _, _, ha⟩
  rw [W.turn_own ha, h3, show X.H.rv a = w by simp [Exec.rv, Exec.acc?, ha, Op.rv?, comes]] at hp
  rw [hp] at hq
  refine ⟨g, h1, h2, h3, q, v, hq, fun v hv hc => ?_⟩
  have hw : X.H.WaitsOn ((some u.1.val, .bar u.2.1.val 0) : Loc) n u q := ⟨_, _, _, hq⟩
  obtain ⟨b, hb, hb'⟩ := B.arrived X.ha hw v (by rw [cta_of]; exact Prod.ext (congrArg Fin.val hv) hc)
  obtain ⟨g', w', -, -, h6, h7⟩ := W.arrives hb
  rw [W.turn_own h7] at hb'
  have hs := B.sync X.ha hb hw (by rw [W.turn_own h7, hb'])
  refine ⟨g', b, w', h6, hb', h7, hs, fun hx hlt ht => ?_⟩
  exact (CausalPo.ordinary (po_of hx h7 (.inl hlt)) ht (by simp [Exec.tcgen05, h7, comes])).base.trans (hs.base (not_restrictedFence_acc h7) (not_restrictedFence_acc hq))
end Guide
end Lachesis.MegaMhc
