import Kernels.MegaMhc.Drained
import Kernels.MegaMhc.Stored

/-! # The phases of the mbarriers

What counts at an mbarrier, wherever it is, is an arrival that the plan of the block's words has (`Ways.arrival`): only a line with a mark can count at one. So no phase opens before a wait has returned from the one before it (`Run.phases`). -/

namespace Lachesis.MegaMhc
open Front Flow Exec

/-- Whether an operation counts at an mbarrier. -/
private def counts {R : Type} {p : Perf} : Op R p → Bool
  | .rmw _ (.mb ..) .. | .rmw _ .mbInc .. => true
  | _ => false
/-- Whether a record has such an operation. -/
private def Stirs {L : Type} (r : StepOut L) : Prop := (∃ us ∈ r.unit, ∃ b ∈ us, counts b.op = true) ∨ ∃ st ∈ r.own, ∃ b, Ev.acc b ∈ st ∧ counts b.op = true
/-- Whether a line may count at an mbarrier. -/
private def stirring : Instr Nat → Bool
  | .arrive .. | .commit .. | .cpBulk _ _ _ _ _ (some _) .. => true
  | _ => false

set_option maxRecDepth 100000 in
private theorem stirs_all : (Tag.all.all fun t => t.log.items.all fun it => !stirring (lines it.pc).2 || it.mark.elim false (·.k.brings)) = true := by decide +kernel
private theorem Tag.stirs {t : Tag} (h : t.ok = true) {it : Item} (hi : it ∈ t.log.items) (hs : stirring (lines it.pc).2 = true) : ∃ m, it.mark = some m ∧ m.k.brings = true := by
  have := List.all_eq_true.1 (List.all_eq_true.1 stirs_all t (Tag.mem_all t h)) it hi
  rw [hs] at this
  cases hm : it.mark with
  | none => rw [hm] at this; cases this
  | some m => rw [hm] at this; exact ⟨m, rfl, this⟩

variable {L : Type} {e : Env Nat L} {s s' : State} {r : StepOut L} {i : Instr Nat}
private theorem Stirs.of_fail (h : Stirs r.fail) : Stirs r := by
  rcases h with h | ⟨st, h1, b, h2, h3⟩
  · exact .inl h
  · rcases List.mem_append.1 h1 with h1 | h1
    · exact .inr ⟨st, h1, b, h2, h3⟩
    · rw [List.mem_singleton] at h1; subst h1; simp at h2


/-- An own record without such an operation. -/
private def Calm (st : List (Ev L)) : Prop := ∀ b, Ev.acc b ∈ st → counts b.op = false
private theorem calm_own {l : List (List (Ev L))} (h : ∀ st ∈ l, Calm st) : ¬Stirs (⟨l, []⟩ : StepOut L) := by
  rintro (⟨_, h1, -⟩ | ⟨st, h1, b, h2, h3⟩)
  · cases h1
  · rw [h st h1 b h2] at h3; cases h3

private theorem meet_calm {x : Nat} {ord ok : Bool} {told : Lachesis.Told} {pick : Pick} {rest : List (List (Ev L))} {s0 : Option State} (h : meetStep e s i x ord told pick rest s0 ok = some (r, s')) (hr : ∀ st ∈ rest, Calm st) : ¬Stirs r := by
  obtain ⟨-, h, -⟩ := meetStep_read h
  have key : ∀ m, ¬Stirs (if MeetOk s told.ins && ok then ⟨syncEvs e s m x ord told ++ rest, []⟩ else ⟨[[meetEv e s m x told.ins]], []⟩ : StepOut L) := by
    intro m
    split
    · refine calm_own fun st h1 b h2 => ?_
      rcases List.mem_append.1 h1 with h1 | h1
      · cases ord <;> simp [syncEvs, meetEv] at h1 <;> rcases h1 with rfl | rfl <;> simp at h2 <;> simp [h2, counts]
      · exact hr st h1 b h2
    · refine calm_own fun st h1 b h2 => ?_
      rw [List.mem_singleton] at h1; subst h1; simp [meetEv] at h2
  subst h
  intro H
  refine key (i.maskAt e s) ?_
  dsimp only at H
  generalize (if MeetOk s told.ins && ok then (⟨syncEvs e s (i.maskAt e s) x ord told ++ rest, []⟩ : StepOut L) else ⟨[[meetEv e s (i.maskAt e s) x told.ins]], []⟩) = r0 at H ⊢
  generalize (if MeetOk s told.ins && ok then s0 else none) = s1 at H
  cases s1 with
  | none => exact H.of_fail
  | some => exact H

private theorem issue_calm {x : Nat} {told : Lachesis.Told} {pick : Pick} {c : AsyncOp} {u : List (Access L Nat .unit)} {s0 : State} (h : tcIssue e s i x told pick c u s0 = some (r, s')) (hu : ∀ b ∈ u, counts b.op = false) : ¬Stirs r := by
  simp only [tcIssue, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨r0, s1⟩, h, rfl, -⟩ := h
  have := meet_calm h (by simp)
  rintro (⟨_, h1, b, h2, h3⟩ | ⟨st, h1, b, h2, h3⟩)
  · rw [List.mem_singleton] at h1; subst h1; rw [hu b h2] at h3; cases h3
  · rcases List.mem_cons.1 h1 with rfl | h1
    · simp at h2
    · exact this (.inr ⟨st, h1, b, h2, h3⟩)

private theorem wait_calm (la : L) (blk : Bool) (c : Cond) (w : Val) : ∀ st ∈ e.peerWait la blk c w, Calm st := by
  unfold Env.peerWait; split <;> simp [Calm, counts]

private theorem Stirs.of_unit {o : List (List (Ev L))} {us : List (List (Access L Nat .unit))} (h : Stirs (⟨o, us⟩ : StepOut L)) (ho : ∀ st ∈ o, Calm st) : ∃ u ∈ us, ∃ b ∈ u, counts b.op = true := by
  rcases h with h | h
  · exact h
  · exact (calm_own ho (.inr h)).elim

/-- A line that names none counts at none. -/
private theorem calm (ha : aimed i = true) (hs : stirring i = false) (ht : Took e s i r s') : ¬Stirs r := by
  obtain ⟨told, pick, ht⟩ := ht
  cases i
  all_goals first
    | (cases ha)
    | (cases hs)
    | skip
  case cpBulk dw sw dst src sz mb cm g =>
    obtain rfl : mb = none := by cases mb with | none => rfl | some => cases hs
    have own : ∀ st ∈ r.own, Calm st := by
      obtain ⟨⟨rest, h1, h2⟩, -⟩ := cpBulk_own ht
      rw [h1]
      intro st h3 b h4
      rcases List.mem_cons.1 h3 with rfl | h3
      · simp at h4
      · rw [h2 st h3] at h4; simp at h4
    intro H
    obtain ⟨u, h1, b, h2, h3⟩ := H.of_unit own
    rcases bulk_access ht h1 h2 with ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ | ⟨_, _, _, -, -, ⟨_, _, _, _, h, -⟩ | ⟨-, h | ⟨_, _, _, _, h, -⟩⟩⟩
    · cases h3
    · cases h3
    · cases h
    · rw [h] at h3; cases h3
    · rw [h] at h3; cases h3
  case mma =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨_, -, _, -, _, -, _, -, us, hu, rfl, -⟩ := ht
    intro H
    obtain ⟨u, h1, b, h2, h3⟩ := H.of_unit (by simp [Calm])
    obtain ⟨_, -, h4⟩ := mapM_mem hu u h1
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h4
    obtain ⟨_, -, _, -, _, -, rfl⟩ := h4
    rcases List.mem_append.1 h2 with h2 | h2
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 h2; cases h3
    · split at h2
      · cases h2
      · rw [List.mem_singleton] at h2; subst h2; cases h3
  case redAsync sem k o a b mb =>
    obtain rfl : mb = none := by cases mb with | none => rfl | some => cases ha
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq, Option.mapM_none] at ht
    obtain ⟨_, -, _, -, _, -, _, -, _, rfl, rfl, -⟩ := ht
    simp [Stirs, counts]
  case tcLd =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨_, -, _, -, ht⟩ := ht
    exact issue_calm ht (by simp [counts])
  case tcSt =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨_, -, _, -, _, -, ht⟩ := ht
    exact issue_calm ht (by simp [counts])
  case dealloc =>
    simp only [Instr.step, tcStep, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨_, -, _, -, _, -, _, -, ht⟩ := ht
    split at ht
    · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ht
      obtain ⟨_, ⟨_, -, rfl⟩, ht⟩ := ht
      refine meet_calm ht fun st h => (List.mem_append.1 h).elim (fun h => ?_) (wait_calm _ _ _ _ st)
      rw [List.mem_singleton] at h; subst h; simp [Calm, counts]
    · exact meet_calm ht fun st h => wait_calm _ _ _ _ st (by simpa using h)
  case bar b n f =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    obtain ⟨_, -, _, -, _, -, ht⟩ := ht
    have key : ∀ l k x n w wt u v, ∀ st ∈ barEvs (L := L) l k x n w wt u v, Calm st := by
      intro l k x n w wt u v st h
      unfold barEvs at h
      rcases List.mem_append.1 h with h | h
      · rw [List.mem_singleton] at h; subst h; simp [Calm, counts]
      · split at h
        · rw [List.mem_singleton] at h; subst h; simp [Calm, counts]
        · cases h
    cases f <;> simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ht
    all_goals first
      | (obtain ⟨_, ⟨_, -, rfl⟩, ht⟩ := ht; exact meet_calm ht (key _ _ _ _ _ _ _ _))
      | (obtain ⟨_, rfl, ht⟩ := ht; exact meet_calm ht (key _ _ _ _ _ _ _ _))
      | (obtain ⟨_, -, _, rfl, ht⟩ := ht; exact meet_calm ht (key _ _ _ _ _ _ _ _))
  all_goals simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ht
  all_goals first
    | (obtain ⟨rfl, -⟩ := ht; simp [Stirs, counts])
    | (obtain ⟨_, -, rfl, -⟩ := ht; simp [Stirs, counts])
    | (obtain ⟨_, -, _, -, rfl, -⟩ := ht; simp [Stirs, counts])
    | (obtain ⟨_, -, _, -, _, -, rfl, -⟩ := ht; simp [Stirs, counts])
    | (obtain ⟨_, -, _, -, _, -, _, -, rfl, -⟩ := ht; simp [Stirs, counts])
    | (exact meet_calm ht (by simp [Calm, counts]))
    | (obtain ⟨_, -, ht⟩ := ht; exact meet_calm ht (by simp [Calm, counts]))
    | (obtain ⟨_, -, _, -, ht⟩ := ht; exact meet_calm ht (by simp [Calm, counts]))
    | (obtain ⟨_, -, _, -, _, -, ht⟩ := ht; exact meet_calm ht (by simp [Calm, counts]))
    | (obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, rfl, -⟩ := ht; simp [Stirs, counts])

/-- Nor does the allocation. -/
private theorem calm_alloc {a n : Src Nat} (ht : Took e s (.alloc a n) r s') : ¬Stirs r := by
  obtain ⟨told, pick, ht⟩ := ht
  simp only [Instr.step, tcStep, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, ht⟩ := ht
  have key : ∀ {x : Nat} {ok : Bool} {rest : List (List (Ev L))} {last : Ev L}, last = .acc ⟨[e.meet full s.meets], .read .weak (.wait (.reached (e.peers full + 1))) (told.own 6)⟩ → (∀ st ∈ rest, Calm st) →
      meetStep e s (.alloc a n) x false told pick (rest ++ [[last]]) (some s) ok = some (r, s') → ¬Stirs r := by
    rintro x ok rest _ rfl hr h
    refine meet_calm h fun st h => (List.mem_append.1 h).elim (hr st) fun h => ?_
    rw [List.mem_singleton] at h; subst h; simp [Calm, counts]
  split at ht
  · split at ht
    · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ht
      obtain ⟨_, rfl, ht⟩ := ht
      refine key rfl ?_ ht
      cases e.pair <;> simp [Calm, counts]
    · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ht
      obtain ⟨_, ⟨_, -, _, -, rfl⟩, ht⟩ := ht
      refine key rfl ?_ ht
      cases e.pair <;> by_cases h : pick.num 1 = 0 <;> simp [Calm, counts, h]
  · exact key rfl (rest := []) nofun ht

variable {S : Launches} {X : Run S}
/-- **What counts at an mbarrier is an arrival of a word of the block.** -/
theorem Ways.arrival (W : Ways X) {a : X.E} (h : X.H.mbUpdate a) : ∃ w, W.ringP.Arr w a := by
  -- the step whose record has it
  obtain ⟨u, i, k, z, i0, r, h0, hr, hs, hw⟩ : ∃ (u : Threads S) (i k : Nat) (z : Ev Loc) (i0 : X.E) (r : Rec), X.H.ev i0 = .own u (u, i) k z ∧ (X.all u)[i]? = some r ∧ Stirs r ∧
      ∀ l, ((∀ us ∈ r.unit, ∀ b ∈ us, counts b.op = true → l ∈ b.fp) ∧ ∀ st ∈ r.own, ∀ b, Ev.acc b ∈ st → counts b.op = true → l ∈ b.fp) → X.H.In a ((sid S).byte l) := by
    have hu : ∃ q : Upd, X.H.upd? a = some q ∧ ((∃ arr tx, q = .mb arr tx) ∨ q = .mbInc) := by
      rcases h with ⟨_, _, h⟩ | h
      exacts [⟨_, h, .inl ⟨_, _, rfl⟩⟩, ⟨_, h, .inr rfl⟩]
    obtain ⟨q, hu, hq⟩ := hu
    cases he : X.H.ev a with
    | init l v => simp [Exec.upd?, Exec.acc?, he] at hu
    | own u r j x =>
      obtain ⟨name, -, hn⟩ := X.named
      obtain ⟨i, n, h3, -⟩ := Prog.own_name hn he
      cases h3
      obtain ⟨rc, n, hr, h3⟩ := Run.own_pos he
      obtain ⟨st, h4, h5⟩ := Option.bind_eq_some_iff.1 h3
      cases x with
      | acc b =>
        have hc : counts b.op = true := by
          rcases b with ⟨fp, op⟩
          cases op <;> simp [Exec.upd?, Exec.acc?, he, Op.mapR] at hu
          subst hu
          rcases hq with ⟨_, _, rfl⟩ | rfl <;> rfl
        refine ⟨u, i, j, _, a, rc, he, hr, .inr ⟨st, List.mem_of_getElem? h4, b, List.mem_of_getElem? h5, hc⟩, fun l hl => ?_⟩
        unfold Exec.In
        rw [fp_own he]
        exact List.mem_map_of_mem (hl.2 st (List.mem_of_getElem? h4) b (List.mem_of_getElem? h5) hc)
      | _ => simp [Exec.upd?, Exec.acc?, he] at hu
    | unit i0 b =>
      obtain ⟨u, i, n, j, r, b0, z, name, hr, h3, h4, h5, h6, -, -⟩ := Run.unit_pos he
      obtain ⟨st, h7, h8⟩ := Option.bind_eq_some_iff.1 h3
      injection h6 with h6 h9
      have hc : counts b0.op = true := by
        rcases b with ⟨fp, op⟩
        rcases b0 with ⟨fp0, op0⟩
        cases op <;> simp [Exec.upd?, Exec.acc?, he] at hu
        subst hu
        cases op0 <;> simp [Op.mapR] at h9
        obtain ⟨-, rfl, -⟩ := h9
        rcases hq with ⟨_, _, rfl⟩ | rfl <;> rfl
      refine ⟨u, i, 0, z, i0, r, h4, hr, .inl ⟨st, List.mem_of_getElem? h7, b0, List.mem_of_getElem? h8, hc⟩, fun l hl => ?_⟩
      unfold Exec.In
      rw [fp_unit he, h6]
      exact List.mem_map_of_mem (hl.1 st (List.mem_of_getElem? h7) b0 (List.mem_of_getElem? h8) hc)
  obtain ⟨j, x, hx, it, hit, hio, hI⟩ := W.of_event u h0
  have hok := W.tag_ok u hx
  have hst : stirring (lines it.pc).2 = true := by
    by_contra hn
    rcases next_did ((W.tape u).next hr) with ⟨R, q, z, g, i0, hR, hc, ht, h4, h5⟩ | ⟨h4, h5⟩
    swap
    · rcases hs with ⟨_, h, -⟩ | ⟨st, h, b, h', -⟩
      · rw [h4] at h; cases h
      · rw [h5 _ h] at h'; simp at h'
    have hq : Stirs q := by
      rcases hs with ⟨us, h, h'⟩ | ⟨st, h, b, h', h6⟩
      · exact .inl ⟨us, h4 ▸ h, h'⟩
      · rcases h5 _ h with h5 | h5
        · exact .inr ⟨st, h5, b, h', h6⟩
        · rw [h5] at h'; simp at h'
    obtain ⟨hl, hf⟩ := (X.setup u.1).coded u.2 _ _ hc
    have hlt := (List.getElem?_eq_some_iff.1 hc).1
    rw [hI.pc] at hl hlt
    have hlt : it.pc < tlen + 2 := by rw [(X.setup u.1).length] at hlt; split at hlt <;> omega
    have ha := all_aim (p := it.pc) hlt
    have hl' : (lines it.pc).2 = i0 := by rw [← line_lines hlt, ← hl]
    rw [hl'] at hn
    unfold aimOk at ha
    rw [Bool.or_eq_true, Nat.beq_eq] at ha
    rcases ha with ha | ha
    · obtain ⟨_, _, h⟩ : ∃ a b, (lines it.pc).2 = .alloc a b := by rw [ha]; exact ⟨_, _, rfl⟩
      obtain rfl := hl'.symm.trans h
      exact calm_alloc ht hq
    · rw [← hl, Bool.and_eq_true, Bool.and_eq_true] at ha
      exact calm ha.1.1 (by simpa using hn) ht hq
  obtain ⟨m, hm, hb⟩ := Tag.stirs hok hit hst
  have hmem := (Tag.mark_mem hok).2 ⟨it, hit, hm⟩
  have M : W.Marks u i m := ⟨j, x, hx, hmem, by rw [Item.mark_o hm (Tag.mark_in hok hmem).2]; exact hio⟩
  have R := W.mark_rec u M hr (Run.here h0)
  have hwd := W.marks_word u M
  obtain ⟨o, h1, -, -, h2, h3⟩ := word_at hwd
  have hin : X.H.In a (sm ⟨S, u.1⟩ u.2.1 o) := by
    have h4 : sm ⟨S, u.1⟩ u.2.1 o ∈ wd ⟨S, u.1⟩ u.2.1 m.a := mem_wd.2 ⟨rfl, by omega, by omega⟩
    rw [← byte_sm (k := ⟨S, u.1⟩)]
    refine hw _ ?_
    obtain ⟨o1, x1, k1⟩ := m
    cases k1 with
    | init => cases hb
    | hop => cases hb
    | arr => obtain ⟨v, rfl⟩ := R; simpa using fun _ => h4
    | com => obtain ⟨v, rfl⟩ := R; simpa [Access.signal] using fun _ => h4
    | cp b =>
      obtain ⟨ls, ld, lf, v, w, rfl, -⟩ := R
      refine ⟨fun us hus b hb' hc => ?_, by simp [tileRec]⟩
      simp only [tileRec, List.mem_singleton] at hus; subst hus
      rcases List.mem_append.1 hb' with hb' | hb'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
        rcases hb' with rfl | rfl | rfl
        · cases hc
        · cases hc
        · exact h4
      · split at hb'
        · cases hb'
        · rw [List.mem_singleton] at hb'; subst hb'; cases hc
  have hu : ∃ q p s b v, X.H.acc? a = some ⟨p, .rmw s q b v⟩ := by
    have : ∃ q, X.H.upd? a = some q := by rcases h with ⟨_, _, h⟩ | h <;> exact ⟨_, h⟩
    obtain ⟨q, hq⟩ := this
    unfold Exec.upd? at hq
    split at hq
    · exact ⟨_, _, _, _, _, ‹_›⟩
    · cases hq
  obtain ⟨q, p, s, b, v, hu⟩ := hu
  have hrw : X.H.Reads a ∧ X.H.Writes a := by
    refine ⟨by simp [Exec.Reads, hu, Op.reads], ?_⟩
    unfold Exec.Writes; split
    · trivial
    · simp [hu, Op.writes]
  have hi : ¬X.H.IsInit a := by rintro ⟨l, v, he⟩; simp [Exec.acc?, he] at hu
  obtain ⟨u', i', m', g1, g2, g3, -, -, g4⟩ := W.touch hi (.inl hrw.2) (by omega) hin
  rcases g4 with g4 | ⟨_, _, -, g4⟩
  swap
  · simp [Exec.Reads, Exec.Writes, Exec.acc?, g4, Op.mapR, Op.reads, Op.writes] at hrw
  refine ⟨⟨u'.1, u'.2.1.val, m'.a⟩, _, _, u', i', m', rfl, rfl, rfl, g3, ?_, rfl, rfl, g4⟩
  obtain ⟨o1, x1, k1⟩ := m'
  cases k1 with
  | init => obtain ⟨_, g4⟩ := g4; simp [Exec.Reads, Exec.Writes, Exec.acc?, g4, Op.mapR, Op.reads, Op.writes] at hrw
  | hop => obtain ⟨_, g4⟩ := g4; simp [Exec.Reads, Exec.Writes, Exec.acc?, g4, Op.mapR, Op.reads, Op.writes] at hrw
  | _ => rfl

/-- **No phase of an mbarrier opens before a wait has seen the one before it over.** -/
theorem Run.phases (X : Run S) : ¬X.H.UnwaitedPhase := by
  rintro ⟨a, h, hp, hn⟩
  obtain ⟨w, hw⟩ := X.ways.arrival h
  exact hn (X.ways.begun.window hw hp)
end Lachesis.MegaMhc
#print axioms Lachesis.MegaMhc.Run.phases
