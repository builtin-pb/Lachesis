import Kernels.GemmListener.BuildPath
import Kernels.GemmListener.HeldEvs

/-! # A meeting's record, whether its checks held or not -/

namespace Lachesis.GemmListener
open Front Flow

variable {k : KLaunch} {d : KDecoded} {c w l p m m' : Nat} {x : Act} {q q' : St} {r : Rec}

/-- What all lanes offer at a meeting that has them agree. -/
def Act.agr (k : KLaunch) (c : Nat) : Act → Option Nat
  | .tcld a => some a
  | x => x.given k c {}

/-- The meetings at which the lanes need not agree. -/
theorem Act.agreed (hs : x.isMeet = true) (h1 : x ≠ .elect) (h2 : x ≠ .shfl) (h3 : x ≠ .clu true) (h4 : x ≠ .clu false) : ∃ g, x.agr k c = some g := by
  cases x <;> first | (cases hs; done) | (exact absurd rfl h1) | (exact absurd rfl h2) | exact ⟨_, rfl⟩ | skip
  rename_i b; cases b <;> [exact absurd rfl h4; exact absurd rfl h3]

/-- Whether what is heard is not in order. -/
def Amiss (p : Nat) (x : Act) (arg : Nat) (ins : Offers) : Prop := ∃ (j : Fin 32) (o : Offer), ins j = some o ∧ (o.site ≠ p ∨ x ≠ .elect ∧ x ≠ .shfl ∧ x ≠ .clu true ∧ x ≠ .clu false ∧ o.arg ≠ arg)

/-- A lane's record of its meeting `m` at line `p`: it offers `arg` and hears `ins`. -/
structure Looks (k : KLaunch) (c w m p : Nat) (x : Act) (q : St) (r : Rec) (arg : Nat) (ins : Offers) : Prop where
  there : ∃ j : Nat, (r.own[j]?).bind (·[0]?) = some (Ev.meet (.meet c w full m) ⟨p, arg⟩ ins)
  only : ∀ {st l o y}, st ∈ r.own → Ev.meet l o y ∈ st → l = .meet c w full m ∧ o = ⟨p, arg⟩ ∧ y = ins
  agr : ∀ g, x.agr k c = some g → arg = g
  sh : x = .shfl → arg = w ∨ ∃ (j : Fin 32) (o : Offer), ins j = some o ∧ o.site ≠ p
  /-- It waits for all, or a check failed. -/
  waits : (∃ (j : Nat) (s : Strength Rd) (v : Val), (r.own[j]?).bind (·[0]?) = some (Ev.acc ⟨[.meet c w full m], .read s (.wait (.reached 32)) v⟩)) ∨ r.fails = true ∧ Amiss p x arg ins

theorem Looks.met {arg : Nat} {ord : Bool} {told : Told} {rest : List (List (Ev Loc))} (hr : ∀ st ∈ rest, ∀ e ∈ st, (∀ l o y, e ≠ .meet l o y) ∧ e ≠ .fail) (hs : ∀ g, x.agr k c = some g → arg = g) (hw : x = .shfl → arg = w := by nofun) :
    Looks k c w m p x q ⟨GemmListener.met c w m p arg ord told ++ rest, []⟩ arg told.ins where
  there := ⟨0, rfl⟩
  only {st l o y} h h' := by
    rcases List.mem_append.1 h with h | h
    · simp only [GemmListener.met, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp at h'
      exact h'
    · exact ((hr _ h _ h').1 _ _ _ rfl).elim
  agr := hs
  sh h := .inl (hw h)
  waits := .inl ⟨1, _, _, rfl⟩
theorem met_fine {arg : Nat} {ord : Bool} {told : Told} {rest : List (List (Ev Loc))} (hr : ∀ st ∈ rest, ∀ e ∈ st, (∀ l o y, e ≠ .meet l o y) ∧ e ≠ .fail) : StepOut.fails (⟨GemmListener.met c w m p arg ord told ++ rest, []⟩ : Rec) = false := by
  refine Bool.eq_false_iff.2 fun h => ?_
  obtain ⟨st, h, h'⟩ := StepOut.fails_iff.1 h
  rcases List.mem_append.1 h with h | h
  · simp only [GemmListener.met, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp at h'
  · exact (hr _ h _ h').2 rfl

theorem Looks.pre {arg : Nat} {ins : Offers} {o : AsyncOp} {us : List (List (Access Loc Nat .unit))} {a : Nat} (h : Looks k c w m p (.tcld a) q r arg ins) : Looks k c w m p (.tcld a) q ⟨[.issue o] :: r.own, us⟩ arg ins where
  there := let ⟨j, h⟩ := h.there; ⟨j + 1, h⟩
  only {st l o y} h1 h2 := by
    rcases List.mem_cons.1 h1 with rfl | h1
    · simp at h2
    · exact h.only h1 h2
  agr := h.agr
  sh := nofun
  waits := h.waits.imp (fun ⟨j, h⟩ => ⟨j + 1, h⟩) (.imp_left fun h1 => by
    obtain ⟨st, h, h'⟩ := StepOut.fails_iff.1 h1
    exact StepOut.fails_iff.2 ⟨st, .tail _ h, h'⟩)

theorem Looks.failed {arg : Nat} {ins : Offers} (hs : ∀ g, x.agr k c = some g → arg = g)
    (hb : Amiss p x arg ins) : Looks k c w m p x q ⟨[[.meet (.meet c w full m) ⟨p, arg⟩ ins], [.fail]], []⟩ arg ins where
  there := ⟨0, rfl⟩
  only {st l o y} h h' := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp at h'
    exact h'
  agr := hs
  sh h := .inr (let ⟨j, o, h1, h2⟩ := hb; ⟨j, o, h1, h2.resolve_right fun h' => h'.2.1 h⟩)
  waits := .inr ⟨by simp [StepOut.fails], hb⟩

theorem given_agr (h0 : q.ptr = 0) {arg : Nat} (hn : ∀ a, x ≠ .tcld a) (h : ∀ o, x.given k c q = some o → arg = o) : ∀ g, x.agr k c = some g → arg = g := by
  intro g hg
  refine h g ?_
  cases x <;> first | exact hg | (exact absurd rfl (hn _)) | skip
  simp only [Act.given, h0]; exact hg

theorem Looks.good {arg : Nat} {ord : Bool} {told : Told} {rest : List (List (Ev Loc))} (hs : ∀ g, x.agr k c = some g → arg = g) (hw : x = .shfl → arg = w)
    (hr : ∀ st ∈ rest, ∀ e ∈ st, (∀ l o y, e ≠ .meet l o y) ∧ e ≠ .fail) : ∃ arg' ins, Looks k c w m p x q ⟨GemmListener.met c w m p arg ord told ++ rest, []⟩ arg' ins ∧ (StepOut.fails (⟨GemmListener.met c w m p arg ord told ++ rest, []⟩ : Rec) = true → Amiss p x arg' ins) :=
  ⟨_, _, .met hr hs hw, fun h => by rw [met_fine hr] at h; cases h⟩
theorem Looks.good0 {arg : Nat} {ord : Bool} {told : Told} (hs : ∀ g, x.agr k c = some g → arg = g) (hw : x = .shfl → arg = w) :
    ∃ arg' ins, Looks k c w m p x q ⟨GemmListener.met c w m p arg ord told, []⟩ arg' ins ∧ (StepOut.fails (⟨GemmListener.met c w m p arg ord told, []⟩ : Rec) = true → Amiss p x arg' ins) := by
  have := Looks.good (k := k) (c := c) (w := w) (m := m) (p := p) (q := q) (ord := ord) (told := told) (rest := []) hs hw nofun
  rwa [List.append_nil] at this

/-- **The record of a planned meeting.** -/
theorem Did.looks (h : Did k d c w l p m x q r m' q') (h0 : q.ptr = 0) (hs : x.isMeet = true) : ∃ arg ins, Looks k c w m p x q r arg ins ∧ (r.fails = true → Amiss p x arg ins) := by
  cases h
  case arr | come | barArr | barSync | tcwait => exact Looks.good (by simp [Act.agr, Act.given]) nofun (by simp)
  case shfl => exact Looks.good0 (by simp [Act.agr, Act.given]) fun _ => rfl
  case wbar => exact Looks.good0 (by simp [Act.agr, Act.given]) nofun
  case elect => exact Looks.good0 (by simp [Act.agr, Act.given]) nofun
  case tcld a told sums vs hv hh h1 =>
    obtain ⟨arg, ins, hl, hb⟩ := Looks.good0 (k := k) (c := c) (w := w) (m := m) (p := p) (x := .tcld a) (q := q) (arg := a) (ord := false) (told := told) (by simp [Act.agr]) nofun
    exact ⟨_, _, hl.pre, fun h => by simp [met, StepOut.fails] at h⟩
  case badLd =>
    rename_i a ins vs hb hv _ _
    have hb : Amiss p (.tcld a) a ins := hb.imp fun _ h => h.imp fun _ h => h.imp_right (.imp_right fun h => ⟨nofun, nofun, nofun, nofun, h⟩)
    exact ⟨_, _, .pre (.failed (by simp [Act.agr]) hb), fun _ => hb⟩
  case allocLane => exact Looks.good (by simp [Act.agr, Act.given]) nofun (by simp [allocLast])
  case allocEven => exact Looks.good (by simp [Act.agr, Act.given]) nofun (by rename_i blk _ _ _ _; cases blk <;> simp [handWait, handPut, ptrPut, allocAgain, allocLast])
  case allocOdd => exact Looks.good (by simp [Act.agr, Act.given]) nofun (by simp [handWait, handPut, ptrPut, allocAgain, allocLast])
  case relinquish => exact Looks.good (by simp [Act.agr, Act.given]) nofun (by rename_i blk; cases blk <;> split <;> simp)
  case dealloc => exact Looks.good (by simp [Act.agr, Act.given]) nofun (by rename_i blk _; cases blk <;> split <;> simp)
  case bad hb hn hg _ => exact ⟨_, _, .failed (given_agr h0 hn hg) hb, fun _ => hb⟩
  case loose => exact (‹q.ptr ≠ 0› h0).elim
  all_goals cases hs

/-- Nothing else meets. -/
theorem Did.no_meet (h : Did k d c w l p m x q r m' q') (h0 : q.ptr = 0) (hs : x.isMeet = false) {st : List (Ev Loc)} {l' : Loc} {o : Offer} {y : Offers} (h1 : st ∈ r.own) : .meet l' o y ∉ st := by
  intro h2
  cases h <;> first | (cases hs; done) | skip
  case bad h _ _ _ _ => rw [hs] at h; cases h
  case loose => exact ‹q.ptr ≠ 0› h0
  case wait => simp at h1; rcases h1 with rfl | rfl <;> simp at h2
  all_goals simp at h1; subst h1; simp at h2
theorem Quiet.no_meet (h : Quiet k d r) {st : List (Ev Loc)} {l' : Loc} {o : Offer} {y : Offers} (h1 : st ∈ r.own) : .meet l' o y ∉ st := by
  intro h2
  obtain ⟨-, h | ⟨st', h, hq⟩⟩ := h
  · rw [h] at h1; cases h1
  · rw [h] at h1; obtain rfl := List.mem_singleton.1 h1; exact hq _ h2
theorem Astray.no_meet (h : Astray r) {st : List (Ev Loc)} {l' : Loc} {o : Offer} {y : Offers} (h1 : st ∈ r.own) : .meet l' o y ∉ st := by
  intro h2
  rcases h with rfl | ⟨_, _, rfl, -⟩
  · simp [StepOut.fail] at h1; subst h1; simp at h2
  · simp at h1; subst h1; simp at h2

/-- A record is one of a thread that goes by 0 for the base of Tensor Memory, or touches nothing of the other threads'. -/
theorem Did.plain (h : Did k d c w l p m x q r m' q') : (∃ q1 q1' : St, q1.ptr = 0 ∧ Did k d c w l p m x q1 r m' q1') ∨ Loose k c w m r := by
  cases h
  case loose => exact .inr ‹Loose k c w m r›
  case arr => exact .inl ⟨{}, _, rfl, .arr⟩
  case come => exact .inl ⟨{}, _, rfl, .come⟩
  case shfl => exact .inl ⟨{}, _, rfl, .shfl⟩
  case elect => exact .inl ⟨{}, _, rfl, .elect⟩
  case wbar => exact .inl ⟨{}, _, rfl, .wbar⟩
  case barArr => exact .inl ⟨{}, _, rfl, .barArr⟩
  case barSync => exact .inl ⟨{}, _, rfl, .barSync⟩
  case tcld hv hs h0 => exact .inl ⟨q, _, h0, .tcld h0 hv hs⟩
  case tcwait => exact .inl ⟨{}, _, rfl, .tcwait⟩
  case allocLane hl => exact .inl ⟨{}, _, rfl, .allocLane hl⟩
  case allocEven hl hc hb hf => exact .inl ⟨{}, _, rfl, .allocEven hl hc hb hf⟩
  case allocOdd hl hc hb => exact .inl ⟨{}, _, rfl, .allocOdd hl hc hb⟩
  case relinquish => exact .inl ⟨{}, _, rfl, .relinquish⟩
  case dealloc h0 => exact .inl ⟨q, _, h0, .dealloc h0⟩
  case bad => exact .inr ⟨fun st h1 y h2 => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl <;> obtain rfl := List.mem_singleton.1 h2
      · exact .inr (.inl ⟨_, _, rfl⟩)
      · exact .inr (.inr (.inl rfl)), nofun⟩
  case badLd hb hv _ _ => exact .inl ⟨q, { q with sums := q'.sums }, ‹_›, .badLd ‹_› hb hv rfl⟩
  case init n hn => exact .inl ⟨{}, _, rfl, .init n hn⟩
  case fence => exact .inl ⟨{}, _, rfl, .fence⟩
  case wait => exact .inl ⟨{}, _, rfl, .wait⟩
  case query => exact .inl ⟨{}, _, rfl, .query⟩
  case arrive => exact .inl ⟨{}, _, rfl, .arrive⟩
  case ask => exact .inl ⟨{}, _, rfl, .ask⟩
  case answer => exact .inl ⟨{}, _, rfl, .answer⟩
  case load hl hu => exact .inl ⟨{}, _, rfl, .load hl hu⟩
  case store hu => exact .inl ⟨{}, _, rfl, .store hu⟩
  case commitG => exact .inl ⟨{}, _, rfl, .commitG⟩
  case waitRead => exact .inl ⟨{}, _, rfl, .waitRead⟩
  case mma h1 h2 h0 => exact .inl ⟨q, _, h0, .mma h0 h1 h2⟩
  case commit => exact .inl ⟨{}, _, rfl, .commit⟩
  case ptr hv _ => exact .inl ⟨{}, { ptr := q'.ptr }, rfl, .ptr rfl hv⟩
  case row hf hv _ => exact .inl ⟨{}, { row := q'.row }, rfl, .row hf rfl hv⟩
  case colOne hf hv _ => exact .inl ⟨{}, { scale := q'.scale, col := fun _ => q'.scale }, rfl, .colOne hf rfl hv⟩
  case stage hn => exact .inl ⟨{ q with ptr := 0 }, _, rfl, .stage hn⟩
  case cols hl hv _ ho => exact .inl ⟨{ q with ptr := 0 }, { q with ptr := 0, col := q'.col }, rfl, .cols hl rfl ho hv⟩
  case put hl hr hv => exact .inl ⟨{ q with ptr := 0 }, _, rfl, .put hl hr hv⟩

/-- What a record leaves of what the thread goes by. -/
theorem Did.keeps (h : Did k d c w l p m x q r m' q') (h0 : q.ptr = 0) : q'.slip = q.slip ∧ (x ≠ .ptr → q'.ptr = 0) ∧ (x ≠ .elect → r.fails = false ∨ x.isMeet = false → q'.fl = q.fl) := by
  cases h
  case loose => exact (‹q.ptr ≠ 0› h0).elim
  case bad => have e : q' = { q with fl := q'.fl, sums := q'.sums } := by assumption
              exact ⟨by rw [e], fun _ => by rw [e]; exact h0, fun _ h => by simp [StepOut.fails, ‹x.isMeet = true›] at h⟩
  case ptr => have e : q' = { q with ptr := q'.ptr } := by assumption
              exact ⟨by rw [e], fun h => absurd rfl h, fun _ _ => by rw [e]⟩
  case badLd =>
    have e : q' = { q with sums := q'.sums } := by assumption
    exact ⟨by rw [e], fun _ => by rw [e]; exact h0, fun _ _ => by rw [e]⟩
  case row =>
    have e : q' = { q with row := q'.row } := by assumption
    exact ⟨by rw [e], fun _ => by rw [e]; exact h0, fun _ _ => by rw [e]⟩
  case colOne =>
    have e : q' = { q with scale := q'.scale, col := fun _ => q'.scale } := by assumption
    exact ⟨by rw [e], fun _ => by rw [e]; exact h0, fun _ _ => by rw [e]⟩
  case cols =>
    have e : q' = { q with col := q'.col } := by assumption
    exact ⟨by rw [e], fun _ => by rw [e]; exact h0, fun _ _ => by rw [e]⟩
  case elect => exact ⟨rfl, fun _ => h0, fun h => absurd rfl h⟩
  all_goals exact ⟨rfl, fun _ => h0, fun _ _ => rfl⟩
/-- An election that does not fail tells the lane whether it is the one. -/
theorem Did.elected (h : Did k d c w l p m .elect q r m' q') (hf : r.fails = false) : q'.fl = decide (l = chosen k c w) := by
  cases h
  case elect => rfl
  case bad => simp [StepOut.fails] at hf
  case loose => rcases ‹_ ∨ (∃ _, _) ∨ _› with h | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
end Lachesis.GemmListener
