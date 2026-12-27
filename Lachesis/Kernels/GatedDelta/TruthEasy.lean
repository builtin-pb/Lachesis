import Kernels.GatedDelta.TruthMate
import Kernels.GatedDelta.Bars

/-! # Meetings that ask nothing but that all are at one line -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

def easy : Instr Nat → Bool
  | .shfl _ _ _ _ (.imm _) (.imm _) (.imm n) | .elect _ _ (.imm n) | .barWarp (.imm n) => Nat.beq n 4294967295
  | .setmaxnreg => true
  | .bar (.imm b) (.imm c) .sync => Nat.blt b 16 && Nat.blt c 4294967296 && Nat.beq (c % 32) 0
  | _ => false

def isBar : Instr Nat → Bool
  | .bar .. => true
  | _ => false

/-- The step of such a line is a meeting's, that fails only where the lanes differ or one is missing. -/
structure Eases (t : Thread k) (d : KDecoded) (s : State) (i : Instr Nat) (arg : Nat) (ord : Bool) (ok : Offers → Bool)
    (tail : Told → Pick → List (List (Ev Loc))) (after : Told → Pick → Option State) : Prop where
  mask : i.mask = some (.imm full)
  step : ∀ u v, Instr.step (env k d t) s u v i = meetStep (env k d t) s i arg ord u v (tail u v) (after u v) (ok u.ins)
  got : ∀ u v, (∀ q, (u.ins q).isSome) → (after u v).isSome
  safe : ∀ u v, (⟨tail u v, []⟩ : Rec).fails = false
  asks : (∀ ins, ok ins = true) ∨ isBar i = true ∧ (∀ ins, ok ins = ArgOk arg ins) ∧ ∀ (e : Env Nat Loc) (s : State), argOf e s i = some arg

theorem eases (h : Setup k d) (t : Thread k) {s : State} {i : Instr Nat} (he : easy i = true) (hs : ∀ a ∈ i.srcs, (s.val (env k d t) a).isSome) :
    ∃ arg ord ok tail after, Eases t d s i arg ord ok tail after := by
  unfold easy at he
  split at he
  · obtain rfl := Nat.beq_eq.mp he
    rename_i md x q a b c
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hs a (by simp [Instr.srcs]))
    refine ⟨v % 2 ^ 32, false, fun _ => true, fun _ _ => [], fun u _ => (u.ins ⟨(shflSrc md (env k d t).lane b c).1 % 32, Nat.mod_lt _ (by decide)⟩).map fun o =>
      (s.set x o.arg).set q (if (shflSrc md (env k d t).lane b c).2 then 1 else 0), rfl, fun u w => ?_, fun u _ h => ?_, fun _ _ => rfl, .inl fun _ => rfl⟩
    · simp only [Instr.step, hv, show s.val (env k d t) (.imm b) = some b from rfl, show s.val (env k d t) (.imm c) = some c from rfl, Option.bind_eq_bind, Option.bind_some]
    · rw [Option.isSome_map]; exact h _
  · obtain rfl := Nat.beq_eq.mp he
    rename_i x q
    have h1 : (env k d t).elected full = _ := k.env_elected d t.1 (t := t.2) (by have := h.tid t; have := h.nthreads; omega)
    refine ⟨0, false, fun _ => true, fun _ _ => [], fun u _ => some ((s.set x (Fin.ofNat 32 (k.leader t.1 (t.2.val / 32) full)).val).set q (if Fin.ofNat 32 (k.leader t.1 (t.2.val / 32) full) = (env k d t).lane then 1 else 0)), rfl, fun u w => ?_, fun u _ h => rfl, fun _ _ => rfl, .inl fun _ => rfl⟩
    change ((env k d t).elected full).bind _ = _
    rw [h1]; rfl
  · obtain rfl := Nat.beq_eq.mp he
    exact ⟨0, true, fun _ => true, fun _ _ => [], fun u _ => some s, rfl, fun u w => rfl, fun u _ h => rfl, fun _ _ => rfl, .inl fun _ => rfl⟩
  · have mask : (env k d t).wgLanes = 2^128 - 1 := by
      change (((List.range 128).filter fun j => t.2.val / 128 * 128 + j < k.nthreads).map (2 ^ ·)).sum = _
      rw [List.filter_eq_self.2 fun i hi => ?_]
      · decide +kernel
      · have := h.tid t
        have := h.nthreads
        rw [List.mem_range] at hi
        rw [decide_eq_true_eq]
        omega
    have word : (env k d t).wg = some (.wg t.1 (wp t / 4)) := by
      change some (Loc.wg t.1 (t.2.val / wgThreads)) = _
      rw [show t.2.val / wgThreads = t.2.val / 32 / 4 by rw [Nat.div_div_eq_div_mul]]
    refine ⟨0, false, fun _ => true, fun u _ => [[.acc ⟨[.wg t.1 (wp t / 4)], .rmw .weak (.wg s.pc ((env k d t).tid % wgThreads) (2^128 - 1)) none (u.own 2)⟩]], fun u _ => some s, rfl, fun u w => ?_,
      fun u _ h => rfl, fun _ _ => rfl, .inl fun _ => rfl⟩
    simp only [Instr.step, word, mask, Option.bind_eq_bind, Option.bind_some]
  · simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at he
    obtain ⟨⟨h1, h2⟩, h3⟩ := he
    rename_i b c
    have hid : ∀ (e : Env Nat Loc) (s : State), s.barId e (.imm b) = some ⟨b, h1⟩ := fun e s => by
      simp only [TState.barId, show s.val e (.imm b) = some b from rfl, Option.bind_eq_bind, Option.bind_some, Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega), h1, ↓reduceDIte]
    obtain ⟨z, hz⟩ : ∃ z, (env k d t).barCount (c % 2 ^ 32) true = some z := by
      rw [Nat.mod_eq_of_lt (show c < 2 ^ 32 by omega)]; unfold Env.barCount; split
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    refine ⟨b, false, ArgOk b, fun u _ => barEvs ((env k d t).bar ⟨b, h1⟩) (c % 2 ^ 32, none) 0 z (weight (env k d t)) true (u.own 2) (u.own 3), fun u _ => some s, rfl, fun u w => ?_,
      fun u _ h => rfl, fun _ _ => rfl, .inr ⟨rfl, fun _ => rfl, fun e s => ?_⟩⟩
    · simp only [Instr.step, hid, show s.val (env k d t) (.imm c) = some c from rfl, Option.bind_eq_bind, Option.bind_some, show ((BarForm.sync : BarForm Nat) != .arrive) = true from rfl, hz]; rfl
    · simp only [argOf, hid]; rfl
  · cases he

namespace History
variable (H : History k d) {t : Thread k} {i : Nat} {r : Rec}

theorem easy_form (hr : (H.runs t)[i]? = some r) (he : easy (line (H.st t i).pc).2 = true) :
    ∃ arg ord ok tail after u v, Eases t d (H.st t i) (line (H.st t i).pc).2 arg ord ok tail after ∧
      r = Tree.meetRecord t (H.st t i).meets (H.st t i).pc arg ord (ok u.ins) (tail u v) (after u v).isSome u := by
  have T := H.st_tape t
  have hc := T.fetch H.setup hr
  have hl := line_is (T.lt H.setup hr)
  have hs := srcs_some (fun x => T.some_ H.setup hr (x := x)) (e := env k d t)
  have hn := T.next hr
  generalize line (H.st t i).pc = l at he hc hl hs
  obtain ⟨g, a⟩ := l
  have hg : g = none := hl.bare.resolve_right (by rintro ⟨q, rfl⟩; cases he)
  subst hg
  obtain ⟨arg, ord, ok, tail, after, E⟩ := eases H.setup t he fun a ha => hs a (List.mem_append_right _ ha)
  rcases hn with hv | hn
  · obtain ⟨u, v, hst⟩ := Flow.took hc rfl hv
    rw [E.step] at hst
    exact ⟨arg, ord, ok, tail, after, u, v, E, (Walk.meet_result H.setup (b := []) ⟨rfl, rfl, fun _ _ h => by simp at h, trivial⟩ E.mask hst).1⟩
  · exfalso
    have can : Can (env k d t) (H.st t i) a := ⟨.all, .all, by simp only [E.step]; exact Walk.meet_can E.mask⟩
    obtain ⟨_, _, hz⟩ := can.valid hc rfl
    exact hn.noStep.2 _ _ hz

/-- Such a line always has its meeting. -/
theorem easy_meets (hr : (H.runs t)[i]? = some r) (he : easy (line (H.st t i).pc).2 = true) : ∃ l o ins, MeetR r l o ins := by
  obtain ⟨arg, ord, ok, tail, after, u, v, -, rfl⟩ := H.easy_form hr he
  exact ⟨_, _, _, 0, 0, Tree.meetRecord_offer ..⟩

/-- If it does not fail, its wait is for all. -/
theorem easy_waits (hr : (H.runs t)[i]? = some r) (he : easy (line (H.st t i).pc).2 = true) (hf : r.fails = false) :
    ∃ sem x, ownAt H.runs t i 1 0 = some (.acc ⟨[.meet t.1 (wp t) full (H.st t i).meets], .read sem (.wait (.reached 32)) x⟩) := by
  obtain ⟨arg, ord, ok, tail, after, u, v, -, rfl⟩ := H.easy_form hr he
  obtain ⟨h1, h2, h3, -⟩ := Tree.meetRecord_ok hf
  rw [own_at hr, h2]
  exact ⟨_, _, Tree.meetRecord_wait h1⟩

/-- **It goes well** if every offer at its count is from its line. -/
theorem easy_good (hr : (H.runs t)[i]? = some r) (he : easy (line (H.st t i).pc).2 = true) (hh : H.Here t i)
    (off : ∀ {u : Thread k} {j : Nat} {s : Rec} {l o ins}, u.1 = t.1 → wp u = wp t → (H.runs u)[j]? = some s → MeetR s l o ins → (H.st u j).meets = (H.st t i).meets → (H.st u j).pc = (H.st t i).pc) :
    r.fails = false := by
  obtain ⟨arg, ord, ok, tail, after, u, v, E, hrec⟩ := H.easy_form hr he
  let P : Fin 32 → Offer → Prop := fun _ o => o.site = (H.st t i).pc ∧ (isBar (line (H.st t i).pc).2 = true → ∃ (e : Env Nat Loc) (s : State), argOf e s (line (H.st t i).pc).2 = some o.arg)
  have hoff : H.OffersAt t (H.st t i).meets P := by
    intro t' i' k' j o ins ho
    obtain ⟨s, hs, hx⟩ := H.got ho
    obtain ⟨h1, h2, h3, h4⟩ := H.offer hs hx
    obtain ⟨e1, e2, -, e3⟩ := Loc.meet.inj h1
    have hp := off (Fin.ext e1.symm) e2.symm hs hx e3.symm
    refine ⟨h2.trans hp, fun hb => ⟨env k d t', H.st t' i', ?_⟩⟩
    rw [hp] at h4
    exact h4 (by revert hb; generalize (line (H.st t i).pc).2 = a; cases a <;> simp [isBar, checkedI])
  have reach : H.Reaches t i (H.st t i).meets := fun hz => hh i le_rfl hz
  have hr' := congrArg StepOut.own hrec
  obtain ⟨h1, h2, h3⟩ := hoff.record (pre := []) reach hr hr' (fun _ _ h => h.1) (fun hx => by
    rcases E.asks with h | ⟨hb, h, h'⟩
    · exact h _
    · rw [h]
      refine List.all_eq_true.2 fun q _ => ?_
      cases hq : u.ins q with
      | none => rfl
      | some o =>
        obtain ⟨e, s, ha⟩ := (hx q o hq).2 hb
        rw [h' e s] at ha
        cases ha; simp)
  have h4 := E.got u v fun q => by obtain ⟨o, ho, -⟩ := h3 q; rw [ho]; rfl
  rw [hrec, h2, Tree.meetRecord, h1, h4]
  exact E.safe u v

end History
end Lachesis.GatedDelta
