import Kernels.GatedDelta.TruthDefs
import Kernels.GatedDelta.History
import Kernels.GatedDelta.HostBytes
import Proofs.Kit.Warp.Participants

/-! # The states of a thread's run, whatever it is told

A register has a number wherever it is still read. What holds in a stretch of the text is shown by the
ways into it and the lines in it. -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

theorem Next.lt {e : Env Nat Loc} {s z : State} {r : Rec} (h : Next e s r z) : s.pc < e.code.length := by
  by_contra hn
  have : e.code[s.pc]? = none := List.getElem?_eq_none (by omega)
  rcases h with h | h
  · unfold Valid at h; rw [this] at h; exact h
  · cases h <;> simp_all

theorem srcs_some {e : Env Nat Loc} {s : State} {l : List (Src Nat)} (h : ∀ r ∈ regsOf l, (s.regs r).isSome) : ∀ a ∈ l, (s.val e a).isSome := by
  intro a ha
  cases a with
  | reg r => exact h r (mem_regsOf ha (.inl rfl))
  | disp r w k => obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h r (mem_regsOf ha (.inr ⟨w, k, rfl⟩))); simp [TState.val, hv]
  | imm n => rfl
  | shared n => rfl

/-- Every register still read holds a number. -/
def Full (s : State) : Prop := s.pc < Site.length → ∀ r < regs, inS (spanOf r) s.pc = true → (s.regs r).isSome

variable {rs : List Rec} {st : Nat → State} (h : Setup k d) (T : Tape t (env k d t) rs st)
include h T

namespace Tape

theorem lt {i r} (hr : rs[i]? = some r) : (st i).pc < Site.length := h.length t ▸ Next.lt (T.next hr)
omit T in
theorem code {p : Nat} (hp : p < Site.length) : (env k d t).code[p]? = some (line p) := h.code t (Nat.ble_eq_true_of_le hp)

omit T in
theorem went_of {s s' : State} {r : Rec} (hs : Full s) (hn : Next (env k d t) s r s') :
    Went (env k d t) s r s' (line s.pc).1 (line s.pc).2 := by
  have hp : s.pc < Site.length := h.length t ▸ Next.lt hn
  have hl := line_is hp
  exact went (code h hp) hl.fits (srcs_some fun r hr => hs hp r (hl.reads r hr).1 (hl.reads r hr).2) hn

theorem full : ∀ {i : Nat}, i ≤ rs.length → Full (st i)
  | 0, _ => by
    intro _ r hr hs
    rw [T.zero] at hs ⊢
    have h8 := span_first hr hs
    rw [show (env k d t).start.regs = _ from h.initial t]
    interval_cases r <;> rfl
  | i + 1, hi => by
    have hr := List.getElem?_eq_getElem (l := rs) (i := i) (by omega)
    have ih := full (i := i) (by omega)
    have w := went_of h ih (T.next hr)
    have hp := T.lt h hr
    have hl := line_is hp
    intro hq r hr hs
    rcases w.goes with hg | hg
    · have hor := span_in hr hp hg hs
      by_cases hd : r ∈ Instr.dsts (line (st i).pc).2
      · exact w.set (hl.bare.imp id fun ⟨q, hq⟩ => by rw [hq]; rfl) r hd
      · rw [w.keep r hd]
        exact ih hp r hr (hor.resolve_right fun hdef => hd ((defs_iff hp hr).1 hdef))
    · rw [hg, h.length t] at hq; omega

theorem went {i r} (hr : rs[i]? = some r) : Went (env k d t) (st i) r (st (i + 1)) (line (st i).pc).1 (line (st i).pc).2 :=
  went_of h (full h T (by have := (List.getElem?_eq_some_iff.1 hr).1; omega)) (T.next hr)

/-- The operands of a line hold numbers. -/
theorem some_ {i r} (hr : rs[i]? = some r) {x : Nat} (hx : x ∈ regsOf (Guard.srcs (line (st i).pc).1 ++ (line (st i).pc).2.srcs)) :
    ((st i).regs x).isSome := by
  have hl := (line_is (T.lt h hr)).reads x hx
  exact full h T (by have := (List.getElem?_eq_some_iff.1 hr).1; omega) (T.lt h hr) x hl.1 hl.2

theorem fetch {i r} (hr : rs[i]? = some r) : (env k d t).code[(st i).pc]? = some (line (st i).pc) := code h (T.lt h hr)

/-- **What holds in a stretch of the text**: it holds after each way in, and the lines of the stretch that
change its registers restore it. -/
theorem hold {I X : List (Nat × Nat)} (hc : closed I X = true) (R D : List Nat) (hR : (R.all fun r => Nat.blt r regs && (defsOf r).all fun q => !inS I q || D.contains q) = true)
    {n : Nat} (hn : n ≤ rs.length) (P : (Nat → Option Nat) → Prop) (hP : ∀ {f g : Nat → Option Nat}, (∀ r ∈ R, g r = f r) → P f → P g)
    (first : inS I 0 = true → P (st 0).regs)
    (enter : ∀ {i r}, i < n → rs[i]? = some r → ((st i).pc, (st (i + 1)).pc) ∈ X → P (st (i + 1)).regs)
    (redo : ∀ {i r}, i < n → rs[i]? = some r → (st i).pc ∈ D → P (st i).regs → inS I (st i).pc = true → inS I (st (i + 1)).pc = true → P (st (i + 1)).regs := by simp) :
    ∀ {i : Nat}, i ≤ n → (st i).pc < Site.length → inS I (st i).pc = true → P (st i).regs
  | 0, _, _, hi => first (by rwa [T.zero] at hi)
  | i + 1, hi, hlt, hq => by
    have hr := List.getElem?_eq_getElem (l := rs) (i := i) (by omega)
    have w := went h T hr
    have hp := T.lt h hr
    rcases w.goes with hg | hg
    · rcases closed_in hc hp hg hq with h1 | h1
      · have ih := hold hc R D hR hn P hP first enter redo (i := i) (by omega) hp h1
        by_cases hd : (st i).pc ∈ D
        · exact redo hi hr hd ih h1 hq
        · refine hP (fun r hr' => w.keep r fun hm => hd ?_) ih
          have h2 := List.all_eq_true.1 hR r hr'
          simp only [Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h2
          exact (h2.2 _ ((defs_iff hp h2.1).2 hm)).resolve_left (by rw [h1]; simp)
      · exact enter hi hr h1
    · rw [hg, h.length t] at hlt; omega
/-- A line that is no branch and no exit goes to the next, unless it is a barrier that fails. -/
theorem on {i r} (hr : rs[i]? = some r) (hp : plain (line (st i).pc).2 = true) (hf : (line (st i).pc).2.holds = false ∨ r.fails = false) :
    (st (i + 1)).pc = (st i).pc + 1 := by
  have hc := fetch h T hr
  have hl := line_is (T.lt h hr)
  have hs := srcs_some (fun x => some_ h T hr (x := x)) (e := env k d t)
  have hn := T.next hr
  generalize line (st i).pc = l at hp hf hc hl hs
  obtain ⟨g, a⟩ := l
  have hg : g = none := hl.bare.resolve_right (by rintro ⟨q, rfl⟩; cases hp)
  subst hg
  rcases hn with hv | hn
  · rcases (took_frame hl.fits hp (Flow.took hc rfl hv)).1 with h1 | ⟨h1, h2⟩
    · exact h1
    · have h3 := hf.resolve_left (by simp only at h2 ⊢; rw [h2]; simp)
      obtain ⟨g', a', h4, F⟩ := stepFacts hv
      cases hc.symm.trans h4
      have h5 := F.pc h3
      have h6 := hl.fits
      cases a <;> simp [plain, fits] at hp h6 <;> simpa [nextPc, Guard.eval, eq_comm] using h5
  · obtain ⟨h1, h2, -⟩ := hn.of_set hc hs
    have h3 := hf.resolve_right (by rw [h1]; simp [StepOut.fails])
    rw [h2]; simp only at h3 ⊢; rw [h3]; rfl

theorem on' {i r} (hr : rs[i]? = some r) (hp : plain (line (st i).pc).2 = true) (hf : (st (i + 1)).pc < Site.length) :
    (st (i + 1)).pc = (st i).pc + 1 := by
  have hl := line_is (T.lt h hr)
  rcases (T.went h hr).goes with h1 | h1
  · revert hl hp h1; generalize line (st i).pc = l; obtain ⟨g, a⟩ := l
    intro hp hl h1
    have := hl.fits
    cases a <;> simp [plain, fits] at hp this <;> simpa [succs] using h1
  · rw [h1, h.length t] at hf; omega

theorem exits {i r} (hr : rs[i]? = some r) (hp : (line (st i).pc).2 = .exit) (hg : (line (st i).pc).1 = none) : (st (i + 1)).pc = Site.length := by
  have := (T.went h hr).goes
  rw [hp, hg] at this
  simpa [succs, h.length t] using this

theorem jumps {i r q} (hr : rs[i]? = some r) (hp : line (st i).pc = (none, .bra q)) : (st (i + 1)).pc = q := by
  have hc := fetch h T hr
  rw [hp] at hc
  have hs : ∀ a z, Valid (env k d t) (st i) a z → z.pc = q := fun a z hv => by
    obtain ⟨_, _, h⟩ := Flow.took hc rfl hv
    simp only [Instr.step, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
  rcases T.next hr with hv | hn
  · exact hs _ _ hv
  · exfalso
    refine hn.noStep.2 ⟨[], []⟩ { st i with pc := q } ?_
    unfold Valid; rw [hc]
    exact ⟨.all, .all, by simp [step, Guard.eval, Instr.step]⟩

theorem mute {i r} (hr : rs[i]? = some r) (hm : (line (st i).pc).2.mask = none) : (st (i + 1)).meets = (st i).meets ∧ ∀ l o ins, ¬MeetR r l o ins := by
  have hc := fetch h T hr
  have hn := T.next hr
  have key : ∀ l o ins, ¬MeetR r l o ins := by
    intro l o ins hx
    rcases hn with hv | hn
    · obtain ⟨g', a', h4, F⟩ := stepFacts hv
      have := (F.meet _ _ _ hx).1
      rw [Option.some.inj (hc.symm.trans h4)] at hm
      rw [hm] at this; cases this
    · rw [(hn.of_set hc (srcs_some (fun x => some_ h T hr (x := x)))).1] at hx
      obtain ⟨a, b, hx⟩ := hx
      rcases a with _ | a <;> rcases b with _ | b <;> simp at hx
  refine ⟨?_, key⟩
  rw [(next_meets hn).1, ite_eq_right (by rintro ⟨l, o, ins, hx⟩; exact key l o ins hx), Nat.add_zero]

theorem counts {i r} (hr : rs[i]? = some r) (hm : ∃ l o ins, MeetR r l o ins) : (st (i + 1)).meets = (st i).meets + 1 := by
  rw [(next_meets (T.next hr)).1, ite_eq_left hm]

theorem mono {i : Nat} : ∀ {j : Nat}, i ≤ j → j ≤ rs.length → (st i).meets ≤ (st j).meets
  | 0, h, _ => by rw [show i = 0 by omega]
  | j + 1, h, hj => by
    by_cases hij : i = j + 1
    · rw [hij]
    · have := (next_meets (T.next (List.getElem?_eq_getElem (l := rs) (i := j) (by omega)))).1
      have := mono (i := i) (j := j) (by omega) (by omega)
      omega

end Tape
end Lachesis.GatedDelta
