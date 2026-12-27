import Kernels.SparseAttention.Entrance
import Kernels.SparseAttention.ShieldOff
import Kernels.SparseAttention.Notices

/-! # No barrier reinitialization after entry

The proof uses the actual step, so also covers a last, as yet
unperformed instruction. -/

namespace Lachesis.SparseAttention
open Front Lachesis.Flow

namespace Shield

variable {k : KLaunch} {t : Thread k} {s z : State} {w : Nat × MbCount}

private theorem after125 {p : Nat} (lo : 126 ≤ p) (hi : p < 3212) (a n : Src Reg) :
    (line p).2 ≠ .mbInit a n := by
  by_cases h : p ∈ special
  · simp only [special,List.mem_cons,List.not_mem_nil,or_false] at h
    repeat' first | (rcases h with rfl|h) | (subst p; nofun) | nofun
  have ok := lines_clear lo hi h
  simp only [ordinary,Bool.and_eq_true] at ok
  intro eq
  have hz := ok.2
  rw [eq] at hz
  cases hz

private theorem mapped {α : Type} {xs : List α} {f : α → Ev Loc} {l : List Loc} {n : MbCount}
    (h : xs.map f = [.acc ⟨l,.fresh n⟩]) : ∃ a, f a = .acc ⟨l,.fresh n⟩ := by
  cases xs with
  | nil => cases h
  | cons a _ => exact ⟨a,(List.cons.inj h).1⟩

set_option maxHeartbeats 1800000 in
private theorem only_init {i : Instr Reg} {e : Env Reg Loc} {u : Told} {v : Pick}
    (mine' : mine i = true) (no : i.mask.isSome = false)
    (step : Instr.step e s u v i = some (History.fresh t.1 w,z)) :
    ∃ a n, i = .mbInit a n := by
  cases i
  all_goals first | (cases mine'; done) | (cases no; done) | exact ⟨_,_,rfl⟩ | skip
  case cpBulk =>
    obtain ⟨_,he,_⟩ := (cpBulk_own step).1
    cases he
  all_goals
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at step
    repeat' (have h := Exists.choose_spec step; clear h; obtain ⟨_,_,step⟩ := step)
  case clcQuery | cpAsync =>
    split at step <;> simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at step
    all_goals repeat' (have h := Exists.choose_spec step; clear h; obtain ⟨_,_,step⟩ := step)
    all_goals have h := step.1; cases h
  all_goals try (cases step; done)
  all_goals
    have h := congrArg StepOut.own step.1
    first | (cases h; done) | skip
  all_goals
    obtain ⟨x,hx⟩ := mapped (List.cons.inj h).1
    first | (cases hx; done) | (cases x; cases hx)

end Shield

namespace History

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
    {w : Nat × MbCount} {i : Nat}

theorem notFresh (past : H.Past t i) (le : H.start t ≤ i)
    (hr : (H.runs t)[i]? = some (fresh t.1 w)) : False := by
  have len := (List.getElem?_eq_some_iff.mp hr).1.le
  obtain ⟨_,hs,_⟩ := since_bar le past len
  have lo := later hs.pc.ge le len
  rcases (H.st_tape t).next hr with hv|bad
  swap
  · have := bad.fail
    cases this
  obtain ⟨g,op,hc,facts⟩ := Warp.stepFacts hv
  obtain ⟨hi,hl⟩ := Shield.line_at H.setup hc
  have mine := Shield.lines_mine hi
  simp only [hl,Shield.lineMine,Bool.and_eq_true] at mine
  unfold Valid at hv
  rw [hc] at hv
  rcases post_of_step hv with ⟨hg,u,v,step⟩|⟨_,eq,_⟩
  swap
  · cases eq
  have no : op.mask.isSome = false := by
    cases he : op.mask.isSome with
    | false => rfl
    | true =>
      obtain ⟨_,_,hm⟩ := facts.fires hg he
      obtain ⟨st,hs,hh⟩ := hm.mem
      obtain rfl := List.mem_singleton.mp hs
      simp at hh
  obtain ⟨a,n,h⟩ := Shield.only_init mine.1 no step
  exact Shield.after125 lo hi a n (by rw [hl]; exact h)

end History
end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.History.notFresh
