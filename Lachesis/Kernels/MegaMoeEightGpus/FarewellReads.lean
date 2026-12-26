import Kernels.MegaMoeEightGpus.FarewellWords
import Kernels.MegaMoeEightGpus.FarewellGeneric

/-! # Which lines act for all devices

A read of a thread's own of a rank's buffer at the scope of the system is one of eleven lines', and of seven if it is of eight bytes (`World.sys_line`), whatever its address. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

def reads8 : List Nat := [491, 512, 588, 981, 2721, 2743, 5857]
def reads4 : List Nat := [623, 1082, 3089, 3092]
/-- A line that reads global memory for all devices is one of these. -/
def forAll (p : Nat) : Bool := match line p with
  | (_, .ld (.strong _ .sys) sp ..) => !glob sp
  | (_, .spin (.strong _ .sys) sp w ..) => !glob sp || Nat.beq w 8 && reads8.any (Nat.beq p) || Nat.beq w 4 && reads4.any (Nat.beq p)
  | _ => true
theorem forAll_ok : ((List.range len).all forAll) = true := by decide +kernel

theorem bytes_len {e : Env Nat Loc} {w : Win} {al n v : Nat} {ls : List Loc} (h : e.bytes w al n v = some ls) : ls.length = n := by
  obtain ⟨_, -, h1⟩ := Option.bind_eq_some_iff.1 h
  rw [mapM_length h1, List.length_range]

/-- **Which line it is**, by what is recorded. -/
theorem all_op {t : Thread k} {ρ : Valuation} {s z : State} {r : Rec} (N : Nx (env k t) ρ s r z) (hv : Valid (env k t) s r z) (h : tapG (line s.pc).2 = true) {st : List (Ev Loc)} (hst : st ∈ r.own) {b : Access Loc Empty .thread} (hb : Ev.acc b ∈ st) {o : Rd} {u : Use .thread} {v : Val} (ho : b.op = .read (.strong o .sys) u v) :
    b.fp.length = 8 ∧ s.pc ∈ reads8 ∨ b.fp.length = 4 ∧ s.pc ∈ reads4 := by
  have hf := List.all_eq_true.1 forAll_ok _ (List.mem_range.2 N.lt)
  have ht := List.all_eq_true.1 taps_there _ (List.mem_range.2 N.lt)
  rw [h, Bool.not_true, Bool.false_or, Bool.and_eq_true, Option.isNone_iff_eq_none] at ht
  obtain ⟨g, i, hl⟩ : ∃ g i, line s.pc = (g, i) := ⟨_, _, rfl⟩
  unfold forAll at hf
  rw [hl] at h ht hf
  obtain ⟨hg, -⟩ := ht
  dsimp only at h hg
  subst hg
  have any : ∀ {l : List Nat}, l.any (Nat.beq s.pc) = true → s.pc ∈ l := fun h => by
    obtain ⟨p, h1, h2⟩ := List.any_eq_true.1 h
    rw [Nat.beq_eq] at h2; rwa [h2]
  obtain ⟨told, pick, hv⟩ := N.step_of hl hv
  cases i with
  | ld sem sp n ds a =>
    simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, hv1, ls, h1, rfl, -⟩ := hv
    simp only [List.mem_singleton] at hst; subst hst
    obtain ⟨⟨l, j⟩, h5, h6⟩ := List.mem_map.1 hb
    injection h6 with h6; subst h6
    injection ho with _ h7; subst h7
    have gs : glob sp = true := h
    simp [gs] at hf
  | st sem sp n a xs =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, hv1, ls, h1, ys, -, rfl, -⟩ := hv
    simp only [List.mem_singleton] at hst; subst hst
    obtain ⟨_, -, h6⟩ := List.mem_map.1 hb
    injection h6 with h6; subst h6; cases ho
  | atom sem sp n o0 x a xs =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, hv1, ls, h1, ys, -, _, -, rfl, -⟩ := hv
    simp only [List.mem_singleton] at hst; subst hst
    simp only [List.mem_singleton, Ev.acc.injEq] at hb; subst hb; cases ho
  | red sem sp n m o0 a xs =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, hv1, ls, h1, ys, h9, _, -, rfl, -⟩ := hv
    simp only [List.mem_singleton] at hst; subst hst
    obtain ⟨_, -, h6⟩ := List.mem_map.1 hb
    injection h6 with h6; subst h6; cases ho
  | spin sem sp n x a body p pos =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, hv1, ls, h1, _, -, _, -, rfl, -⟩ := hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
    have : b.fp = ls ∧ ∃ u v, b.op = .read sem u v := by rcases hst with rfl | rfl <;> simp only [List.mem_singleton, Ev.acc.injEq] at hb <;> subst hb <;> exact ⟨rfl, _, _, rfl⟩
    obtain ⟨h2, u, v', h3⟩ := this
    have gs : glob sp = true := h
    rw [h3] at ho
    injection ho with _ h7; subst h7
    simp only [gs, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hf
    rw [h2, bytes_len h1]
    exact hf.imp (fun h => ⟨h.1, any h.2⟩) fun h => ⟨h.1, any h.2⟩
  | _ => cases h

namespace World
/-- **Which line a thread's own read of a rank's buffer for all devices is at.** -/
theorem sys_line {a : W.E} {t : Thread k} {i j m o : Nat} {b : Access Loc Empty .thread} (h : W.H.ev a = .own t (t, i) j (.acc b)) (hm : W.H.IsMemOp a) (hl : W.H.In a (none, .heap m o)) {s : Rd} {u : Use .thread} {v : Val} (ho : b.op = .read (.strong s .sys) u v) :
    b.fp.length = 8 ∧ W.pc t i ∈ reads8 ∨ b.fp.length = 4 ∧ W.pc t i ∈ reads4 := by
  obtain ⟨rc, st, hr, hv, h1, h2, h3⟩ := at_tap h hm hl
  exact all_op (W.nx hr) hv h1 h2 h3 ho
end World
end Lachesis.MegaMoeEightGpus
