import Kernels.GatedDelta.WordsHandle
import Kernels.GatedDelta.WordsMb
import Kernels.GatedDelta.HangDue
import Kernels.GatedDelta.SceneOf

/-! # Every word by which the block is synchronized is used well -/

namespace Lachesis.GatedDelta
open Front Flow Exec

variable {k : KLaunch} {d : KDecoded}

theorem Beat.inners.reg {x : Option Bar} {bs : List Beat} (h : inners x bs) : bs.filter Beat.reg = [] := List.filter_eq_nil_iff.2 fun b m => by
  have := h _ m; cases b <;> first | (simp [Beat.reg]; done) | cases this
theorem Beat.inners.none {x : Option Bar} {bs : List Beat} (h : inners x bs) : bs.filter Beat.tmem = [] := List.filter_eq_nil_iff.2 fun b m => by simp [h.tmem b m]

theorem due_pools (k : KLaunch) : Pools (ahead (dueOf k)) := by
  have rr {w : Nat} : (rise w).filter Beat.reg = [] := List.filter_eq_nil_iff.2 fun b m => by rw [rise_meet b m]; decide
  have rt {w : Nat} : (rise w).filter Beat.tmem = [] := List.filter_eq_nil_iff.2 fun b m => by rw [rise_meet b m]; decide
  refine ⟨⟨fun g => if g = 0 then 365 else if g = 1 then 2141 else 359, fun c w hw => ?_⟩, fun c w hw => ?_, fun c => ?_⟩ <;>
    obtain ⟨⟨I, i1, i2⟩, ⟨J, l, j1, ⟨x, y, rfl⟩, j2⟩, h3, h4⟩ := due_forms k c
  · rw [ahead_eq, List.filter_append, rr]
    rcases kinds hw with a | a | a | a
    · rw [i2 w a, ite_eq_left (by omega)]; simp [Beat.reg, List.filter_cons, i1.reg, show w / 4 = 0 by omega]
    · rw [j2 w a.1 a.2, ite_eq_left a.2]; split <;> simp [Beat.reg, List.filter_cons, j1.reg, show w / 4 = 1 by omega]
    · obtain ⟨K, k1, k2⟩ := h3 w a
      rw [k2, ite_eq_right (by omega)]; simp [Beat.reg, List.filter_cons, k1.reg, show w / 4 = 2 by omega]
    · rw [ite_eq_right (by omega)]; simp [Beat.reg, List.filter_cons, (h4 w a).reg, show w / 4 = 2 by omega]
  · rw [ahead_eq, List.filter_append, rt]
    rcases kinds hw with a | a | a | a
    · rw [i2 w a, ite_eq_left (by omega), ite_eq_right (by omega)]; simp [Beat.tmem, List.filter_cons, i1.none]
    · rw [j2 w a.1 a.2, ite_eq_left a.2]; split <;> simp [Beat.tmem, List.filter_cons, j1.none]
    · obtain ⟨K, k1, k2⟩ := h3 w a
      rw [k2, ite_eq_right (by omega), ite_eq_right (by omega)]; simp [Beat.tmem, List.filter_cons, k1.none]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp [Beat.tmem, List.filter_cons, (h4 w a).none]
  · exact ⟨rise 4 ++ [.bar .start, .regs 2141], _, by rw [ahead_eq, j2 4 (by decide) (by decide)]; simp; rfl, by simp⟩

/-- **What is neither a buffer's nor the host's is used well**: the barriers, the meetings, the mbarriers, the handle,
the words that count registers and the Tensor Memory, and the arguments. -/
theorem words_protected (h : Setup k d) (hc : ∀ H : History k d, (walks h).toPaths.Checked H) (H : History k d) (he : (k.prog d).Executes H.runs H.X) (hr : (k.prog d).Runs H.runs)
    {e : H.E} {l : Loc} (hi : ¬H.X.IsInit e) (hl : H.X.In e l) (buffer : ¬GatedDelta.Data l) (host : ∀ n o, l ≠ .heap n o) : H.X.Protected l ((k.prog d).Complete H.runs) := by
  obtain ⟨hh, fin⟩ := Paths.Checked.halts (hc H) he
  obtain ⟨L⟩ := Paths.Halt.ledger hh (walks_kept h).root
  have all := fun t i => History.Here.all he t i
  have tuned := due_tuned k
  rcases L.place (walks_kept h) all hl hi with b | ⟨⟨n, o, e⟩, -⟩ | ⟨⟨i, hi, o, rfl⟩, -⟩ | ⟨t, ⟨m, rfl⟩ | ⟨z, rfl⟩ | rfl | rfl | m | ⟨w, hs, m⟩⟩
  · exact (buffer b).elim
  · exact (host n o e).elim
  · exact L.protect_arg (walks_kept h) he hi
  · exact Warp.protect_meet (.unpaired h.unpaired) hr he H.ok ..
  · exact L.protect_bar tuned.fit ..
  · exact L.protect_alloc (due_pools k) he fin _
  · exact L.protect_wg (due_pools k) he fin ..
  · exact L.protect_handle tuned (due_pools k) (walks_kept h) all m
  · exact L.protect_mb (walks_kept h) all hs m

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.words_protected
