import Proofs.Kit.Facts

/-!
# Kernel proofs: races and hangs

* **No race** (`race_free_one`): where every non-initial access of an execution is one thread's ordinary access, and two
  of its accesses at one record and stage overlap only when they are one event, program order orders every two of
  them (`cause_of_po`), so none races.
* **No hang** (`not_hang`): a hang stops a thread at an event it waits at (`Exec.WaitsAt`), which blocks; an execution
  with no blocking event (no wait, no meeting) has none.
-/

namespace Lachesis

set_option linter.unusedSectionVars false

variable {I : Ids} {E : Type} {G : Exec I E}

/-- **Program order is causality** between two accesses of a thread, neither an `ld.global.nc` (`CausalPo`, then
`ProxyPreserved`): two distinct events, since a run's records are ordered by their index (`Prog.po_own`). -/
theorem cause_of_po {Th Cta Clu L : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L]
    [Inhabited Cta] [Inhabited Clu] [Inhabited L] {X : Exec (ids Th Cta Clu L) E}
    (hro : X.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2) {a b : E} {t : Th} {i i' k k' : Nat} {fp fp' : List L} {x y : Op Empty .thread}
    (ha : X.ev a = .own t (t, i) k (.acc ⟨fp, x⟩)) (hb : X.ev b = .own t (t, i') k' (.acc ⟨fp', y⟩))
    (h : i < i' ∨ (i = i' ∧ k < k')) (hx : ∀ v, x ≠ .nc v := by simp) (hy : ∀ v, y ≠ .nc v := by simp) : X.Cause a b := by
  have hne : a ≠ b := by
    rintro rfl
    rw [ha] at hb
    cases hb
    rcases h with h | ⟨-, h⟩ <;> exact absurd h (lt_irrefl _)
  exact (Exec.BaseCause.of_po_acc (Prog.po_own hro ha hb h) ha hb).cause hne (Exec.proxy_own ha (by simpa using hx))
    (Exec.proxy_own hb (by simpa using hy))

/-- **No hang where nothing blocks**: a hang leaves some thread at an event it waits at, which blocks. -/
theorem not_hang [I.One] (hb : ∀ e, G.blocks e = false) {D : E → Prop} : ¬G.HangAt D := by
  intro hh
  obtain ⟨e, he, hd⟩ := hh.2.2.2.1
  obtain ⟨b, ⟨-, hbl, -⟩, -⟩ := hh.held e he hd
  rw [hb b] at hbl; cases hbl

variable {Th Cta Clu L : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L] [Inhabited Cta]
  [Inhabited Clu] [Inhabited L] {X : Exec (ids Th Cta Clu L) E}

/-- **No race where one thread makes every access**: every non-initial access is thread `t0`'s ordinary access, and
two of them at one record and stage that overlap are one event. -/
theorem race_free_one {t0 : Th} (hro : X.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2)
    (hacc : ∀ e, X.IsMemOp e → ¬X.IsInit e → ∃ i k fp y, X.ev e = .own t0 (t0, i) k (.acc ⟨fp, y⟩) ∧ ∀ v, y ≠ .nc v)
    (hone : ∀ a b i k fp fp' y y', X.ev a = .own t0 (t0, i) k (.acc ⟨fp, y⟩) → X.ev b = .own t0 (t0, i) k (.acc ⟨fp', y'⟩) →
      X.Overlap a b → a = b) : ¬X.Race := by
  rintro ⟨l, a, b, hw, mb, ia, ib, la, lb, hu, hat, hab, hba, -⟩
  obtain ⟨i, k, fp, y, ha, na⟩ := hacc a (.inr hw) ia
  obtain ⟨i', k', fp', y', hb, nb⟩ := hacc b mb ib
  rcases lt_trichotomy i i' with h | rfl | h
  · exact hab (cause_of_po hro ha hb (.inl h) na nb)
  · rcases lt_trichotomy k k' with h | rfl | h
    · exact hab (cause_of_po hro ha hb (.inr ⟨rfl, h⟩) na nb)
    · exact Exec.ne_of_conflict hw ia hu hat (hone a b i k fp fp' y y' ha hb ⟨l, la, lb⟩)
    · exact hba (cause_of_po hro hb ha (.inr ⟨rfl, h⟩) nb na)
  · exact hba (cause_of_po hro hb ha (.inl h) nb na)

end Lachesis
