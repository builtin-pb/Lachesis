import Kernels.SparseAttention.MemoryHandoff
import Kernels.SparseAttention.MemoryOutput
import Kernels.SparseAttention.MemoryStart
import Kernels.SparseAttention.Soft

/-! # The consumer path from entry to the return of the grant -/

namespace Lachesis.SparseAttention.Memory.Checks
open Front

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {P : Sites} {s : Cursor} {q : Tree}
    {r p i I x y z n c : Nat} {runs : Thread k → List Rec}

private theorem drain (more : Checks P s q) : Checks P s (Tree.drain q) := by
  refine same rfl ?_ (fun _ _ => more)
  rintro _ _ _ _ rfl
  exact ⟨⟨by simp [Stages],by simp,by simp⟩,rfl⟩

private theorem softExit : Checks P s (Tree.softExit t) := by
  refine drain ?_
  split
  · exact dealloc exit
  · exact exit

private theorem stats (h : Setup k d) (hr : r < rows k) (hl : t.2.val < 64)
    (more : ∀ s, Checks P s q) : Checks P s (Tree.softStats t r x z q) := by
  have clean (a : Arr) (eq : a.size k = rows k*256) :
      Clean ((List.range 4).map fun j => Box.hostAt k (a.addr k + 4*(64*r+t.2.val)+j)) :=
    Clean.words (w := 4) (n := 1) (a := a.addr k + 4*(64*r+t.2.val)) h a
      (by omega) (by omega) (List.mem_singleton.mpr rfl)
  unfold Tree.softStats
  exact remember fun _ => param (single (clean .mx rfl) (param (single (clean .lse rfl) (more _))))

private theorem reciprocal {next : Bool → Nat → Tree}
    (more : ∀ s l a, Checks P s (next l a)) : Checks P s (Tree.softReciprocal t x y next) :=
  param (remember fun _ => vote fun _ => more _ _ _)

private theorem finish (h : Setup k d) (hr : r < rows k) {next : Bool → Nat → Tree}
    (more : ∀ s l a, Checks P s (next l a)) : Checks P s (Tree.softFinish t r i x y z next) := by
  refine wait (by decide) (single (Clean.shared fun _ _ => Safe.shared (by omega)) (bar
    (read4 (by omega) fun _ _ => remember fun _ => param ?_)))
  by_cases hl : t.2.val < 64
  · rw [ite_eq_left hl]
    exact remember fun _ => stats h hr hl (fun _ => reciprocal more)
  · rw [ite_eq_right hl]
    exact reciprocal more

private theorem softRow (h : Setup k d) (hr : r < rows k) (hw : wp t < 4)
    (vis : Visit k t.1 0 0 (tasks k runs t.1) r p I)
    (more : ∀ s, Checks (Consumed runs t) s q) :
    Checks (Consumed runs t) s (Tree.softRow t r p I q) := by
  have site := fun s x (e : Lane t r I s x) =>
    show Consumed runs t s none x from ⟨hw,rfl,r,p,I,vis,e⟩
  exact param (count h hr (drain (arrive (by decide)
    (tilesLoop (j := 0) hw (Nat.zero_add _) site fun _ _ _ _ =>
      finish h hr fun _ _ _ => output site more))))

theorem soft (h : Setup k d) (jobs : Jobs k t.1 (tasks k runs t.1)) (hw : wp t < 4) :
    Checks (Consumed runs t) s (Tree.soft t (tasks k runs t.1)) := by
  refine param ?_
  suffices ∀ r xs p I, Jobs k r xs → r < rows k →
      (∀ a b c, Visit k r p I xs a b c → Visit k t.1 0 0 (tasks k runs t.1) a b c) →
      ∀ s, Checks (Consumed runs t) s (Tree.softRows t r p I xs) from
    this _ _ _ _ jobs (h.cta t) (fun _ _ _ v => v) _
  intro r xs p I js
  induction js generalizing p I with
  | stop =>
    intro hr cast s
    rw [Tree.softRows]
    exact softRow h hr hw (cast _ _ _ .here) (fun _ => response softExit)
  | next _ ans valid _ ih =>
    intro hr cast s
    rw [Tree.softRows,ans]
    exact softRow h hr hw (cast _ _ _ .here)
      (fun _ => response (ih _ _ valid (fun _ _ _ v => cast _ _ _ (.later ans v)) _))

end Lachesis.SparseAttention.Memory.Checks
#print axioms Lachesis.SparseAttention.Memory.Checks.soft
