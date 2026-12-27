import Kernels.SparseAttention.MemoryLane
import Kernels.SparseAttention.CancelDispatch

/-! # Mask producers and the scheduler use separate storage -/

namespace Lachesis.SparseAttention.Memory.Checks
open Front

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {P : Sites} {s : Cursor} {q : Tree}
    {r p i I x y z n c : Nat} {xs : List Nat}

private theorem masks (h : Setup k d) (hr : r < rows k) (hl : ln t < 8)
    (hi : i+n = tiles k r) (more : ∀ s, Checks P s q) :
    Checks P s (Tree.maskTiles t r q I i n) := by
  have := h.tiles_le hr
  induction n generalizing s I i with
  | zero => exact more _
  | succ n ih =>
    rw [Tree.maskTiles]
    refine pairs h hr (by omega) (wait (by omega) (single ?_ (arrive (by omega) (ih (by omega)))))
    intro l hl
    obtain rfl := List.mem_singleton.mp hl
    exact Safe.shared (by omega)

private theorem mask (h : Setup k d) (jobs : Jobs k t.1 xs) (hl : ln t < 8) :
    Checks P s (Tree.maskRole t xs) := by
  refine param (param (param (param (param ?_))))
  suffices ∀ r xs p I, Jobs k r xs → r < rows k → ∀ s, Checks P s (Tree.maskRows t r p I xs) from
    this _ _ _ _ jobs (h.cta t) _
  intro r xs p I js
  induction js generalizing p I with
  | stop =>
    intro hr s
    rw [Tree.maskRows]
    exact count h hr (masks h hr hl (Nat.zero_add _) (fun _ => response exit))
  | next _ ans valid _ ih =>
    intro hr s
    rw [Tree.maskRows,ans]
    exact count h hr (masks h hr hl (Nat.zero_add _) (fun _ => response (ih _ _ valid _)))

private theorem request (more : ∀ s, Checks P s q) :
    Checks P s (Tree.request c p q) := by
  refine mark rfl (.away rfl (by omega)) ?_ (fun _ _ => more _)
  rintro _ _ _ _ rfl
  refine ⟨by simp [Stages],?_,by simp⟩
  intro st hs a ha
  obtain rfl := List.mem_singleton.mp hs
  rcases List.mem_cons.mp ha with e|e
  · subst a
    exact ⟨Clean.shared fun _ _ => Safe.shared (by omega),by simp [smBytesAt,sm]⟩
  · obtain rfl := List.mem_singleton.mp e
    exact ⟨Clean.bank (by decide),by simp [Access.signal,mb,smBytesAt,sm]⟩

private theorem scheduler (h : Setup k d) (jobs : Jobs k r xs) (hr : r < rows k) :
    Checks P s (Tree.scheduler k c r p xs) := by
  induction jobs generalizing s p with
  | stop =>
    rw [Tree.scheduler,Tree.schedule]
    exact count h hr (wait (by decide) (fence
      (request fun _ => arrive (by decide) (response exit))))
  | next _ ans valid _ ih =>
    rw [Tree.scheduler,Tree.schedule,ans]
    exact count h hr (wait (by decide) (fence
      (request fun _ => arrive (by decide) (response (ih valid)))))

theorem warpNine (h : Setup k d) (jobs : Jobs k t.1 xs) :
    Checks P s (Tree.warpNine t xs) := by
  unfold Tree.warpNine
  split
  · exact mask h jobs (by assumption)
  split
  · exact param (scheduler h jobs (h.cta t))
  · exact exit

end Lachesis.SparseAttention.Memory.Checks
#print axioms Lachesis.SparseAttention.Memory.Checks.warpNine
