import Kernels.SparseAttention.SafetyBasic
import Kernels.SparseAttention.CancelDispatch

/-! # Mask producers and the scheduler use separate storage -/

namespace Lachesis.SparseAttention.Safety.Checks
open Front

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {q : Tree}
    {r p i I x y z n c : Nat} {xs : List Nat}

private theorem masks (h : Setup k d) (hr : r < rows k) (hl : ln t < 8)
    (hi : i+n = tiles k r) (more : Checks k q) :
    Checks k (Tree.maskTiles t r q I i n) := by
  have := h.tiles_le hr
  induction n generalizing I i with
  | zero => exact more
  | succ n ih =>
    rw [Tree.maskTiles]
    exact pairs hr (by omega) (wait (store (arrive (ih (by omega)))))

private theorem mask (h : Setup k d) (jobs : Jobs k t.1 xs) (hl : ln t < 8) :
    Checks k (Tree.maskRole t xs) := by
  refine param (param (param (param (param ?_))))
  suffices ∀ r xs p I, Jobs k r xs → r < rows k → Checks k (Tree.maskRows t r p I xs) from
    this _ _ _ _ jobs (h.cta t)
  intro r xs p I js
  induction js generalizing p I with
  | stop =>
    intro hr
    rw [Tree.maskRows]
    exact count hr (masks h hr hl (Nat.zero_add _) (response exit))
  | next _ ans valid _ ih =>
    intro hr
    rw [Tree.maskRows,ans]
    exact count hr (masks h hr hl (Nat.zero_add _) (response (ih _ _ valid)))

private theorem request (more : Checks k q) :
    Checks k (Tree.request c p q) := by
  refine .step ?_ (fun _ _ => more)
  rintro _ _ _ _ rfl
  refine ⟨by simp [Stages],?_⟩
  intro st hs a ha
  obtain rfl := List.mem_singleton.mp hs
  rcases List.mem_cons.mp ha with e|e
  · subst a
    exact Unit.clean Clean.shared (fun _ => rfl)
  · obtain rfl := List.mem_singleton.mp e
    exact Unit.clean Clean.bank (fun e => (mb_ne e).elim)

private theorem scheduler (h : Setup k d) (jobs : Jobs k r xs) (hr : r < rows k) :
    Checks k (Tree.scheduler k c r p xs) := by
  induction jobs generalizing p with
  | stop =>
    rw [Tree.scheduler,Tree.schedule]
    exact count hr (wait (fence
      (request (arrive (response exit)))))
  | next _ ans valid _ ih =>
    rw [Tree.scheduler,Tree.schedule,ans]
    exact count hr (wait (fence
      (request (arrive (response (ih valid))))))

theorem warpNine (h : Setup k d) (jobs : Jobs k t.1 xs) :
    Checks k (Tree.warpNine t xs) := by
  unfold Tree.warpNine
  split
  · exact mask h jobs (by assumption)
  split
  · exact param (scheduler h jobs (h.cta t))
  · exact exit

end Lachesis.SparseAttention.Safety.Checks
#print axioms Lachesis.SparseAttention.Safety.Checks.warpNine
