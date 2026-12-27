import Kernels.SparseAttention.SafetyBasic
import Kernels.SparseAttention.Rotary

/-! # Scalar vector copies in the rotary warps -/

namespace Lachesis.SparseAttention.Safety.Checks
open Front

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {q : Tree}
    {r p j I c l g s : Nat} {xs : List Nat}

private theorem rotaryCopy (more : Checks k q) :
    Checks k (Tree.rotaryCopy k c l g s q) := by
  refine record ?_ more
  intro v
  refine ⟨by simp [Stages],?_⟩
  intro st hs a ha
  obtain rfl := List.mem_singleton.mp hs
  split at ha
  · rcases List.mem_cons.mp ha with he|he
    · subst a
      refine ⟨fun _ => .inl rfl,?_⟩
      intro _ x hx _
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
      rw [List.mem_range] at hz
      refine ⟨.inl ⟨.kv,by simp,_,?_,?_,rfl⟩,_,rfl⟩
      all_goals simp only [Rotary.source,Arr.size]; omega
    · obtain rfl := List.mem_singleton.mp he
      exact Unit.clean Clean.shared (by simp [smBytesAt])
  · obtain rfl := List.mem_singleton.mp ha
    exact Unit.clean Clean.shared (fun _ => rfl)

private theorem rotaryTile (h : Setup k d) (hr : r < rows k) (hl : l < 64)
    (hj : j < tiles k r) (more : Checks k q) :
    Checks k (Tree.rotaryTile k c r l p I j q) := by
  have done : Checks k (Tree.rotaryArrive c (I+j) l q) := by
    refine record (fun _ => ⟨by simp [Stages],?_⟩) more
    intro st hs a ha
    obtain rfl := List.mem_singleton.mp hs
    obtain rfl := List.mem_singleton.mp ha
    exact Unit.clean Clean.bank (fun e => (mb_ne e).elim)
  have copies : Checks k (Tree.rotaryCopies k c r l j (Tree.rotaryArrive c (I+j) l q)) :=
    batch (fun _ _ _ => rotaryCopy) done
  have := h.tiles_le hr
  unfold Tree.rotaryTile Tree.rotarySlots
  refine batch (fun _ _ _ rest => slots hr (by unfold Rotary.index; omega) rest) (wait ?_)
  split
  · exact wait (fence copies)
  · exact fence copies

theorem rotary (h : Setup k d) (jobs : Jobs k t.1 xs) : Checks k (Tree.rotary t xs) := by
  have hl : t.2.val-320 < 64 := by have := h.thread t; omega
  refine param (param (param (param (param (param (param ?_))))))
  suffices ∀ r xs p I, Jobs k r xs → r < rows k →
      Checks k (Tree.rotaryRows k t.1 (t.2.val-320) r p I xs) from
    this _ _ _ _ jobs (h.cta t)
  intro r xs p I js
  induction js generalizing p I with
  | stop =>
    intro hr
    rw [Tree.rotaryRows]
    exact count hr (batch (fun _ hj _ rest => rotaryTile h hr hl hj rest) (response exit))
  | next _ ans valid _ ih =>
    intro hr
    rw [Tree.rotaryRows,ans]
    exact count hr (batch (fun _ hj _ rest => rotaryTile h hr hl hj rest)
      (response (ih _ _ valid)))

end Lachesis.SparseAttention.Safety.Checks
#print axioms Lachesis.SparseAttention.Safety.Checks.rotary
