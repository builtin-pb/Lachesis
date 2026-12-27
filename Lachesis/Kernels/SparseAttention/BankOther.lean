import Kernels.SparseAttention.BankBasic
import Kernels.SparseAttention.CancelDispatch
import Kernels.SparseAttention.Rotary

/-! # Mask, scheduler and rotary lanes -/

namespace Lachesis.SparseAttention.Bank.Checks
open Front

variable {boot : Prop} {k : KLaunch} {runs : Thread k → List Rec} {t : Thread k} {q : Tree}
  {m p r i I n l g s : Nat} {xs : List Nat}

private theorem masks (hw : wp t = 9) (hl : ln t < 8) (more : Checks boot runs t q) :
    Checks boot runs t (Tree.maskTiles t r q I i n) := by
  induction n generalizing I i with
  | zero => exact more
  | succ n ih =>
    rw [Tree.maskTiles]
    refine nc (wait (by unfold Word; omega) (record ?_
      (plain (by unfold Word; omega) (by unfold pledge; split_ifs <;> omega) ih)))
    intro u
    exact .mask (stage := I%3) hw hl (by omega)

private theorem mask (hw : wp t = 9) (hl : ln t < 8) :
    Checks boot runs t (Tree.maskRole t xs) := by
  refine param (param (param (param (param ?_))))
  suffices ∀ r p I, Checks boot runs t (Tree.maskRows t r p I xs) from this _ _ _
  induction xs with
  | nil => exact fun _ _ _ => exit
  | cons x xs ih =>
    intro r p I
    rw [Tree.maskRows]
    exact nc (masks hw hl (response (ih _ _ _)))

private theorem request (more : Checks boot runs t q) : Checks boot runs t (Tree.request t.1 p q) := by
  refine .step ?_ (fun _ _ => more)
  rintro m u v _ rfl
  refine ⟨.tick .request,?_⟩
  intro o n i eq box _
  cases eq
  omega

private theorem scheduler : Checks boot runs t (Tree.scheduler k t.1 r p xs) := by
  induction xs generalizing r p with
  | nil => exact exit
  | cons x xs ih =>
    rw [Tree.scheduler,Tree.schedule]
    exact nc (wait (by unfold Word; decide)
      (fence (request (arrive (by unfold Word; decide) rfl (fun _ => rfl) (response ih)))))

theorem warpNine (hw : wp t = 9) : Checks boot runs t (Tree.warpNine t xs) := by
  unfold Tree.warpNine
  split
  · exact mask hw (by assumption)
  split
  · exact param scheduler
  · exact exit

private theorem rotaryCopy (hl : l < 64) (hg : g < 8) (more : Checks boot runs t q) :
    Checks boot runs t (Tree.rotaryCopy k t.1 l g s q) := by
  have dst : Clean (smBytesAt t.1 (Rotary.offset l g) 16) := by
    apply Clean.shared
    intro j hj
    have := (Rotary.fit hl hg).2
    have bound : Rotary.offset l g < 204800 :=
      (Layout.rotary_range (s := 0) (j := l/8+8*g) (e := 512+8*(l%8)) (y := 0)
        (by omega) (by omega) (by omega) (by decide)).2
    exact Safe.shared (.inl (by omega))
  refine record ?_ more
  intro v
  refine .idle ⟨by simp [Stages],?_⟩
  intro st hs a ha x hx
  obtain rfl := List.mem_singleton.mp hs
  split at ha
  · rcases List.mem_cons.mp ha with he|he
    · subst a
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      exact Safe.host
    · obtain rfl := List.mem_singleton.mp he
      exact (dst _ hx).weaken
  · obtain rfl := List.mem_singleton.mp ha
    exact (dst _ hx).weaken

private theorem rotaryTile (hl : l < 64) (more : Checks boot runs t q) :
    Checks boot runs t (Tree.rotaryTile k t.1 r l p I i q) := by
  have done : Checks boot runs t (Tree.rotaryArrive t.1 (I+i) l q) := by
    refine marked ?_ more
    intro v
    refine ⟨.tick .rotary,?_⟩
    intro o n i eq box _
    cases eq
    omega
  have copies : Checks boot runs t (Tree.rotaryCopies k t.1 r l i (Tree.rotaryArrive t.1 (I+i) l q)) :=
    batch (fun _ hg _ rest => rotaryCopy hl hg rest) done
  unfold Tree.rotaryTile Tree.rotarySlots
  refine batch (fun _ _ _ rest => nc rest) (wait (by unfold Word; decide) ?_)
  split
  · exact wait (by unfold Word; decide) (fence copies)
  · exact fence copies

theorem rotary {d : KDecoded} (h : Setup k d) : Checks boot runs t (Tree.rotary t xs) := by
  have hl : t.2.val - 320 < 64 := by have := h.thread t; omega
  refine param (param (param (param (param (param (param ?_))))))
  suffices ∀ r p I, Checks boot runs t (Tree.rotaryRows k t.1 (t.2.val-320) r p I xs) from this _ _ _
  induction xs with
  | nil => exact fun _ _ _ => exit
  | cons x xs ih =>
    intro r p I
    rw [Tree.rotaryRows]
    exact nc (batch (fun _ _ _ rest => rotaryTile hl rest) (response (ih _ _ _)))

end Lachesis.SparseAttention.Bank.Checks
#print axioms Lachesis.SparseAttention.Bank.Checks.rotary
