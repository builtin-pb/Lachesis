import Proofs.Kit.Realizable.Front.Launch
import Proofs.Kit.Launch

/-!
# The launch geometry used by a record

A byte window addresses only bytes, the Tensor Memory window only cells.
A single write footprint has distinct locations. A read needs just its
width. In particular an MMA may read a repeated address in shared memory.
-/

namespace Lachesis.Realizable

open Front

/-- The host element width invoked in Tmap.Ok's explanation. -/
def Elements (ℓ : KLaunch) : Prop :=
  ∀ p ∈ ℓ.maps, ∀ a, p.2.axes.head? = some a → a.stride ≤ 16

/-- A byte of memory, of a variable or of an allocation (`Loc.ByteAt`). -/
def Byte (l : Loc) : Prop := ∃ p, l.ByteAt p

def Cell (l : Loc) : Prop := ∃ c r k, l = .cell c r k

theorem Byte.width {l : Loc} (h : Byte l) (d : KDecoded) : (d.V.spaceOf l).bits = 8 := by
  obtain ⟨p,h⟩ := h
  cases l <;> simp only [Loc.ByteAt] at h
  case heap => rfl
  case byte x q b =>
    cases q with
    | none => simp only [Vars.spaceOf]; split <;> rfl
    | some q => obtain ⟨_,q⟩ := q; cases q <;> rfl

namespace Layout

/-- The kind of location reached through a window, at any alignment. -/
def Data (w : Win) (l : Loc) : Prop :=
  if w = .sp .tmem then Cell l else Byte l

theorem Data.width {w : Win} {l : Loc} (h : Data w l) (d : KDecoded) :
    (d.V.spaceOf l).bits = if w = .sp .tmem then 32 else 8 := by
  unfold Data at h
  split at h <;> rename_i he
  · obtain ⟨_,_,_,rfl⟩ := h
    rw [ite_eq_left he]; rfl
  · rw [ite_eq_right he]; exact h.width d

theorem Data.byte {w : Win} {l : Loc} (h : Data w l) (hw : w ≠ .sp .tmem) : Byte l := by
  rwa [Data,ite_eq_right hw] at h

theorem Data.not_bar {w : Win} {c : Nat} {b : Fin 16} (h : Data w (.bar c b)) : False := by
  simp [Data,Cell,Byte] at h

theorem Data.not_meet {w : Win} {c q m n : Nat} (h : Data w (.meet c q m n)) : False := by
  simp [Data,Cell,Byte] at h

end Layout

end Lachesis.Realizable
