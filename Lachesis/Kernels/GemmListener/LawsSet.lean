import Kernels.GemmListener.LawsFirst

/-! # The barriers of a cluster are set up once a square has begun there -/

namespace Lachesis.GemmListener
open Front Ring

variable {k : KLaunch} {d : KDecoded} {E : Type} {W : World k d E}

/-- Once a thread has begun a square, its cluster's barriers in memory are set up, though nobody may have come to one yet. -/
theorem World.word (R : W.Right) {w : Wd} (hw : w.Ok k) (hn : (w.mode k).named = false) {t : Thread k} {i : Nat} {x : Entry} {j : Nat} {y : Ev Loc} {e : E} (D : W.Do t i x j y e) (hx : x.v ≠ 0) (hc : World.clu t = bl k w.blk 0) :
    ∃ z, W.bars.Word W.H w z ∧ ∀ l, W.H.In z l ↔ l ∈ w.place := by
  have hb : ∀ c b, w ≠ .bar c b := by rintro c b rfl; simp only [Wd.mode] at hn; split at hn <;> cases hn
  obtain ⟨z, hz, hf⟩ := R.word_mb hw hb D (Nat.pos_of_ne_zero hx) hc
  exact ⟨z, hz, fun l => by rw [Exec.In, hf]⟩

end Lachesis.GemmListener
