import Kernels.MegaMoe.Plain6

/-! # Who touches the blocks' words in the buffer -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

namespace World
/-- **Whoever reads or writes a byte of the blocks' words is a thread itself, at an operand of its line**: `dev_use` for the buffer's first 155,357,952 bytes. -/
theorem head_use (TN : Totals W N) {e : W.E} {l : Loc} (hl : W.H.In e l) (hi : ¬W.H.IsInit e) {o : Nat} (ho : k.allocLoc 1 (bufA k + o) = some l) (hlow : o < 155357952) :
    ∃ (t : Thread k) (i j : Nat) (b : Access Loc Empty .thread) (rc : Rec), W.H.ev e = .own t (t, i) j (.acc b) ∧ (W.runs t)[i]? = some rc ∧ Valid (env k d t) (W.st t i) rc (W.st t (i + 1)) ∧ W.Past t i ∧ (∃ st ∈ rc.own, Ev.acc b ∈ st) ∧ (line (W.pc t i)).1 = none ∧ (b.op.writes = true → gwr (line (W.pc t i)).2 = true) ∧
      ∃ y ∈ gtaps (line (W.pc t i)).2, ∃ v j', (W.st t i).val (env k d t) y.1 = some v ∧ j' < y.2 ∧ v % y.2 = 0 ∧ v + j' = bufA k + o := by
  obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte ho
  rcases dev_use TN hl hi with ⟨t, i, j, b, rc, h1, h2, h3, h4, h5, h6, -, h7, y, h8, v, j', g1, g2, g3, g4⟩ | ⟨-, ⟨o', h1, -, h2⟩ | ⟨-, ⟨o', h1, -, h2⟩ | ⟨y, h1, j, h2, h3⟩⟩⟩
  · exact ⟨t, i, j, b, rc, h1, h2, h3, h4, h5, h6, h7, y, h8, v, j', g1, g2, g3, KLaunch.allocLoc_inj g4 ho⟩
  · have := KLaunch.allocLoc_inj h2 ho; omega
  · have := KLaunch.allocLoc_inj h2 ho; omega
  · exfalso
    rw [W.set.arr_loc y h2] at h3
    have h4 := W.set.arr_loc .buffer (j := o) (by change o < 371311872; omega)
    rw [show Arr.buffer.addr k = bufA k from rfl, ho, ← h3] at h4
    exact (by decide : ∀ y ∈ Host, y.nth ≠ Arr.nth .buffer) y h1 (Loc.heap.inj (Option.some.inj h4)).1
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.head_use
