import Kernels.MegaMoeEightGpus.PoolV
import Kernels.MegaMoeEightGpus.FarewellPoll
import Kernels.MegaMoeEightGpus.Polls

/-! # What the polls on the tiles' and the slices' words record -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

namespace World
/-- What a poll at `a` in the buffer records, with the test `f` of the number read, and what it leaves. -/
def Polled (W : World k C) (t : Thread k) (i a s : Nat) (S : Nat → State) (f : Nat → Nat) : Prop := ∃ (c : Cond) (u0 u1 : Val) (pk : Nat), (W.runs t)[i]? = some ⟨[[.acc ⟨MegaMoeEightGpus.bytesOf k k.r a s, .read (.strong .acquire .gpu) (.test c) u0⟩], [.acc ⟨MegaMoeEightGpus.bytesOf k k.r a s, .read (.strong .acquire .gpu) (.wait c) u1⟩]], []⟩ ∧
  (∀ z, c.eval (.num z) = some (f z == 0)) ∧ W.st t (i + 1) = (S (u1.loaded s pk)).adv

theorem poll_at {t : Thread k} {i a s u x : Nat} {ad : Src Nat} {body : LoopBody Nat} {S : Nat → State} {f : Nat → Nat} (hi : i < (W.runs t).length) (hv : Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1))) (hl : line (W.pc t i) = (none, .spin (.strong .acquire .gpu) (.sp .global) s u ad body x true)) (ha : (W.st t i).val (env k t) ad = some (C.buffer k.r k.r + a))
    (ho : a + s ≤ At.size) (h0 : 0 < s) (hw : 128 % s = 0) (hs : a % s = 0) (hm : x ∈ u :: body.map (·.2.1)) (hS : ∀ z, iter (env k t) (W.st t i) u body z = some (S z)) (hf : ∀ z, (S z).regs x = some (f z)) : W.Polled t i a s S f := by
  obtain ⟨c, u0, u1, pk, h1, h2, -, h3⟩ := Nx.rec_spin (W.nx (List.getElem?_eq_getElem hi)) hl hv ha (W.set.bytes_buf t W.set.gpu ho h0 (Nat.dvd_of_mod_eq_zero hw) hs) hm hS hf
  exact ⟨c, u0, u1, pk, by rw [List.getElem?_eq_getElem hi, h1], h2, h3⟩

/-- **The polls 1342, 1348, 1387 and 3487**, each at its word. -/
theorem polled {t : Thread k} {i a s : Nat} (hi : i < (W.runs t).length) (hv : Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1))) (hpc : W.pc t i ∈ [1342, 1348, 1387, 3487]) {y : Src Nat × Nat} (hy : y ∈ gtaps (line (W.pc t i)).2) (hys : y.2 = s) (ha : (W.st t i).val (env k t) y.1 = some (C.buffer k.r k.r + a))
    (ho : a + s ≤ At.size) (h0 : 0 < s) (hw : 128 % s = 0) (hs : a % s = 0) : ∃ S f, W.Polled t i a s S f ∧ (W.pc t i = 1348 → ∀ z, f z = AluOp.apply (.setp .ne 32 false) [z, 48]) ∧
      (W.pc t i = 1387 → ∃ m, m = AluOp.apply .selp [0, 281474976710655, AluOp.apply (.setp .ne 32 false) [(W.st t i).regs 1052 |>.getD 0, 0]] ∧
        (∀ z, f z = AluOp.apply (.setp .ne 64 false) [AluOp.apply (.and 64) [AluOp.apply (.shr 64 false) [AluOp.apply (.xor 64) [z, m], AluOp.apply (.shl 32) [W.ρ t i 119969, 1]], 3], 0]) ∧ ∀ z, (S z).regs 1051 = some (AluOp.apply (.xor 64) [z, m])) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have R : ∀ {p r : Nat} {tm : Term}, W.pc t i = p → look (bankAt p) r = some tm → (W.st t i).regs r = some (tm.eval (W.ρ t i)) := fun h4 hr => N.on.2 (by rw [show (W.st t i).pc = _ from h4]; exact hr)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases hpc with h | h | h | h <;> rw [h] at hy ⊢
  · rw [l1342] at hy; obtain rfl := List.mem_singleton.1 hy
    subst hys
    have r1 := R h (r := 1013) (by rfl)
    exact ⟨_, _, poll_at hi hv ((congrArg line h).trans l1342) ha ho h0 hw hs (by simp) (fun z => by round [r1]) (fun z => rfl), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · rw [l1348] at hy; obtain rfl := List.mem_singleton.1 hy
    subst hys
    exact ⟨_, _, poll_at hi hv ((congrArg line h).trans l1348) ha ho h0 hw hs (by simp) (fun z => rfl) (fun z => rfl), fun _ _ => rfl, fun h => absurd h (by decide)⟩
  · rw [l1387] at hy; obtain rfl := List.mem_singleton.1 hy
    subst hys
    have r1 := R h (r := 1052) (by rfl)
    have r2 := R h (r := 1050) (tm := .var 119969) (by rfl)
    simp only [Term.eval] at r2
    rw [r1, Option.getD_some]
    exact ⟨_, _, poll_at hi hv ((congrArg line h).trans l1387) ha ho h0 hw hs (by simp) (fun z => by round [r1, r2]) (fun z => rfl), fun h => absurd h (by decide), fun _ => ⟨_, rfl, fun _ => rfl, fun _ => rfl⟩⟩
  · rw [l3487] at hy; obtain rfl := List.mem_singleton.1 hy
    subst hys
    have r1 := R h (r := 2783) (by rfl)
    have r2 := R h (r := 9) (by rfl)
    exact ⟨_, _, poll_at hi hv ((congrArg line h).trans l3487) ha ho h0 hw hs (by simp) (fun z => by round [r1, r2]) (fun z => rfl), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
end World
end Lachesis.MegaMoeEightGpus
