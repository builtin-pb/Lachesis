import Kernels.MegaMoeEightGpus.UseL
import Kernels.MegaMoeEightGpus.UsesAll

/-! # Four fields of `Rooms`: where a kernel reaches at all, the matrices and the tokens -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

variable {k : Job} {C : Calls} {W : World k C}
namespace World
/-- What touches a byte of global memory reads or writes: a meeting's word is no such byte. -/
theorem Mine.reaches {e : W.E} {m o : Nat} (hM : W.Mine e) (h : W.H.In e (none, .heap m o)) : W.H.IsMemOp e := by
  obtain ⟨t, ⟨i, j, x, he⟩ | ⟨i0, b, n, x, he, -⟩⟩ := hM.cases
  · obtain ⟨i', n, rc, h1, hr, hx⟩ := own_pos he
    cases h1
    cases x with
    | acc a => rcases a with ⟨f, op⟩; cases op <;> simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, he, Op.mapR, Op.reads, Op.writes]
    | meet l y z =>
      exfalso
      obtain ⟨g, i1, -, F⟩ := stepFacts (valid_of_ev he (by simp) hr)
      have h1 := (F.meet l y z ⟨j, n, hx⟩).2.2.1
      rw [env_meet] at h1; subst h1
      unfold Exec.In at h
      rw [fp_own_lone he (by intro l hl; rw [List.mem_singleton.1 hl]; infer_instance)] at h
      cases List.mem_singleton.1 h
    | _ => unfold Exec.In at h; rw [fp_own he] at h; cases h
  · rcases b with ⟨f, op⟩; cases op <;> simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, he, Op.reads, Op.writes]

/-- **`Rooms.abroad`.** -/
theorem room_abroad (Kn : Experts W) (TN : ToldAll W) {e : W.E} {q o : Nat} (hM : W.Mine e) (hmo : W.H.IsMemOp e) (hq : q < 8) (hl : W.H.In e (bufOf q o)) : o < At.size ∧ (q = k.r ∨ MegaMoeEightGpus.Shared o) :=
  have h := spot (fun hi hp hpc => fetch_at Kn hi hp hpc) tails TN hM hmo hq hl
  ⟨h.1, h.2.1⟩

/-- **`Rooms.rest`.** -/
theorem room_rest (Kn : Experts W) (TN : ToldAll W) {e : W.E} {o : Nat} (hM : W.Mine e) (hmo : W.H.IsMemOp e) (hl : W.H.In e (buf k o)) : Rest_ o :=
  (spot (fun hi hp hpc => fetch_at Kn hi hp hpc) tails TN hM hmo W.set.gpu hl).2.2.elim .inl And.right

/-- **`Rooms.matrices`.** -/
theorem room_matrices (TN : ToldAll W) (x : Arr) (hx : x ≠ .output) (b : Nat) : Unwritten W (tenOf k x b) := fun hM hl => matrices_read tails TN hx hM (Mine.reaches hM hl) hl

/-- **`Rooms.tokens`.** -/
theorem room_tokens (U : W.X.Each Uses) (B : Begins W) (Kn : Experts W) (S : Sums W) (N : Counted W.X) (O : Opened W) {e : W.E} {q o : Nat} (hM : W.Mine e) (hmo : W.H.IsMemOp e) (hq : q < 8) (h1 : At.token ≤ o) (h2 : o < At.sharedInner) (hl : W.H.In e (bufOf q o)) :
    (W.H.Data e ∧ ¬W.H.Writes e) ∧ W.H.proxy e ≠ .tensormap ∧ W.H.proxy e ≠ .texture ∧ (q = k.r ∧ PastWait W e ∨ ∃ (d : Fin 8) (x : Fin 48) (p : W.E), d.val = k.r ∧ W.X.ranks.poll k.j d x p ∧ Behind_ W p e ∧ ∀ {s d' : Fin 8} {a}, s.val = k.r → W.X.ranks.leave k.j s d' a → W.H.BaseCause e a) :=
  World.tokens U B Kn tails (told_all S N) S O hM hmo hq h1 h2 hl
end World
end Lachesis.MegaMoeEightGpus
