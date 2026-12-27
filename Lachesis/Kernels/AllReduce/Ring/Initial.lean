import Kernels.AllReduce.Ring.Bytes
import Kernels.AllReduce.Contract
import Proofs.Kit.Param

/-! # The value of a word read from the initial bytes -/

namespace Lachesis.AllReduce
open Front Exec

namespace globalBytes

/-- A host word's byte as an initial value of the whole program. -/
theorem start_byte {S : Launches} {m off n y i : Nat}
    (start : Starts S m off n y) (hi : i < n) :
    S.prog.init (none, .heap m (off+i)) = .num (y / 256^i % 256) := by
  obtain ⟨b,hb,v⟩ := Option.map_eq_some_iff.mp (start _ hi)
  simp only [Launches.prog, hb, v]

theorem eight {S : Launches} {runs} {E : Type} {X : Exec _ E}
    (graph : S.prog.ExecutesUpTo runs X) {m off n : Nat} :
    ∀ l ∈ globalBytes m off n, (X.space l).bits = 8 := by
  intro l hl
  obtain ⟨_,_,rfl⟩ := mem.mp hl
  rw [graph.space]
  rfl

/-- Suitable for the initial marker in `Word.Good.first` as well as the
turn and block count. Each byte can have its own initial event. -/
theorem read_init {S : Launches} {runs} {E : Type} {X : Exec _ E}
    (graph : S.prog.ExecutesUpTo runs X) (h : X.Admitted) {m off n y : Nat}
    {r : E} (hr : X.Reads r) (fp : X.fp r = globalBytes m off n)
    (start : Starts S m off n y) (size : y < 256^n)
    (init : ∀ l ∈ globalBytes m off n, ∃ w, X.IsInit w ∧ X.rf w l r) :
    X.rv r = .num y := by
  have src (w l) (rf : X.rf w l r) : X.IsInit w := by
    have hl := (h.wf.rf_wf w l r rf).2.2.2
    rw [In, fp] at hl
    obtain ⟨a,ha,ea⟩ := init l hl
    exact h.wf.rf_unique _ _ _ _ ea rf ▸ ha
  have bytes := eight (m := m) (off := off) (n := n) graph
  obtain ⟨x,hx,eq⟩ := rv_of_inits h hr fp y src (by
    intro i l v w hi he
    have lt := (List.getElem?_eq_some_iff.mp hi).1
    rw [length] at lt
    obtain rfl := Option.some.inj (hi.symm.trans (get lt))
    exact (graph.initial_value he).trans (start_byte start lt)) bytes
  have small := h.rv_num_lt hr hx
  rw [fp, width_sum bytes, length, pow_mul] at small
  change x < 256^n at small
  rw [length, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt size] at eq
  rwa [← eq]

end globalBytes
end Lachesis.AllReduce
