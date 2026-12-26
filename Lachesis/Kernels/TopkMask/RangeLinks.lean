import Kernels.TopkMask.RangeRead
import Kernels.TopkMask.RangeOutputs
import Kernels.TopkMask.RangeStageEvents

/-! # From individual vector stores to the input word they used

The input read precedes the store, even for element zero in a
singleton vector. Its value is known in the admitted portion of a
stall as well as in an execution that has completed. -/

namespace Lachesis.TopkMask
open Front Exec VectorPass
variable {S : Launches} {t : S.Thread} {H : History S} {E : H.E}
  {r n k m i j l e pc : Nat} {x : Ev (Option Nat × Loc)} {z : Record}
  {xs : Actions} {o : Replies} {f ld st : Nat → Nat}

theorem mask_bound (p x : Nat) (hx : x < 2^32) : mask x p < 2^32 := by
  unfold mask
  split <;> first | exact hx | decide

private theorem History.Earlier.input (earlier : H.Earlier t n xs i) (layout : H.Layout)
    (hr : r < rows S.launches[t.1].ℓ)
    (he : H.X.ev E = .own t (t,n) k x)
    (hj : j < count t) (hl : l < 4) {a : Nat} {y : Told}
    (lt : a < i) (hit : xs[a]? = some (pc,z))
    (own : (z.own[0]?).bind (·[l]?) =
      some (.acc ⟨heapWord t r j l 2, .read .weak .ret (y.own l)⟩)) (p : Pick) :
    (y.own l).loaded 4 (p.num l) = logit S.launches[t.1].ℓ r (col t j l) := by
  obtain ⟨q, hq, hz⟩ := earlier lt hit
  have hread : ownAt H.runs t q 0 l =
      some (.acc ⟨heapWord t r j l 2, .read .weak .ret (y.own l)⟩) := by
    rw [ownAt, hz]
    exact own
  obtain ⟨_, hw⟩ := H.earlier he (.inl hq) hread
  have eq := layout.logit_load hr (col_bound H hj hl) hw
  rw [eq, Val.loaded, Nat.mod_eq_of_lt (logit_lt ..)]

namespace VectorPass.Outputs
variable (h : Outputs t r f ld st o xs)
include h

theorem writer (hit : xs[i]? = some (pc,z)) (own : (z.own[k]?).bind (·[l]?) = some x)
    (he : H.X.ev E = .own t (t,n) k x) (hw : H.X.Writes E) :
    ∃ j < count t, l < 4 ∧ i = 2*j+1 ∧ pc = st j ∧
      H.Word E t 3 (offset S.launches[t.1].ℓ r (col t j l)) ∧
      H.X.wv E = .num (value f (o j).1 (o j).2 l) := by
  obtain ⟨j, hj, _, hl, ⟨_, _, rfl⟩ | ⟨hi, hp, rfl⟩⟩ := h.classify hit own
  · rw [Writes, acc?, he] at hw
    contradiction
  exact ⟨j, hj, hl, hi, hp, H.word_of_write he⟩

theorem correct (hit : xs[i]? = some (pc,z)) (own : (z.own[k]?).bind (·[l]?) = some x)
    (he : H.X.ev E = .own t (t,n) k x) (hw : H.X.Writes E)
    (layout : H.Layout) (hr : r < rows S.launches[t.1].ℓ)
    (earlier : H.Earlier t n xs i) (bounded : ∀ a < 2^32, f a < 2^32) :
    ∃ j < count t, l < 4 ∧ i = 2*j+1 ∧ pc = st j ∧
      H.Word E t 3 (offset S.launches[t.1].ℓ r (col t j l)) ∧
      H.X.wv E = .num (f (logit S.launches[t.1].ℓ r (col t j l))) := by
  obtain ⟨j, hj, hl, hi, hp, word, eq⟩ := h.writer hit own he hw
  obtain ⟨_, get, sub⟩ := h.read hj hl
  have loaded := earlier.input layout hr he hj hl (y := (o j).1) (by omega) get sub (o j).2
  refine ⟨j, hj, hl, hi, hp, word, ?_⟩
  rw [eq, value, loaded, Nat.mod_eq_of_lt (bounded _ (logit_lt ..))]

theorem exists_write (exec : S.prog.Executes H.runs H.X) (hj : j < count t) (he : e < 4)
    (ran : ∀ z, xs[2*j+1]? = some (st j,z) → ∃ n : Nat, (H.runs t)[n]? = some z) :
    ∃ E, H.Word E t 3 (offset S.launches[t.1].ℓ r (col t j e)) := by
  obtain ⟨z, hit, sub⟩ := h.write hj he
  obtain ⟨n, hz⟩ := ran z hit
  have own : ownAt H.runs t n 0 e = some (.acc
      ⟨heapWord t r j e 3, .write .weak (value f (o j).1 (o j).2 e)⟩) := by
    rw [ownAt, hz]
    exact sub
  obtain ⟨E, hE⟩ := exec.own_event own
  exact ⟨E, (H.word_of_write hE).1⟩

end VectorPass.Outputs

namespace Stage

theorem correct (hit : (script t r Script.finish m o)[i]? = some (pc,z))
    (own : (z.own[k]?).bind (·[l]?) = some x)
    (he : H.X.ev E = .own t (t,n) k x) (hw : H.X.Writes E)
    (layout : H.Layout) (hr : r < rows S.launches[t.1].ℓ)
    (earlier : H.Earlier t n (script t r Script.finish m o) i) :
    ∃ j < count t, ∃ e < 4, l = slot t j e ∧ i = writeAt t j e ∧
      pc = tag 220 (235 + 4*e) (252 + 4*e) (count t) j ∧
      x = .acc ⟨word t j e, .write .weak (key (logit S.launches[t.1].ℓ r (col t j e)))⟩ := by
  obtain ⟨j, hj, _, ⟨_, _, _, rfl⟩ | ⟨e, he', hl, hi, hp, eq⟩⟩ := classify hit own
  · rw [Writes, acc?, he] at hw
    contradiction
  obtain ⟨_, get, sub⟩ := read t r m o hj he'
  have lt : readAt t j < i := by rw [hi]; exact (ordered he').1
  have loaded := earlier.input layout hr he hj he' (y := (o j).1) lt get sub (o j).2
  refine ⟨j, hj, e, he', hl, hi, hp, ?_⟩
  rw [eq, value, loaded, make_eq (logit_lt ..), Nat.mod_eq_of_lt (Radix.key_lt _)]

end Stage
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.VectorPass.Outputs.correct
#print axioms Lachesis.TopkMask.Stage.correct
