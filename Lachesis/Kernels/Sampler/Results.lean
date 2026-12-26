import Kernels.Sampler.Claim
import Kernels.Sampler.Law

/-!
# How far the kernel is from exact top-k and top-p sampling

In every complete execution of every launch that `Contract` admits, whatever the bits of the probabilities, thresholds, seeds and offsets, each block reads global memory
only from its own output's inputs, as the launch gave them, and nothing is written but the two outputs (`Output`, `Algorithm.lean`). For a vocabulary under `2 ^ 31` each
output's token and flag are those of the rejection sampler in 32-bit floats, on the generator's numbers; out of candidates, it writes token 0 and clears the flag.

**What it tells who samples with it.** Exact sampling keeps the tokens that top-k and top-p leave and draws one of them, each with its
probability's share of theirs. The kernel does this in 32-bit floats, by drawing again until a kept token comes.

`Accurate` says what the floats change in one draw: the token written is the very one exact arithmetic would write, had
each random fraction and top-p been off by at most `slack V`, `(V + 65536) / 2 ^ 32`, under 0.005 % for a vocabulary of 128K. So a token
that top-k rules out is never written, and one that top-p rules out only if the tokens more probable than it weigh less than top-p and
that margin. The first round's fraction may be off by as much again as the row's sum is from 1, for the kernel takes the row to be
normalized; the later rounds use what it has added up itself.

`Samples` says what that makes of the token's chances: it is what the kernel's algorithm (`Writes`) gives for the generator's numbers, and for truly
random ones the algorithm draws from the kept tokens in proportion to their probabilities, any set of them with the right chance to within a
stated bound (`Samples`, `Law.lean`). For a row that sums to 1 within `10⁻⁵` that is 0.2 percentage points where at most 1,000 tokens are kept that weigh at least 0.7 of the row, but **8.6 where nothing is cut from a
vocabulary of 131,072, and 10.1 from one of 151,936**. SGLang sends such a row here when another of its batch asks for top-k or top-p, and none for min-p or a seed (its `sampler.py:216, 368, 390-404`). That the generator's numbers behave like truly random
ones is not proved, and nothing is said of two outputs together: calls that reuse a seed and offset reuse the numbers.

"Kept" is by both limits on the whole row: a token of positive probability is kept when fewer than k tokens are strictly more probable and these weigh less than top-p.
So tokens tied at the limit are all kept.

Both ask that the vocabulary be under `2 ^ 31`, the row's numbers in `[0, 1]` and one of them normal, top-k at least 1 and top-p positive, normal and finite.
-/
namespace Lachesis.Sampler
open text (program decoded)
open Front.KLaunch (arg)
open Front Lachesis.Float
open Sampling

section
open Exec
open Lockstep hiding arg Written
variable {ℓ : KLaunch}

/-- **What a complete execution leaves**: `Output`, but for what is sampled: each output's token and flag say an `s` that `Says` allows. -/
theorem output {Says : Fin ℓ.nctas → Option Nat → Prop} (won : Won ℓ Says) (hc : ℓ.Admits program ∧ Contract ℓ program)
    {rs} (hr : (ℓ.prog program).Runs rs) (complete : (ℓ.prog program).Complete rs) {E : Type} {X : Exec _ E}
    (hx : (ℓ.prog program).Executes rs X) (ha : X.Admitted) :
    (∀ r l, X.Reads r → X.In r l → X.space l = .global → Among ℓ (sources ℓ program (X.ctaOf r)) l ∧ ∃ w, X.IsInit w ∧ X.rf w l r) ∧
    (V ℓ < 2 ^ 31 → ∀ b < B ℓ, ∃ c : Fin ℓ.nctas, c.val = b ∧ ∃ s, Says c s ∧
      Written ℓ X b (Sampling.tokens ℓ + 4 * b) 4 (s.getD 0) ∧ Written ℓ X b (valid ℓ + b) 1 (if s.isSome then 1 else 0)) ∧
    ∀ w l, X.Writes w → ¬X.IsInit w → X.In w l → X.space l = .global → Among ℓ (outputs ℓ) l := by
  have shape := (shape_of hc).threads
  have grid : ℓ.nctas = B ℓ := by simp [KLaunch.nctas, B, PTX.vol, (shape_of hc).grid]
  obtain ⟨N, win⟩ := won
  obtain ⟨x, K, fin⟩ := finishes plain (by rw [shape]) (by rw [shape]; decide) win hr complete hx ha
  choose C fin seen using fin
  let v := fullView hr hx ha x
  have cb (c : Fin ℓ.nctas) : c.val < B ℓ := grid ▸ c.isLt
  have space : X.space = program.V.spaceOf := by obtain ⟨_, -, -, -, -, -, -, h, -⟩ := v.index.part.events; exact h
  have did {e : E} {c u i fp k} (h : v.Access e (c, u) i fp k) : (C c).seen u fp k := (seen c u fp k).mpr ⟨i, h.acc⟩
  -- a write of an output's byte is of that output
  have writer {e : E} {l : Loc} (hw : X.Writes e) (hl : X.In e l) (hi : ¬X.IsInit e) (hs : program.V.spaceOf l = .global) :
      ∃ c u i fp y, v.Access e (c, u) i fp (.write y) ∧ l ∈ fp ∧
        (Mine ℓ (Sampling.tokens ℓ + 4 * c) 4 fp ∨ Mine ℓ (valid ℓ + c) 1 fp) := by
    rcases v.events plain e (K.clean e) with ⟨l, h⟩ | ⟨⟨c, u⟩, i, fp, k, h⟩ | ⟨t, h⟩ | ⟨t, q, k, ⟨μ, l, o, ins, h⟩ | h⟩
    · exact (hi ⟨_, _, h⟩).elim
    · have hl' := h.mem.mp hl
      obtain ⟨y, rfl, h'⟩ := (fin c).writes u fp k (did h) (h.writes.mp hw) l hl' hs
      exact ⟨c, u, i, fp, y, h, hl', h'⟩
    · obtain ⟨-, l', h1, h2, -⟩ := h.obj
      have h1 : X.fp e = [l'] := h1
      obtain rfl : l = l' := by simpa [Exec.In, h1] using hl
      rw [h2] at hs; cases hs
    · have h : X.ev e = _ := h
      simp [Exec.Writes, Exec.acc?, h] at hw
    · have h : X.ev e = _ := h
      simp [Exec.Writes, Exec.acc?, h] at hw
  refine ⟨fun r l hrd hl hs => ?_, fun small b hb => ?_, fun w l hw hi hl hs => ?_⟩
  · rw [space] at hs
    rcases v.events plain r (K.clean r) with ⟨l, h⟩ | ⟨⟨c, u⟩, i, fp, k, h⟩ | ⟨t, h⟩ | ⟨t, q, k, ⟨μ, l, o, ins, h⟩ | h⟩
    · have h : X.ev r = _ := h
      simp [Exec.Reads, Exec.acc?, h] at hrd
    · have hl' := h.mem.mp hl
      have among := (fin c).reads u fp k (did h) (h.reads.mp hrd) l hl' hs
      have hcta : X.ctaOf r = c := h.cta
      rw [hcta]
      refine ⟨among, ?_⟩
      obtain ⟨w, hrf⟩ := ha.wf.rf_total r l hrd hl
      refine ⟨w, ?_, hrf⟩
      by_contra hi
      obtain ⟨hw, -, hwl, -⟩ := ha.wf.rf_wf w l r hrf
      obtain ⟨c', u', i', fp', y, -, hin, mine⟩ := writer hw hwl hi hs
      obtain ⟨z, hz, j, hj, hloc⟩ := among
      obtain ⟨-, -, far⟩ := apart_out hc (cb c) (cb c')
      rcases mine with mine | mine <;> obtain ⟨j', hj', hloc'⟩ := mine.get hin
      · exact (far z hz j hj).1 j' hj' (allocLoc_inj hloc hloc')
      · exact (far z hz j hj).2 j' hj' (allocLoc_inj hloc hloc')
    · obtain ⟨-, l', h1, h2, -⟩ := h.obj
      have h1 : X.fp r = [l'] := h1
      obtain rfl : l = l' := by simpa [Exec.In, h1] using hl
      rw [h2] at hs; cases hs
    · have h : X.ev r = _ := h
      simp [Exec.Reads, Exec.acc?, h] at hrd
    · have h : X.ev r = _ := h
      simp [Exec.Reads, Exec.acc?, h] at hrd
  · -- the last write of an output whose writes are all one
    have written {a n y : Nat} (pos : 0 < n) {fp : List Loc} (mine : Mine ℓ a n fp) {c : Fin ℓ.nctas} {u}
        (one : (C c).seen u fp (.write y)) (all : ∀ u z, (C c).seen u fp (.write z) → z = y)
        (own : ∀ {e : E} {l c' u i fp' z}, v.Access e (c', u) i fp' (.write z) → l ∈ fp → l ∈ fp' →
          program.V.spaceOf l = .global → c' = c ∧ fp' = fp) : Written ℓ X c a n y := by
      obtain ⟨l0, hl0, h0⟩ := mine.at_ pos
      have in0 := List.mem_of_getElem? h0
      obtain ⟨i, r, hr', hacc⟩ := (seen c u fp _).mp one
      obtain ⟨e0, he0⟩ := v.access plain hr' hacc (List.getElem?_eq_some_iff.mp hr').1
      obtain ⟨⟨s, hs⟩, ⟨u', i', z, h⟩, top⟩ := (View.founded v l0).2.has_min {w | ∃ u i z, v.Access w.1 (c, u) i fp (.write z)}
        ⟨⟨e0, he0.writes.mpr (by simp), he0.mem.mpr in0⟩, u, i, y, he0⟩
      obtain rfl := all u' z (did h)
      obtain ⟨op, ev, -⟩ := id h.ev
      refine ⟨s, ⟨_, _, _, _, ev⟩, hs.1, h.cta, h.value, fun j hj => ?_⟩
      obtain ⟨l, hl, hf⟩ := mine.at_ hj
      refine ⟨l, hl, by have := h.fp_eq; change X.fp s = _ at this; rw [this]; exact hf, fun w hw hco => ?_⟩
      have hin := List.mem_of_getElem? hf
      have ww := (ha.wf.co_wf s w hco).2.1
      have hi : ¬X.IsInit w := fun hi => ha.co_cycle hco (ha.wf.co_init w s hi hs.1 ⟨l, hw, h.mem.mpr hin⟩
        (by rintro rfl; exact ha.wf.co_irrefl _ hco))
      obtain ⟨c', u1, i1, fp1, z1, h1, hl1, -⟩ := writer ww hw hi (allocLoc_global hl)
      obtain ⟨rfl, rfl⟩ := own h1 hin hl1 (allocLoc_global hl)
      exact top ⟨w, ww, h1.mem.mpr in0⟩ ⟨u1, i1, z1, h1⟩ hco
    obtain ⟨c, rfl⟩ : ∃ c : Fin ℓ.nctas, c.val = b := ⟨⟨b, grid ▸ hb⟩, rfl⟩
    obtain ⟨s, sampled, writes⟩ := (fin c).sampled small
    have alloc : (∀ j < 4, (ℓ.allocLoc 1 (Sampling.tokens ℓ + 4 * c + j)).isSome) ∧
        ∀ j < 1, (ℓ.allocLoc 1 (valid ℓ + c + j)).isSome := by
      obtain ⟨_, -, -, -, -, -, -, -, -, -, -, al, -⟩ := id hc
      constructor
      · intro j hj
        rw [Nat.add_assoc]
        exact al _ out_token (4 * c + j) (by change _ < 4 * B ℓ; omega)
      · intro j hj
        rw [Nat.add_assoc]
        exact al _ out_valid (c + j) (by change _ < B ℓ; omega)
    -- whose write a byte of an output is
    have own {e : E} {l c' u i fp' z} (h : v.Access e (c', u) i fp' (.write z)) (hl' : l ∈ fp') (hs : program.V.spaceOf l = .global) :
        Mine ℓ (Sampling.tokens ℓ + 4 * c') 4 fp' ∨ Mine ℓ (valid ℓ + c') 1 fp' := by
      obtain ⟨_, -, h'⟩ := (fin c').writes u fp' _ (did h) (by simp) l hl' hs
      exact h'
    obtain ⟨f1, m1⟩ := mine_exists alloc.1
    obtain ⟨f2, m2⟩ := mine_exists alloc.2
    obtain ⟨⟨u1, one1⟩, all1⟩ := (writes f1).1 m1
    obtain ⟨⟨u2, one2⟩, all2⟩ := (writes f2).2 m2
    refine ⟨c, rfl, s, sampled, written (by decide) m1 one1 all1 fun {e l c' u i fp' z} h hl hl' hs => ?_,
      written (by decide) m2 one2 all2 fun {e l c' u i fp' z} h hl hl' hs => ?_⟩
    · obtain ⟨same, far, -⟩ := apart_out hc (cb c) (cb c')
      obtain ⟨j, hj, e1⟩ := m1.get hl
      rcases own h hl' hs with m | m <;> obtain ⟨j', hj', e2⟩ := m.get hl'
      · obtain rfl : c' = c := (Fin.ext (same j hj j' hj' (allocLoc_inj e1 e2))).symm
        exact ⟨rfl, Option.some.inj (m.symm.trans m1)⟩
      · exact (far j hj j' hj' (allocLoc_inj e1 e2)).elim
    · obtain ⟨-, far, -⟩ := apart_out hc (cb c') (cb c)
      obtain ⟨j, hj, e1⟩ := m2.get hl
      rcases own h hl' hs with m | m <;> obtain ⟨j', hj', e2⟩ := m.get hl'
      · exact (far j' hj' j hj (allocLoc_inj e2 e1)).elim
      · obtain rfl : c' = c := Fin.ext (by have := allocLoc_inj e1 e2; omega)
        exact ⟨rfl, Option.some.inj (m.symm.trans m2)⟩
  · rw [space] at hs
    obtain ⟨c, u, i, fp, y, h, hin, mine⟩ := writer hw hl hi hs
    rcases mine with mine | mine <;> obtain ⟨j, hj, e⟩ := mine.get hin
    · exact ⟨_, out_token, 4 * c + j, by have := cb c; change _ < 4 * B ℓ; omega, by rw [← e, Nat.add_assoc]⟩
    · exact ⟨_, out_valid, c + j, by have := cb c; change _ < B ℓ; omega, by rw [← e, Nat.add_assoc]⟩

end

/-- **Token `s` is what exact arithmetic writes for output `b`**, with a top-p off by at most `slack` of it, and random fractions off by at
most `slack`, the first also by as much as the row's sum misses 1. -/
def Accurate (ℓ : KLaunch) (d : KDecoded) (b s : Nat) : Prop := ∃ (p' : ℝ) (r' : Nat → ℝ),
  |p' - real (topP ℓ d b)| ≤ slack (V ℓ) * real (topP ℓ d b) ∧
  (∀ t, 0 ≤ r' t ∧ r' t < 1 ∧ |r' t - fraction (random (seed ℓ d b) (offset ℓ d b) b t)| ≤
    slack (V ℓ) + if t = 0 then |1 - ∑ j ∈ Finset.range (V ℓ), real (prob ℓ d b j)| else 0) ∧
  Exact (prob ℓ d b) (V ℓ) (topK ℓ d b) p' r' 0 s

/-- Every complete execution respects the global memory contract and implements the sampler.
On probability rows, the valid token is an accurate draw, and the algorithm has the stated law. -/
def Results : Prop := ∀ (ℓ : KLaunch) d, decodeKernelText text = .ok d → ℓ.Admits d → Contract ℓ d →
    ∀ runs, (ℓ.prog d).Issued runs → (ℓ.prog d).Complete runs → ∀ (E : Type) (X : Exec _ E),
    (ℓ.prog d).Executes runs X → X.Admitted → Output ℓ d X ∧
    (V ℓ < 2 ^ 31 → ∀ b < B ℓ, (∀ j < V ℓ, prob ℓ d b j ≤ 0x3F800000) → (∃ j < V ℓ, 0x00800000 ≤ prob ℓ d b j) →
      0 < topK ℓ d b → 0x00800000 ≤ topP ℓ d b ∧ topP ℓ d b < 0x7F800000 →
      (∃ s, Written ℓ X b (Sampling.tokens ℓ + 4 * b) 4 s ∧ Written ℓ X b (valid ℓ + b) 1 1 ∧
        Writes (prob ℓ d b) (V ℓ) (topK ℓ d b) (topP ℓ d b) (random (seed ℓ d b) (offset ℓ d b) b) s ∧ Accurate ℓ d b s) ∧
      Samples (prob ℓ d b) (V ℓ) (topK ℓ d b) (topP ℓ d b))

theorem results : Results := by
  intro ℓ d hd adm host runs issued complete E X hx ha
  obtain rfl := Except.ok.inj (hd.symm.trans decoded)
  have hc := And.intro adm host
  have hr : (ℓ.prog program).Runs runs := ⟨fun t => (complete t).imp fun _ h => h.1, issued.2⟩
  obtain ⟨h1, h2, h3⟩ := output (won hc) hc hr complete hx ha
  refine ⟨⟨h1, fun small b hb => ?_, h3⟩, fun small b hb unit some_ hk hp => ?_⟩
  · obtain ⟨c, rfl, s, does, w⟩ := h2 small b hb
    exact ⟨s, does.sampled (known_of hc c) small, w⟩
  obtain ⟨c, rfl, s, does, w1, w2⟩ := h2 small b hb
  have same : chunks ℓ = (V ℓ + 4095) / 4096 := by unfold chunks voc; have : V ℓ = arg ℓ 8 := rfl; omega
  unfold Does at does
  rw [same] at does
  obtain ⟨y, p', r', rfl, h1, h2, h3⟩ := exact_of_drawn small unit some_ hk hp (fun t => random_lt ..)
    (weights (known_of hc c).probs (by omega) (by omega)) does
  exact ⟨⟨y, w1, w2, does, p', r', h1, h2, h3⟩, law small unit some_ hk hp⟩

#print axioms results

end Lachesis.Sampler
