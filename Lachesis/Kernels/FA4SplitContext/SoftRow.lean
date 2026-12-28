import Kernels.FA4SplitContext.PartialObserved
import Kernels.FA4Causal.Num

/-! # Coupling a softmax lane's publications

A transcript records the 64 raw single-precision scores loaded and the
32 packed words stored in each iteration. Its other observations are
the correction factors and, at the end, the denominator. The write of
the reference after the denominator carries one witness for the entire
sequence, keeping the PTX approximation choices common. -/

namespace Lachesis.FA4SplitContext.Soft
open Front Partial
open FA4Causal (G RowTale Opens Moves Weighs Rescaled negInf)
open FA4Causal.V (halfOf)
open Corr.Fix (Final)

structure Transcript where
  raw : Nat → Nat → Nat
  cell : Nat → Nat → Nat
  scale : Nat → Nat
  total : Nat
  fits : ∀ j i, raw j i < 2^32

structure Level where
  top : Nat
  sum : Nat
  shift : Nat
  prob : Nat → Nat

namespace Transcript
variable (D : Transcript)

def score (hi n j i : Nat) :=
  if j = 0 ∧ n ≤ start hi 0+i then negInf else D.raw j i

def weighed (s hi n j : Nat) (z : Level) : Prop :=
  ∀ i < 64, Weighs s z.shift (D.score hi n j i) (z.prob i) (halfOf (D.cell j) i)

def first (s hi n : Nat) (z : Level) : Prop :=
  Opens s (twice (D.score hi n 0)) z.top z.shift ∧ D.weighed s hi n 0 z ∧
    Summed none z.prob z.sum

def later (s hi n j : Nat) (x z : Level) : Prop :=
  Moves s (twice (D.score hi n (j+1))) x.top z.top (D.scale (j+1)) z.shift ∧
    D.weighed s hi n (j+1) z ∧
    ∃ w, G .mul [x.sum,D.scale (j+1)] w ∧ Summed (some w) z.prob z.sum

def done (s hi n j m u : Nat) : Prop :=
  ∃ a : Nat → Level, (a j).top = m ∧ (a j).sum = u ∧
    D.first s hi n (a 0) ∧ ∀ k < j, D.later s hi n k (a k) (a (k+1))

variable {D} {s hi n j m u r v : Nat} {p : Nat → Nat}

theorem begin_ (open_ : Opens s (twice (D.score hi n 0)) m r)
    (weigh : ∀ i < 64, Weighs s r (D.score hi n 0 i) (p i) (halfOf (D.cell 0) i))
    (sum : Summed none p u) : D.done s hi n 0 m u :=
  ⟨fun _ => ⟨m,u,r,p⟩,rfl,rfl,⟨open_,weigh,sum⟩,fun _ h => by omega⟩

theorem advance {m' u' : Nat} (d : D.done s hi n j m u)
    (move : Moves s (twice (D.score hi n (j+1))) m m' (D.scale (j+1)) r)
    (weigh : ∀ i < 64, Weighs s r (D.score hi n (j+1) i) (p i) (halfOf (D.cell (j+1)) i))
    (sum : ∃ w, G .mul [u,D.scale (j+1)] w ∧ Summed (some w) p u') :
    D.done s hi n (j+1) m' u' := by
  obtain ⟨a,rfl,rfl,f,l⟩ := d
  let b := fun k => if k=j+1 then (⟨m',u',r,p⟩ : Level) else a k
  refine ⟨b,by simp [b],by simp [b],by simpa [b] using f,?_⟩
  intro k hk
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|lt
  · simp only [b,show k ≠ k+1 by omega,↓reduceIte]
    exact ⟨move,weigh,sum⟩
  simpa only [b,show k≠j+1 by omega,show k+1≠j+1 by omega,↓reduceIte] using l k lt

variable {c : Call} {p f a : Launched} {b i h e x l : Nat} {F : Final}

theorem observed (H : Host c p f a) (hb : b < c.batch) (hs : s < c.count b)
    (scores : ∀ j < high c b s - low c b s, ∀ m < 64,
      let key := start (high c b s) j + m
      key < c.nk b → Products 12 (input c f.ℓ .q (c.q b+i) h) (input c f.ℓ .k (c.k b+key) h)
        0 (D.raw j m))
    (d : D.done (f.ℓ.arg 12) (high c b s) (c.nk b) (high c b s-low c b s-1) F.ref F.total)
    (O : Nat → Nat)
    (zero : Products 4 (halfOf (D.cell 0))
      (fun m => column c f.ℓ b h e (start (high c b s) 0 + m)) 0 (O 0))
    (next : ∀ j, j+1 < high c b s-low c b s →
      ∃ w, Rescaled (D.scale (j+1)) (O j) w ∧ Products 4 (halfOf (D.cell (j+1)))
        (fun m => column c f.ℓ b h e (start (high c b s) (j+1) + m)) w (O (j+1)))
    (out : F.vector (O (high c b s-low c b s-1)) x) (log : F.log (f.ℓ.arg 12) l) :
    Observed c f.ℓ b i h e s x l := by
  obtain ⟨a,ref,total,⟨open_,weigh,sum⟩,after⟩ := d
  let t : RowTale := ⟨fun j => (a j).top,fun j => (a j).shift,D.scale,fun j => (a j).sum,O,
    fun j => (a j).prob,fun j => halfOf (D.cell j)⟩
  refine ⟨t,D.score (high c b s) (c.nk b),F,?_,?_,ref.symm,total.symm,out,log⟩
  · intro j hj m hm key
    refine ⟨fun live => ?_,fun masked => ?_⟩
    · rw [score,if_neg (by rintro ⟨rfl,h⟩; exact (not_lt.mpr h) live)]
      exact scores j hj m hm live
    have first := (limits H hb hs).2.2.1
    have lt : 64*(high c b s-1) < c.nk b := first.trans_le (min_le_left _ _)
    have eq : j = 0 := by unfold key start at masked; omega
    subst j
    exact if_pos ⟨rfl,masked⟩
  refine ⟨open_,fun j hj => (after j (by omega)).1,?_,sum,
    fun j hj => (after j (by omega)).2.2,zero,next⟩
  rintro (_|j) hj
  · exact weigh
  exact (after j (by omega)).2.1

end Transcript
end Lachesis.FA4SplitContext.Soft
