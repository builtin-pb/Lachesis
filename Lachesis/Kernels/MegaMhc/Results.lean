import Kernels.MegaMhc.Contract
import Kernels.MegaMhc.Row
import Kernels.MegaMhc.Scaling

/-! # The words left by each call

Y is written twice. The last writer of each byte matters, including when
both the intermediate and final value happen to be zero. Only counters
span calls. Row.lean gives the arithmetic, Scaling.lean the scaling's error bound.
-/

namespace Lachesis.MegaMhc
open Front

/-- Read a row at launch entry. Each BF16 array contains whole pairs. -/
def input (k : KLaunch) (r : Nat) : RowInput :=
  let word := fun b i => k.word (Buf.addr k b + 4*i)
  let half := fun b i => (word b (i/2)).field (2 * (i%2)) 2
  let mix := k.arg 8
  let norm := k.arg 9
  { x := fun h => half .x (r*5120+h)
    residual := fun j h => half .residual ((4*r+j)*5120+h)
    pre := fun i => word .pre (4*r+i)
    post := fun i => word .post (4*r+i)
    comb := fun i j => word .comb (16*r+4*i+j)
    fn := fun i j h => word .fn ((4*i+j)*5120+h)
    scales := word .scales, bases := word .bases, weight := half .weight
    hcNormEps := mix.field 40 4, preEps := mix.field 44 4, postScale := mix.field 48 4
    sinkhornEps := mix.field 52 4, iters := mix.field 56 4
    normEps := norm.field 16 4, normScale := norm.field 20 4 }

section
variable {Th Cta Clu E : Type} [Inhabited Cta] {host : HostProgram Clu (Option Nat × Loc)}
  (X : Exec (ids Th Cta Clu (Option Nat × Loc) host) E)

/-- Includes asynchronous copies and reductions on a thread's behalf. -/
def Store (j : Nat) (e : E) (l : Option Nat × Loc) : Prop :=
  X.Writes e ∧ X.In e l ∧ ∃ t, X.thOf e = some t ∧ X.launchOf t = j

def Leaves (j : Nat) (l : Option Nat × Loc) (v : Nat) : Prop :=
  ∃ e, Store X j e l ∧ (∀ w, Store X j w l → w = e ∨ X.co w e) ∧
    ∀ i, (X.fp e)[i]? = some l → (X.wv e).part 8 i = some v

/-- Every byte has a writer in this call. -/
def Output (j : Nat) (b : Buf) (width index v : Nat) : Prop :=
  v < 256^width ∧ ∀ i < width,
    Leaves X j (none, .heap (memory j (buffers.idxOf b)) (width*index+i)) (bits v (8*i) 8)

def Row (j : Nat) (k : KLaunch) (r : Nat) : Prop :=
  let a := input k r
  ∃ b logits, Computes a b logits ∧
    Scaling.Gain a.sinkhornEps logits b.comb ∧
    Scaling.Accurate a.iters a.sinkhornEps logits b.comb ∧
    (∀ h < 5120, Output X j .y 2 (r*5120+h) (b.y h)) ∧
    ∀ i < 4, Output X j .newPre 4 (4*r+i) (b.pre i) ∧
      Output X j .newPost 4 (4*r+i) (b.post i) ∧
      (∀ q < 4, Output X j .newComb 4 (16*r+4*i+q) (b.comb i q)) ∧
      ∀ h < 5120, Output X j .newResidual 2 ((4*r+i)*5120+h) (b.residual i h)

/-- The only four writable bytes per active line, in both banks. -/
def Counter (t off : Nat) : Prop :=
  off < Buf.counters.bytes t ∧ off % 128 < 4 ∧ off / 128 % 16384 < (t+63)/64

def Confined (S : Launches) : Prop :=
  ∀ e l, X.Writes e → ¬X.IsInit e → X.In e l → X.space l = .global →
    ∃ j g, S.launches[j]? = some g ∧ Store X j e l ∧
      ((∃ off, Counter (rows g.ℓ) off ∧ l = (none, .heap 0 off)) ∨
       ∃ b ∈ [Buf.newResidual, .y, .newPre, .newPost, .newComb, .scratch],
         ∃ off < b.bytes (rows g.ℓ), l = (none, .heap (memory j (buffers.idxOf b)) off))

def Ready (j t : Nat) : Prop := ∀ off, Counter t off → Leaves X j (none, .heap 0 off) 0

end

/-- Even a prefix writes only the designated places. In a complete run
the active counters finish zero, all others are untouched, and the last
writes of all five outputs are given by one calculation per row. -/
def Results (text : String) : Prop :=
  ∀ ds, [text].mapM (decodeKernelText · (dependent := true)) = .ok ds →
  ∀ S : Launches, Contract S ds → S.Admits ds →
  ∀ runs, S.prog.Issued runs → ∀ (E : Type) (X : Exec _ E), S.prog.Executes runs X → X.Admitted →
    Confined X S ∧ (S.prog.Complete runs → ∀ j g, S.launches[j]? = some g →
      Ready X j (rows g.ℓ) ∧ ∀ r < rows g.ℓ, Row X j g.ℓ r)

end Lachesis.MegaMhc
