import Proofs.Snapshot.Fp8Gemm.Inputs.Ledger

/-! # An address identifies the contributing CTA, the operand and the slot -/
namespace Lachesis.Gemm.Inputs
open Front Project Flow Scheduler Reader Traffic Prologue Iterations

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {r : Fin 4}
  {i j k : Nat}

  {h : Host ℓ program a b c} {v : View h runs G} {win : Nat → Nat → Fin 32}
  {p : Fin 2} {s : Fin 8} {m : Nat} {e f q : E} {d : Input}

/-- One of the three 8 KiB pieces of a slot of a CTA's ring. -/
structure Box where
  receiver : Fin 4
  slot : Fin 8
  input : Input

namespace Box

def pair (D : Box) : Fin 2 := group D.receiver

def side (D : Box) : Fin 2 := ⟨D.receiver.val%2,by omega⟩

/-- The rank whose loader fills it. -/
def rank (D : Box) : Fin 4 := source D.pair D.input D.side

theorem member (D : Box) : Inputs.member D.pair D.side = D.receiver :=
  Fin.ext (by simp only [Inputs.member,pair,side,group]; omega)

def start (D : Box) : Nat := D.input.offset D.slot

def atByte (D : Box) (ℓ : KLaunch) (u : Fin ℓ.nctas) (i : Nat) :=
  octet (ℓ.clusters.cta u D.receiver) (D.start+i)

theorem injective (D : Box) (ℓ : KLaunch) (u : Fin ℓ.nctas) :
    Function.Injective (D.atByte ℓ u) := by
  intro i j eq
  exact Nat.add_left_cancel (Loc.byte.inj eq).2.2

theorem bounds (D : Box) : 33792 ≤ D.start ∧ D.start + 8192 ≤ 230400 := by
  unfold start
  cases D.input <;> simp only [Input.offset] <;> omega

theorem distinct {D D' : Box} (h : Host ℓ program a b c)
    (hi : i < 8192) (hj : j < 8192) (eq : D.atByte ℓ u i = D'.atByte ℓ u j) :
    D = D' ∧ i = j := by
  have homeEq := (Loc.byte.inj eq).2.1
  have same := congrArg (fun a => ℓ.clusters.rank a) (Prod.mk.inj (Option.some.inj homeEq)).1
  rw [(h.member u.isLt D.receiver.isLt).2.1,(h.member u.isLt D'.receiver.isLt).2.1] at same
  have off : D.start+i = D'.start+j := (Loc.byte.inj eq).2.2
  obtain ⟨r,s,d⟩ := D
  obtain ⟨r',s',d'⟩ := D'
  obtain rfl : r = r' := Fin.ext same
  rcases d with k|_ <;> rcases d' with k'|_ <;> simp only [start,Input.offset] at off <;> try omega
  · obtain rfl : s = s' := Fin.ext (by omega)
    obtain rfl : k = k' := Fin.ext (by omega)
    exact ⟨rfl,by omega⟩
  obtain rfl : s = s' := Fin.ext (by omega)
  exact ⟨rfl,by omega⟩

end Box

end Lachesis.Gemm.Inputs
