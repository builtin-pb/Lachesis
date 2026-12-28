import Kernels.FA4SplitContext.CorrProductUnique
import Kernels.FA4SplitContext.CorrProductBracket

/-! # Uses of one accumulator cell
A key tile has four product positions followed by one correction
position. The correction is absent on a bypass and is a single load on
the final tile. At a product position the accumulator read, when needed,
and the result write belong to one instruction. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile Matrix Exec
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {t : S.Thread} {g : Groups H}
  {i j k d u : Nat} {w r z : H.E} {L : Lane H B t} {store : Bool}

inductive AtCell (L : Lane H B t) (u d : Nat) (g : Groups H) : Nat → Bool → H.E → Prop where
  | product {j i : Nat} (hj : j<Soft.size B) (hi : i<4) :
      AtCell L u d g (5*j+i) true (g.pv j i).write
  | input {j i : Nat} (hj : j<Soft.size B) (hi : i<4) (add : 0<j+i) :
      AtCell L u d g (5*j+i) false (g.pv j i).acc
  | lane {j : Nat} {st : Bool} {e : H.E} (t : Transfer L u d j st e) :
      AtCell L u d g (5*j+4) st e

theorem AtCell.unit (A : AtCell L u d g i store w) (C : Chain L u g) (hd : d<128) :
    UnitCell H t.2.1.val (t.2.2.val%128) (128+128*u+d) w := by
  cases A with
  | product hj hi => exact (C.records.value _ hj _ hi).written (by omega) hd
  | input hj hi add => exact (C.records.runningValue _ hj _ hi add).read (by omega) hd
  | lane T =>
    cases T with
    | load _ _ _ _ h | last _ _ h => exact .read h
    | store _ _ _ _ h => exact .write h

theorem AtCell.writes (A : AtCell L u d g i true w) (C : Chain L u g) :
    H.X.Writes w := by
  cases A with
  | product hj hi => exact (C.records.value _ hj _ hi).writes
  | lane T =>
    cases T with
    | store _ _ _ _ h => rw [Writes,acc?,h];rfl

theorem AtCell.reads (A : AtCell L u d g i false r) (C : Chain L u g) :
    H.X.Reads r ∧ ¬H.X.Writes r := by
  cases A with
  | input hj hi add =>
    have acc := C.records.runningValue _ hj _ hi add
    exact ⟨acc.reads,acc.pure⟩
  | lane T =>
    cases T with
    | load _ _ _ _ h | last _ _ h =>
      exact ⟨by rw [Exec.Reads,acc?,h];rfl,by rw [Writes,acc?,h];intro no;cases no⟩

theorem Chain.writer (C : Chain L u g) (hd : d<128)
    (write : H.X.Writes w) (mem : H.X.In w (cell t u d))
    (ni : ¬H.X.IsInit w) (body : ¬H.X.IsThread w) :
    ∃ i, AtCell L u d g i true w := by
  rcases C.sources.values (r:=t.2.2.val%128) hd write mem with
      init|thread|given|⟨_,hj,_,hi,rfl⟩
  · exact (ni init).elim
  · exact (body thread).elim
  · obtain ⟨_,T⟩ := L.classified C.cert C.half hd given mem
    exact ⟨_,.lane T⟩
  exact ⟨_,.product hj hi⟩

theorem AtCell.unique (A : AtCell L u d g i true w) (Z : AtCell L u d g j true r)
    (C : Chain L u g) (hd : d<128) (eq : i=j) : w=r := by
  cases A with
  | @product m a hm ha =>
    cases Z with
    | @product n b hn hb =>
      rw [show m=n by omega,show a=b by omega]
    | lane T => omega
  | lane T =>
    cases Z with
    | product _ _ => omega
    | lane U =>
      have same := Nat.eq_of_mul_eq_mul_left (by decide : 0<5) (Nat.add_right_cancel eq)
      cases same
      exact T.unique U C.half hd

end Lachesis.FA4SplitContext.Corr.Fix.Block
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.Chain.writer
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.AtCell.unique
