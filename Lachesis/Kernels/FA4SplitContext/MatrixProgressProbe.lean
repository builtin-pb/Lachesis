import Kernels.FA4SplitContext.MatrixProgressNumber
import Kernels.FA4SplitContext.MatrixProgressPeer
import Kernels.FA4SplitContext.MatrixFinishStopped

/-! # Relative meeting ordinals in the multiply script

At step j the lower and upper probability words are sampled before the
election for that half's next score. The full word for a KV slot is
sampled before the election returning it. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Corr.Fix (Block turns)
open Soft.Feed (MatrixLane UnitAt Commit Port)
open Index (takeKV giveKV)
open Leader (base)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {σ : Stall c S p f a} {t u l : S.Thread} {B : Block c}
  {i j k m n x d h a' pc off : Nat} {y : Entry Location}
  {xs ys : List (Entry Location)} {e : Env Reg Location} {winner : Fin 32}
  {r : Record} {b : σ.E}

def cursor (j : Nat) := 8+14*j

def releaseRank (n k : Nat) :=
  if k%2=0 then cursor (k/2)
  else cursor (k/2)+(if k/2=n then 12 else 11)

def scoreRank (h j : Nat) :=
  if j=0 then 4+3*h else cursor (j-1)+7+6*h

inductive Probe (x n : Nat) : Nat → List Location → Bool → Prop where
  | query {h m : Nat} (hh : h<2) (early : m<8) : Probe x n m (shared x (8*h) 8) false
  | ring {k m : Nat} (hk : k<2*(n+1)) (before : m < releaseRank n k)
      (prior : 4 ≤ k → releaseRank n (k-4) ≤ m) :
      Probe x n m (shared x (fullOff k) 8) (Phase.odd .parity (consumer k))
  | prob {h j m : Nat} {w : Soft.Feed.Port} (hh : h<2) (hj : j≤n) (hw : w≠.score)
      (low : cursor j ≤ m) (last : m ≤ cursor j+10) (high : j<n → m < scoreRank h (j+1)) :
      Probe x n m (w.fp x h) (Phase.odd .parity (j%2))

def Silent (y : Entry Location) : Prop :=
  ∀ pc fp odd, y ≠ Tile.observe pc fp odd

def Piece (x n m : Nat) (xs : List (Entry Location)) (z : Nat) :=
  m+meetings xs=z ∧ ∀ ⦃j pc fp odd⦄, xs[j]?=some (Tile.observe pc fp odd) →
    Probe x n (m+meetings (xs.take j)) fp odd

namespace Silent

theorem one (yes : y.meets=1) : Silent y := by rintro pc fp odd rfl;cases yes

theorem bare (no : ∀ fp odd, ¬y.shape 0
    ⟨[[.acc ⟨fp,.read (.strong .relaxed .cta) (.test (.parity odd)) (.num 0)⟩],
      [.acc ⟨fp,.read (.strong .acquire .cta) (.wait (.parity odd)) (.num 0)⟩]],[]⟩) :
    Silent y := by
  rintro pc fp odd rfl
  exact no fp odd ⟨_,_,rfl⟩

@[simp] theorem meet {g} : Silent (exchange e pc g) := one rfl
@[simp] theorem set {l} : Silent (adjust e pc l) := one rfl
@[simp] theorem bar : Silent (Prepare.barrier e pc) := one rfl
@[simp] theorem named {id n sw} : Silent (Prepare.named e pc id n sw) := one rfl
@[simp] theorem group {a} : Silent (collective e pc n a) := one rfl
@[simp] theorem start : Silent (Tile.start (L:=Location)) :=
  bare (by intro _ _ h;cases h)
@[simp] theorem fence {op} : Silent (fenceAt (L:=Location) pc op) :=
  bare (by intro _ _ h;cases h)
@[simp] theorem init : Silent (initFence (L:=Location) pc) :=
  bare (by intro _ _ h;cases h)
@[simp] theorem exit : Silent (Tile.leave (L:=Location)) :=
  bare (by intro _ _ h;cases h)
@[simp] theorem arrive {a} : Silent (Tile.release pc a n) :=
  bare (by rintro _ _ ⟨_,h⟩;cases h)
@[simp] theorem load {a} : Silent (read pc a n) :=
  bare (by rintro _ _ ⟨_,h⟩;cases h)
@[simp] theorem twin {a b} : Silent (twins pc a b n i) :=
  bare (by rintro _ _ ⟨_,_,h⟩;cases h)
@[simp] theorem sign : Silent (signal pc x off) :=
  bare (by rintro _ _ ⟨_,h⟩;cases h)
@[simp] theorem product {op a b} : Silent (multiply pc x op a b) :=
  bare (by rintro _ _ ⟨_,_,_,_,h⟩;cases h)
@[simp] theorem election (ok : Silent y) : ∀ v ∈ only e winner y, Silent v := by
  unfold only;split <;> simp [ok]

end Silent

namespace Piece
variable {z : Nat} {fp : List Location} {odd : Bool}

theorem append (left : Piece x n m xs i) (right : Piece x n i ys z) :
    Piece x n m (xs++ys) z := by
  refine ⟨by rw [W15.meetings_append,←Nat.add_assoc,left.1,right.1],?_⟩
  intro j pc fp odd get
  by_cases early : j<xs.length
  · rw [List.getElem?_append_left early] at get
    rw [List.take_append_of_le_length early.le]
    exact left.2 get
  rw [List.getElem?_append_right (by omega)] at get
  rw [List.take_append,List.take_of_length_le (by omega),W15.meetings_append,←Nat.add_assoc,left.1]
  exact right.2 get

theorem skip (silent : ∀ y ∈ xs, Silent y) (count : m+meetings xs=z) : Piece x n m xs z :=
  ⟨count,fun _ _ _ _ get => (silent _ (List.mem_of_getElem? get) _ _ _ rfl).elim⟩

theorem poll (test : Probe x n m fp odd) (tail : Piece x n m xs z) :
    Piece x n m (Tile.observe pc fp odd::xs) z := by
  refine ⟨by change m+(0+meetings xs)=z;rw [Nat.zero_add,tail.1],?_⟩
  intro j a bytes phase get
  cases j with
  | zero =>
    have eq := Option.some.inj get
    have aux : (Tile.observe a bytes phase).shape 0
        ⟨[[.acc ⟨fp,.read (.strong .relaxed .cta) (.test (.parity odd)) (.num 0)⟩],
          [.acc ⟨fp,.read (.strong .acquire .cta) (.wait (.parity odd)) (.num 0)⟩]],[]⟩ :=
      by rw [←eq]; exact ⟨.num 0,.num 0,rfl⟩
    obtain ⟨_,_,h⟩ := aux
    cases h
    exact test
  | succ j =>
    change Probe x n (m+(0+meetings (xs.take j))) bytes phase
    rw [Nat.zero_add]
    exact tail.2 get

theorem swap {g} (tail : Piece x n (m+1) xs z) :
    Piece x n m (exchange e pc g :: xs) z := by
  exact append (xs:=[exchange e pc g]) (skip (by simp) rfl) tail

end Piece
end Lachesis.FA4SplitContext.Tile.Matrix.Progress
