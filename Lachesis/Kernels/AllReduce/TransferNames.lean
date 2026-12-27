import Kernels.AllReduce.TransferShape

/-! # Event labels for the two outputs and the three shared rows -/

namespace Lachesis.AllReduce.History
open Front
variable {S : Launches} {C : Calls} {H : History S C} {A : H.Control} {B : Buffers A}
    {t : S.Thread}

namespace Control.NormTransfers
variable (N : A.NormTransfers t)

def storeAt (x : Arr) := if x = .output then A.grid t - 66 + 65 else N.saveAt + 36

def words (x : Arr) :=
  if x = .output then [N.R 388,N.R 385] else [N.P 139,N.P 136]

def loadAt (g : ℕ) :=
  if g=0 then N.saveAt+5 else if g=1 then N.saveAt+6 else A.grid t - 66 + 7

def reader (g : ℕ) := if g=0 then N.f else if g=1 then N.g else N.w

def issueAt (t : S.Thread) (g : ℕ) := entry t.1.val + if g=1 then 33 else 42

def origin (t : S.Thread) (g : ℕ) : List Location :=
  heapBytes t.1.val (9 + (if g=1 then Arr.residual else Arr.gamma).nth)
    ((if g=1 then 14336*t.2.1.val else 0)+16*t.2.2.val) 16

def target (t : S.Thread) (g : ℕ) : List Location :=
  sharedBytes t.1.val t.2.1.val rowName (14336*g+16*t.2.2.val) 16

def reply (g : ℕ) := if g=1 then N.a else N.b

theorem store_record {x : Arr} (hw : x.Written) :
    (A.path t).recd (N.storeAt x) =
      writeVec (heapVec t.1.val (9+x.nth) (14336*t.2.1.val+16*t.2.2.val) 8 2) .weak 8 (N.words x) := by
  rcases hw with rfl|rfl
  · exact N.out (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  · exact N.rows (.tail _ (.tail _ (.tail _ (.head _))))

theorem sum_record : (A.path t).recd N.saveAt =
    writeVec (sharedVec t.1.val t.2.1.val rowName (16*t.2.2.val) 4 4) .weak 4
      [N.V 0,N.V 1,N.V 2,N.V 3] :=
  N.save (.head _)

theorem load_record {g : ℕ} (hg : g < 3) :
    (A.path t).recd (N.loadAt g) = readVec
      (sharedVec t.1.val t.2.1.val rowName (14336*g+16*t.2.2.val) 4 4) .weak (N.reader g).told := by
  interval_cases g
  · simp only [Nat.mul_zero,Nat.zero_add]
    exact N.rows (.head _)
  · exact N.rows (.tail _ (.head _))
  · exact N.out (.tail _ (.head _))

theorem copy_record {g : ℕ} (hg : g=1 ∨ g=2) :
    (A.path t).recd (issueAt t g) = Norm.copied (origin t g) (target t g) (N.reply g) := by
  rcases hg with rfl|rfl
  · apply N.start
    exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  · simp only [origin,show (2:ℕ) ≠ 1 by decide,↓reduceIte,Nat.zero_add]
    apply N.start
    exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))

end Control.NormTransfers

namespace Transfers
open Control.NormTransfers
variable (T : Transfers B)

def Store (j r : ℕ) (x : Arr) (i : ℕ) (a : H.E) : Prop :=
  r < 8 ∧ x.Written ∧ ∃ (t : S.Thread) (hn : 8 ≤ t.1.val%16),
    t.1.val = AllReduce.norm j r ∧ i/2 = 896*t.2.1.val + t.2.2.val ∧
    H.X.ev a = .own t (t,(T.norm t hn).storeAt x) 0
      (.acc ⟨heapBytes t.1.val (9+x.nth) (8*i) 8,.write .weak (((T.norm t hn).words x).getD (i%2) 0 % 2^64)⟩)

def Sum (t : S.Thread) (d : ℕ) (a : H.E) : Prop :=
  d < 4 ∧ ∃ hn, H.X.ev a = .own t (t,(T.norm t hn).saveAt) 0
    (.acc ⟨sharedBytes t.1.val t.2.1.val rowName (16*t.2.2.val+4*d) 4,.write .weak ((T.norm t hn).V d % 2^32)⟩)

def Load (t : S.Thread) (g d : ℕ) (a : H.E) : Prop :=
  g < 3 ∧ d < 4 ∧ ∃ hn, H.X.ev a = .own t (t,(T.norm t hn).loadAt g) 0
    (.acc ⟨sharedBytes t.1.val t.2.1.val rowName (14336*g+16*t.2.2.val+4*d) 4,
      .read .weak .ret (((T.norm t hn).reader g).told.own d)⟩)

def Copy (t : S.Thread) (g : ℕ) (i f a : H.E) : Prop :=
  (g=1 ∨ g=2) ∧ ∃ hn,
    H.X.ev i = .own t (t,issueAt t g) 0 (.issue .cpAsync) ∧
    H.X.ev f = .unit i ⟨origin t g,.read .weak (.feed .src) ((T.norm t hn).reply g)⟩ ∧
    H.X.ev a = .unit i ⟨target t g,.copy f⟩

end Transfers
end Lachesis.AllReduce.History
