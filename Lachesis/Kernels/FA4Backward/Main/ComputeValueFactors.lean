import Kernels.FA4Backward.Main.ComputeValuePacked
import Kernels.FA4Backward.Main.ComputeValueTranspose
import Kernels.FA4Backward.Main.ComputeValueChain

/-! # Lane stores as inputs to the gradient products

The same transfer witnesses and positions serve all three
gradients. The read-from conditions below refer to the actual
issue position in that transfer and to a rank of a paired product. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Exec
open FA4Causal (sm spot)

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {H : History S} {T : Table}
  {t : S.Thread} {s i d j q : Nat}

/-- The completed transfer selected at every score coordinate. -/
structure Logged (D : Setup S) (H : History S) where
  R : Producer D → Transfer
  pos : Producer D → Nat → Nat
  valid : ∀ p, (R p).Valid D p.t p.i
  present : ∀ p, ∃ m, ∀ j z, ((R p).records p.t p.i m []).reverse[j]? = some z →
    (H.runs p.t)[pos p j]? = some z

namespace Logged

variable {C : Logged D H} {x : Product.Issued D H j}

def Stored (C : Logged D H) (T : Table) : Prop :=
  ∀ p : Producer D,
    let b := Load.batch D p.t
    let z := element D p.t p.i p.g p.j
    p.products (C.R p) = (T.prob b z.h z.i z.j,T.ds b z.h z.i z.j)

def Packed (C : Logged D H) (x : Product.Issued D H j) (s d i : Nat) : Prop :=
  ∀ e, H.X.ev e = .unit x.o
    ⟨packedFp x.t j (256*d+8*i),.read .weak (.feed .tmem) (x.u.unit j 0)⟩ →
  ∀ p : Producer D, block p.t = block x.t+j → p.i = s → p.column/16 = i →
    let l : Place := (some 1,.cell (block p.t) (tid p.t%128) (256*d+p.column/2))
    ∀ o w y, H.X.ev o = .own p.t (p.t,C.pos p (p.tensorSite d)) 0 (.issue .tcSt) →
      H.X.ev w = .unit o ⟨[l],.write .weak y⟩ → H.X.rf w l e

theorem Packed.row (edge : C.Packed x s d i) (all : S.prog.Executes H.runs H.X)
    (stored : C.Stored T) (even : block x.t%2 = 0) (hs : s < work D x.t)
    (hj : j < 2) (hi : i < 8) (hd : d < 2)
    (rows : x.p.rows j = packedFp x.t j (256*d+8*i)) (tm : x.p.x.aTmem = true) :
    ∀ r < 128, ∀ z < 16,
      (x.u.unit j 0).part 16 (16*r+z) =
        some ((if d=0 then T.prob else T.ds) (Load.batch D x.t)
          (4*Load.pack D x.t+(16*i+z)%4) (32*(firstTile D x.t+s)+(16*i+z)/4)
          (256*pairX D x.t+128*j+r)) := by
  obtain ⟨e,read⟩ := x.seen.loadA
  rw [rows,ite_eq_left tm] at read
  exact packedFactors x.active even hs hj hi hd read all C.R C.pos C.valid C.present
    T stored (edge e read)

def AtSpill (C : Logged D H) (e : H.E) (b s j : Nat) (rows : Nat → Prop) : Prop :=
  ∀ p : Producer D, block p.t = b → p.i = s → p.g = j →
    rows (tid p.t%128) → ∀ w a y, H.X.ev w = .own p.t (p.t,C.pos p p.spillSite) 0
      (.acc ⟨sharedBytes (block p.t) a 4,.write .weak y⟩) →
      ∀ l ∈ sharedBytes (block p.t) a 4, H.X.rf w l e

def Across (C : Logged D H) (x : Product.Issued D H j) (m q i : Nat) : Prop :=
  ∀ e, H.X.ev e = .unit x.o ⟨x.p.rows j,.read .weak (.feed .src) (x.u.unit j 0)⟩ →
    if j=q then C.AtSpill e (block x.t+q) m j (fun r => r/16 = i)
    else ∃ o r w v,
      H.X.ev r = .unit o ⟨sharedBytes (block x.t+q) 132096 16384,.read .weak (.feed .src) v⟩ ∧
      H.X.ev w = .unit o ⟨sharedBytes (block x.t+j) (181248+16384*q) 16384,.copy r⟩ ∧
      C.AtSpill r (block x.t+q) m j (fun _ => True) ∧
      ∀ n < 128, n/16 = i → ∀ l < 64, ∀ b < 2,
        H.X.rf w (some 1,sm (block x.t+j) (181248+16384*q+spot n l b)) e

theorem Across.row {m : Nat} (edge : C.Across x m q i)
    (all : S.prog.Executes H.runs H.X) (stored : C.Stored T) (even : block x.t%2 = 0)
    (hm : m < work D x.t) (hj : j < 2) (hi : i < 8) (hq : q < 2)
    (rows : x.p.rows j = (Product.dq x.t q i x.p.x.accumulate).rows j)
    (tm : x.p.x.aTmem = false) :
    ∀ r < 64, ∀ z < 16, (x.u.unit j 0).part 16 (16*r+z) =
      some (derivative T D x.t m j q (16*i+z) r) := by
  obtain ⟨e,read⟩ := x.seen.loadA
  rw [tm,ite_eq_right (by decide : ¬ false = true)] at read
  have src := edge e read
  rw [rows] at read
  have tile : Spilled H e (block x.t+j) (181248+16384*q) (fun n => n/16=i)
      (derivative T D x.t m j q) := by
    by_cases localRank : j=q
    · rw [ite_eq_left localRank] at src
      have got := spills (e:=e) x.active even hm hj hq (fun n => n/16=i) all C.R C.pos C.valid C.present T stored src
      rw [ite_eq_left localRank,← localRank] at got
      rw [← localRank]
      exact got
    rw [ite_eq_right localRank] at src
    obtain ⟨o,r,w,v,rd,cp,feed,rf⟩ := src
    have got := spills (e:=r) x.active even hm hj hq (fun _ => True) all C.R C.pos C.valid C.present T stored feed
    rw [ite_eq_right localRank] at got
    exact got.exchange D rd cp rf
  intro r hr
  exact packet_parts (transpose_packet x.active hi read tile hr)

end Logged
end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.Logged.Packed.row
#print axioms Lachesis.Backward.Main.Compute.Logged.Across.row
