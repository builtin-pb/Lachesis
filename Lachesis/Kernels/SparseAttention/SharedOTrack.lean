import Kernels.SparseAttention.SharedPLane
import Kernels.SparseAttention.NamedProgress
import Kernels.SparseAttention.PeerSerial

/-! # Softmax barriers and output fences on prefixes

Pair turns separate a score exchange. Four-warp turns separate peaks,
sums and output batches. The window opens on the final PV wait,
records the opening proxy fence and counts output stores. -/

namespace Lachesis.SparseAttention.Memory.Panel
open Front Named

inductive Window where
  | none
  | wait (b : Nat)
  | openAt (b y0 v : Nat)

inductive Sends where
  | drained
  | live
  | committed

structure Frame where
  x : Nat
  y : Nat
  window : Window := .none
  clear : Bool := true
  sends : Sends := .drained

def base (x y : Nat) : Frame := { x, y }

def rowEnd (x y : Nat) : Frame := { x, y, sends := .committed }

def ready (b p : Nat) : Frame :=
  ⟨2*(b+1),b+1+5*p+1,.wait b,true,.drained⟩

def batch (b p a v : Nat) (clear : Bool) : Frame :=
  ⟨2*(b+1),b+1+5*p+1+a,.openAt b (b+1+5*p+1) (8*a+v),clear,.live⟩

def Proxy (r : Rec) := r.own = [[.fence (.proxy (.sp .shared))]]
def Bulk (r : Rec) := r.own[0]? = some [.issue .bulkGroup]
def Chunk (r : Rec) := ∃ fp n, r.own[0]? = some [Ev.acc ⟨fp,.write .weak n⟩] ∧
    fp.length = 16 ∧ ∃ c z, z < 196608 ∧ sm c z ∈ fp
def Door (r : Rec) := ∃ c o p v, r.own[1]? = some [CLC.waited c o p v]
def Commit (r : Rec) := r.own = [[.commitGroup true]]
def Drain (r : Rec) := r.own = [[.asyncWait (.groupRead 0)]]

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i j : Nat} {s z : Frame} {c : Cursor}

def Seen (rs : List Rec) (i : Nat) (p : Rec → Prop) := ∃ r, rs[i]? = some r ∧ p r

def Closed (rs : List Rec) (i : Nat) :=
  ∀ j < i, Seen rs j Chunk → ∃ f, j < f ∧ f < i ∧ Seen rs f Proxy

def Sent (rs : List Rec) (i : Nat) (how : Sends) :=
  how ≠ .live → ∀ j < i, Seen rs j Bulk →
    ∃ m, j < m ∧ m < i ∧ Seen rs m Commit ∧
      (how = .drained → ∃ n, m < n ∧ n < i ∧ Seen rs n Drain)

def Opened (rs : List Rec) (cta i : Nat) (cursor : Cursor) : Window → Prop
  | .none => True
  | .wait b => cursor.mark = some (pvMark b) ∧ cursor.stores = 0
  | .openAt b y0 v => cursor.mark = some (pvMark b) ∧ cursor.stores = v ∧
      ∃ f < i, Seen rs f Proxy ∧ turn rs cta .all f = y0 ∧
        ∀ j, f ≤ j → j < i → ¬Seen rs j Door

structure Holds (H : History k d) (t : Thread k) (i : Nat) (c : Cursor) (s : Frame) : Prop where
  pair : turn (H.runs t) t.1 (Soft.sync (wp t)) i = s.x
  full : turn (H.runs t) t.1 .all i = s.y
  close : s.clear = true → Closed (H.runs t) i
  sent : Sent (H.runs t) i s.sends
  window : Opened (H.runs t) t.1 i c s.window

def Step (H : History k d) (t : Thread k) (s z : Frame)
    (tick : Option MbOp) (r : Rec) :=
  ∀ {i c}, Holds H t i c s → (H.runs t)[i]? = some r → Holds H t (i+1) (c.step tick r) z

theorem initial (H : History k d) (t : Thread k) :
    Holds H t 0 ⟨none,0,0,false⟩ (rowEnd 0 0) :=
  ⟨by simp [turn,rowEnd],by simp [turn,rowEnd],fun _ _ h => (Nat.not_lt_zero _ h).elim,
    fun _ _ h => (Nat.not_lt_zero _ h).elim,trivial⟩

end Lachesis.SparseAttention.Memory.Panel
#print axioms Lachesis.SparseAttention.Memory.Panel.initial
