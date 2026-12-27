import Kernels.SparseAttention.SharedOTrack
import Kernels.SparseAttention.SharedOAddress
import Kernels.SparseAttention.MemoryIndex

/-! # Output sites and their ordering witnesses -/

namespace Lachesis.SparseAttention.Memory.Panel
open Front

variable {k : KLaunch} {d : KDecoded}

structure Station (H : History k d) (c : Nat) (t : Thread k) (i B p : Nat) : Prop where
  cta : t.1.val = c
  soft : wp t < 4
  visit : ∃ w I, Visit k t.1 0 0 (tasks k H.runs t.1) w p I ∧ B+1 = I+tiles k w
  fromPV : ∃ s, Prior H t i s ∧ s.mark = some (pvMark B)
  openAt : ∃ j f, j < i ∧ H.X.ev f = .own t (t,j) 0 (.fence (.proxy (.sp .shared))) ∧
    Named.turn (H.runs t) t.1 .all j = B+1+5*p+1 ∧
    ∀ m, j ≤ m → m < i → ¬Seen (H.runs t) m Door

structure Write (H : History k d) (c z : Nat) (e : H.E) (B : Nat) (t : Thread k)
    (i p a v : Nat) : Prop extends Station H c t i B p where
  byte : OutByte (B%3) z (t.2.val/64) a (t.2.val%64) v
  index : Index H t i (pvMark B) Cursor.isStore (8*a+v)
  turn : Named.turn (H.runs t) t.1 .all i = B+1+5*p+1+a
  event : ∃ fp n, H.X.ev e = .own t (t,i) 0 (.acc ⟨fp,.write .weak n⟩)
  record : ∃ r, (H.runs t)[i]? = some r ∧ Chunk r

structure Read (H : History k d) (c z : Nat) (e : H.E) (B : Nat) (t : Thread k)
    (i p a : Nat) : Prop extends Station H c t i B p where
  byte : ∃ h v, OutByte (B%3) z (wp t) a h v
  turn : Named.turn (H.runs t) t.1 .all i = B+1+5*p+1+(a+1)
  event : ∃ f fp v, H.X.ev f = .own t (t,i) 0 (.issue .bulkGroup) ∧
    H.X.ev e = .unit f ⟨fp,.read .weak (.feed .src) v⟩ ∧ ∀ l ∈ fp, ∃ o, l = sm t.1 o
  record : ∃ r, (H.runs t)[i]? = some r ∧ Bulk r

inductive Tagged (H : History k d) (c z : Nat) (e : H.E) (B : Nat) : Bool → Prop
  | write {t i p a v} (site : Write H c z e B t i p a v) : Tagged H c z e B true
  | read {t i p a} (site : Read H c z e B t i p a) : Tagged H c z e B false

end Lachesis.SparseAttention.Memory.Panel
