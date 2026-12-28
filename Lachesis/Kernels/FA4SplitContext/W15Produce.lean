import Kernels.FA4SplitContext.W15Cycle
import Kernels.FA4SplitContext.W15Word

/-! # Producer-side facts for a possibly malformed visit

The syntactic guard protects the request number, not the other fields.
Therefore one may use the head and split bounds only after showing the
request and those fields belong to the same store. -/

namespace Lachesis.FA4SplitContext.W15
open Front Exec
open Dispatch (Location Record)
variable {c : Call} {S : Launches} {p f a : Launched}

def Taking (H : History c S p f a) (t : S.Thread) (i : Nat) (odd : Bool) (e : H.E) : Prop :=
  ∃ v, H.X.ev e = .own t (t,i) 1 (.acc ⟨Tile.shared t.2.1.val 2376 8,
    .read (.strong .acquire .cta) (.wait (.parity odd)) v⟩)

def Telling (H : History c S p f a) (t : S.Thread) (i : Nat) (e : H.E) : Prop :=
  ∃ v, H.X.ev e = .own t (t,i) 0 (.acc ⟨Tile.shared t.2.1.val 2368 8,
    .rmw (.strong (.relaxed,.release) .cta) (.mb 1 0) (some .ret) v⟩)

structure Packet where
  tile : Nat
  head : Nat
  request : Nat
  split : Nat

def Packet.val (d : Packet) (k : Nat) : Nat :=
  match k with
  | 0 => d.tile
  | 1 => d.head
  | 2 => d.request
  | _ => d.split

def Packet.Valid (d : Packet) (c : Call) : Prop :=
  (∀ k < 4, d.val k < 2^32) ∧
    (d.request ≠ c.batch → d.head < 16 ∧ d.split % 65536 < c.splits)

def Packet.stores (d : Packet) (x : Nat) : Record :=
  ⟨[[.acc ⟨Tile.shared x 2384 4,.write .weak d.tile⟩,
    .acc ⟨Tile.shared x 2388 4,.write .weak d.head⟩,
    .acc ⟨Tile.shared x 2392 4,.write .weak d.request⟩,
    .acc ⟨Tile.shared x 2396 4,.write .weak d.split⟩]],[]⟩

def Stored (H : History c S p f a) (t : S.Thread) (i : Nat) (d : Packet) :=
  (H.runs t)[i]? = some (d.stores t.2.1.val) ∧ ∃ e k y, H.X.ev e = .own t (t,i) k y

structure Producer (H : History c S p f a) (t : S.Thread) (ord : Nat → Nat)
    (turn : Nat → Prop) : Prop where
  parity : ∀ {i odd q}, turn i → Taking H t i odd q → odd = (ord i % 2 == 0)
  earlier : ∀ {i odd q n}, turn i → Taking H t i odd q → ord i = n+1 →
    ∃ j < i, turn j ∧ ∃ b w, Taking H t j b w ∧ ord j = n
  unique : ∀ {i j a b q w}, turn i → turn j → Taking H t i a q →
    Taking H t j b w → ord i = ord j → q = w
  issue : ∀ {i e}, Telling H t i e →
    ∃ j < i, ord j = ord i ∧ ∃ d, Stored H t j d
  single : ∀ {i j e w}, Telling H t i e → Telling H t j w → ord i = ord j → e = w
  load : ∀ {i d}, Stored H t i d → d.Valid c ∧
    ∃ j < i, turn j ∧ ∃ b w, Taking H t j b w ∧ ord j = ord i
  once : ∀ {i j d d'}, Stored H t i d → Stored H t j d' → i ≤ j → ord i ≤ ord j ∧
    (ord i = ord j → i = j)
  write : ∀ {e i k a l}, H.X.ev e = .own t (t,i) k (.acc a) →
    (∃ n, a.op = .write .weak n) → l ∈ a.fp → l ∈ Tile.shared t.2.1.val 2384 16 → ∃ d, Stored H t i d

end Lachesis.FA4SplitContext.W15
