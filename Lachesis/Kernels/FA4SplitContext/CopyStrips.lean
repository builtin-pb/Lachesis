import Kernels.FA4SplitContext.CopyLoad
import Kernels.FA4SplitContext.CopyChoice

/-! # Per-strip footprints and transfer sizes for Q, K and V

K and V occupy adjacent slots of the ring. The V box leaves the last
8192 bytes of its slot untouched. Q has two separate stages.
-/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Lachesis.Flow Prepare Strip
variable {c : FA4SplitContext.Call} {d h b j u : Nat}

def slice (j d : Nat) := 134144 + 24576*(j%4) + 8192*d
def query (u d : Nat) := 3072 + 49152*u + 16384*d

theorem key_box (c : FA4SplitContext.Call) (j r : Nat) (hh : h < 16) (hd : d < 3) :
    Strip.Region c .k c.keys (64*d) r h (slice j d) :=
  ⟨.inr (.inl rfl),le_rfl,by change _ ≤ 192;omega,hh,by omega,by unfold slice; omega,
    by change slice j d + 128*64 ≤ 232448; unfold slice; omega⟩

theorem value_box {p f a : Launched} (H : Host c p f a) (j r : Nat)
    (hb : b < c.batch) (hh : h < 16) (hd : d < 2) :
    Strip.Region c .v (c.k (b+1)) (64*d) r h (slice j d) :=
  ⟨.inr (.inr rfl),(H.prefix_mono hb le_rfl).2,by change _ ≤ 128; omega,hh,
    by omega,by unfold slice; omega,by change slice j d + 128*64 ≤ 232448; unfold slice; omega⟩

theorem query_box (c : FA4SplitContext.Call) (r : Nat) (hh : h < 16) (hu : u < 2) (hd : d < 3) :
    Strip.Region c .q c.queries (64*d) r h (query u d) :=
  ⟨.inl rfl,le_rfl,by change _ ≤ 192; omega,hh,by omega,by unfold query; omega,
    by change query u d + 128*128 ≤ 232448; unfold query; omega⟩

variable (e : Env Reg (Option Nat × Loc)) (winner : Fin 32) (c : FA4SplitContext.Call)
  (k : KLaunch) (x pc : Nat)

def keys (j r h : Nat) :=
  let one := fun (d : Nat) => byWinner e winner (pc+11*d)
    (direct (pc+11*d+10) c k x .k c.keys (64*d) r h (slice j d) (fullOff j))
  one 0 ++ (one 1 ++ one 2)

def values (fk : KLaunch) (b j r h : Nat) :=
  let one := fun (d : Nat) => byWinner e winner (pc+7*d)
    (indirect (pc+7*d+6) c k fk x (c.k (b+1)) (64*d) r h (slice j d) (fullOff j))
  one 0 ++ one 1

def queries (u r h : Nat) :=
  let one := fun (d : Nat) => byWinner e winner (pc+11*d)
    (direct (pc+11*d+10) c k x .q c.queries (64*d) r h (query u d) (8*u))
  one 0 ++ (one 1 ++ one 2)

end Lachesis.FA4SplitContext.Tile.Loader
