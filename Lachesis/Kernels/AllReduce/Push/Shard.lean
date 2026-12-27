import Kernels.AllReduce.Push.Guard
import Kernels.AllReduce.Ring.Pack

/-! # One summand per push lane

Read eight consecutive elements, split them into halves, and identify the bank and per-rank offset used by the subsequent store. -/

namespace Lachesis.AllReduce.Push
open Front Lachesis.Flow

def half (v : VectorRead) (k : Nat) : Nat := bits (v.get (k/2)) (16*(k%2)) 16

def pair (v : VectorRead) (d : Nat) : Nat :=
  AluOp.apply (.pack 16) [sent (half v (2*d)),sent (half v (2*d+1))]

theorem half_bound (v : VectorRead) (k : Nat) : half v k < 2^16 :=
  Nat.mod_lt _ (by decide)

theorem pair_value (v : VectorRead) (d : Nat) :
    pair v d < 2^32 ∧ pair v d ≠ 2^31 ∧
    bits (pair v d) 0 16 = sent (bits (v.get d) 0 16) ∧
    bits (pair v d) 16 16 = sent (bits (v.get d) 16 16) := by
  have val := Word.pair (v := pair v d) ((gives_apply rfl).mpr rfl)
    (half_bound v (2*d)) (half_bound v (2*d+1))
  simp only [half, show 2*d / 2 = d by omega, show (2*d+1)/2 = d by omega,
    show 2*d%2 = 0 by omega, show (2*d+1)%2 = 1 by omega] at val
  exact val

def shardReads {S : Launches} (κ : Fin S.launches.length) (C : Calls) (j r x lane i : Nat)
    (v : VectorRead) : Actions :=
  [(i+2,argumentRead (S := S) κ (40+8*(x%8)) 8 (.num (C.buffer r (x%8)))),
   (i+3,argumentRead (S := S) κ 16 8 (.num (C.place (C.tensor j r .shard)))),
   (i+8,readVec (heapVec κ.val 9 (14336*x+16*lane) 4 4) .weak v.told)]

def halves (v : VectorRead) (s : Regs) : Regs :=
  [(56,half v 7),(55,half v 6),(54,half v 5),(53,half v 4),
   (52,half v 3),(51,half v 2),(50,half v 1),(49,half v 0)] ++ s

variable {S : Launches} {C : Calls} {t : S.Thread} {j r n x y u i : Nat}
    {T : Track (S.prog.env t) (Follows (S := S) t.1)} {w : Turn}

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

theorem read_shard (H : History S C) (hl : Launch C t.1.val j r n S.launches[t.1])
    (h : OfText (S.prog.env t) text.line Site.pushEnd 0)
    (hn : n ≤ 2048) (hx : x < n) (hy : y < 7) (hu : u < 128)
    (p : T.Walk i i 31 0 (ready C r n x y u w) []) :
    ∃ v, T.Walk i (i+13) 44 0
      (halves v ((39,C.buffer r (x%8))::ready C r n x y u w))
      (shardReads (S := S) t.1 C j r x (128*y+u) i v) := by
  have p := p.alu (ns := [x%8,8]) (w := x%8*8) h rfl rfl rfl rfl rfl (a_wide (by omega) (by decide))
  have p := p.alu (ns := [262144,x%8*8]) (w := 262144+x%8*8) h rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.mod_eq_of_lt (by omega)])
  have p := p.field (x := 39) (o := 40+8*(x%8)) (n := 8) H h rfl rfl
    (show some (ofInt 64 (↑(262144+x%8*8) + 40)) = some (262144+(40+8*(x%8))) from
      congrArg some (ofInt_add (by omega) (by omega))) (.inr rfl) (by omega) (by omega) (hl.buffers.1 _ (by omega))
  have p := p.field (x := 40) (o := 16) (n := 8) H h rfl rfl rfl (.inr rfl) rfl (by decide) hl.read.1
  let b := C.place (C.tensor j r .shard)
  let l := 128*y+u
  have p := p.alu (ns := [b]) (w := b) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [7168*x,8*l]) (w := 7168*x+8*l) h rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.mod_eq_of_lt (by unfold l; omega)])
  have p := p.alu (ns := [7168*x+8*l,2]) (w := 14336*x+16*l) h rfl rfl rfl rfl rfl
    (by rw [wideSigned (by unfold l; omega) (by decide)]; omega)
  have g := hl.tensor_at (H.admits t.1) .shard
  have hb : b + 14336*n < 2^64 := g.bound
  have ha : 16 ∣ b := (H.contract.aligned.2.2 _).1
  have he : 14336*x+16*l+16 ≤ 14336*n := by unfold l; omega
  have p := p.alu (ns := [b,14336*x+16*l]) (w := b+(14336*x+16*l)) h rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.mod_eq_of_lt (by omega)])
  obtain ⟨a,c,p⟩ := p.read4 h rfl rfl
    (show some (ofInt 64 (↑(b+(14336*x+16*l)) + 0)) = some (b+(14336*x+16*l)) from
      congrArg some (ofInt_add (by omega) (by omega)))
    (H.elems_heap t (.inl rfl) g (by decide) (show (b+(14336*x+16*l))%16 = 0 by omega) he)
  let v : VectorRead := ⟨a,c⟩
  have p := p.unpack (v := v.get 0) h rfl rfl rfl
  have p := p.unpack (v := v.get 1) h rfl rfl rfl
  have p := p.unpack (v := v.get 2) h rfl rfl rfl
  have p := p.unpack (v := v.get 3) h rfl rfl rfl
  exact ⟨v,p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩

end Lachesis.AllReduce.Push
