import Kernels.AllReduce.Push.Head
import Kernels.AllReduce.Address

/-! # The push reads the workspace

First follow both loads for arbitrary replies. Their values follow later from the order of the block counter. The index into the rank table uses signed multiplication, with a nonnegative first operand on every lane. -/

namespace Lachesis.AllReduce
open Front Lachesis.Flow

theorem positive32 {v : Nat} (h : v < 2^31) : toInt 32 v = v := by
  unfold toInt
  rw [Nat.mod_eq_of_lt (by omega : v < 2^32),ite_eq_left h]

theorem wideSigned {x y : Nat} (hx : x < 2^31) (hy : y < 2^31) :
    AluOp.apply (.mulWide 32 true) [x,y] = x*y := by
  change ofInt 64 (toInt 32 x * toInt 32 y) = _
  rw [positive32 hx, positive32 hy, ← Nat.cast_mul]
  exact ofInt_nat (lt_trans (Nat.mul_lt_mul_of_lt_of_lt hx hy) (by decide))

theorem fitsColumn {v : Nat} (hv : v < 7168) :
    AluOp.apply (.setp .ge 32 true) [v,7168] = 0 := by
  rw [a_ges,positive32 (by decide),positive32 (by omega)]
  exact ind_zero (by omega)

structure VectorRead where
  told : Told
  pick : Pick

def VectorRead.get (a : VectorRead) (i : Nat) : Nat := reply a.told a.pick i

namespace Push

structure Turn where
  first : VectorRead
  lengths : VectorRead

def Turn.twice (w : Turn) : Nat := w.first.get 0 * 2 % 2^32
def Turn.half (w : Turn) : Nat := w.first.get 2 % 2^32 / 2
def Turn.base (w : Turn) : Nat := w.half * w.twice

def ready (C : Calls) (r n x y u : Nat) (w : Turn) : Regs :=
  [(22,3*C.size),(24,w.first.get 1),(25,w.first.get 2),(26,w.first.get 3),
   (27,w.lengths.get 0),(28,w.lengths.get 1),(29,r),(32,C.buffer r r),
   (33,w.twice),(35,w.base),(36,C.group r)] ++ atGrid n x y u

def turnReads {S : Launches} (κ : Fin S.launches.length) (C : Calls) (r i : Nat) (w : Turn) : Actions :=
  [(i+1, argumentRead (S := S) κ 640 8 (.num (C.place (8+r)))),
   (i+3, argumentRead (S := S) κ 568 8 (.num (3*C.size))),
   (i+4, readVec (heapVec κ.val 8 0 4 4) .weak w.first.told),
   (i+5, readVec (heapVec κ.val 8 16 4 2) .weak w.lengths.told),
   (i+6, argumentRead (S := S) κ 580 4 (.num r)),
   (i+9, argumentRead (S := S) κ (40+8*r) 8 (.num (C.buffer r r))),
   (i+13, argumentRead (S := S) κ 552 8 (.num (C.group r)))]

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

variable {S : Launches} {C : Calls} {t : S.Thread} {j r n x y u i : Nat}
    {T : Track (S.prog.env t) (Follows (S := S) t.1)}

theorem read_turn (H : History S C) (hl : Launch C t.1.val j r n S.launches[t.1])
    (h : OfText (S.prog.env t) text.line Site.pushEnd 0)
    (hr : r < 8) (hy : y < 7) (hu : u < 128)
    (p : T.Walk i i 16 0 (atGrid n x y u) []) :
    ∃ w, T.Walk i (i+15) 31 0 (ready C r n x y u w) (turnReads (S := S) t.1 C r i w) := by
  have g := hl.words_at (H.admits t.1)
  have hb := g.bound
  have al := (H.contract.aligned.2.2 (8+r)).1
  have p := p.alu (ns := [8*(128*y+u),7168]) (w := 0) h rfl rfl rfl rfl rfl (fitsColumn (by omega))
  have p := p.field (x := 20) (o := 640) (n := 8) H h rfl rfl rfl (.inr rfl) rfl (by decide) hl.turn
  have p := p.alu (ns := [C.place (8+r)]) (w := C.place (8+r)) h rfl rfl rfl rfl rfl rfl
  have p := p.field (x := 22) (o := 568) (n := 8) H h rfl rfl rfl (.inr rfl) rfl (by decide) hl.buffers.2.2.2
  obtain ⟨a,b,p⟩ := p.read4 h rfl rfl
    (show some (ofInt 64 (↑(C.place (8+r)) + 0)) = some (C.place (8+r)+0) from
      congrArg some (ofInt_add (by omega) (by omega)))
    (H.elems_heap t (.inl rfl) g (by decide) (by omega) (by decide))
  obtain ⟨c,d,p⟩ := p.read2 h rfl rfl
    (show some (ofInt 64 (↑(C.place (8+r)) + 16)) = some (C.place (8+r)+16) from
      congrArg some (ofInt_add (by omega) (by omega)))
    (H.elems_heap t (.inl rfl) g (by decide) (by omega) (by decide))
  have p := p.field (x := 29) (o := 580) (n := 4) H h rfl rfl rfl (.inl rfl) rfl (by decide) hl.ranks.2
  have p := p.alu (ns := [r,8]) (w := r*8) h rfl rfl rfl rfl rfl (wideSigned (by omega) (by decide))
  have p := p.alu (ns := [262144,r*8]) (w := 262144+r*8) h rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.mod_eq_of_lt (by omega)])
  have p := p.field (x := 32) (o := 40+8*r) (n := 8) H h rfl rfl
    (show some (ofInt 64 (↑(262144+r*8) + 40)) = some (262144+(40+8*r)) from
      congrArg some (ofInt_add (by omega) (by omega))) (.inr rfl) (by omega) (by omega) (hl.buffers.1 r hr)
  let w : Turn := ⟨⟨a,b⟩,⟨c,d⟩⟩
  have p := p.alu (ns := [w.first.get 0,1]) (w := w.twice) h rfl rfl rfl rfl rfl (a_shl rfl)
  have p := p.alu (ns := [w.first.get 2,1]) (w := w.half) h rfl rfl rfl rfl rfl (a_shr_div rfl)
  have p := p.alu (ns := [w.half,w.twice]) (w := w.base) h rfl rfl rfl rfl rfl
    (a_wide (by unfold Turn.half; omega) (by unfold Turn.twice; omega))
  have p := p.field (x := 36) (o := 552) (n := 8) H h rfl rfl rfl (.inr rfl) rfl (by decide) hl.buffers.2.1
  have p := p.branch (w := 0) h rfl rfl rfl
  exact ⟨w,p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩

end Push
end Lachesis.AllReduce
