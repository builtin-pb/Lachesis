import Kernels.AllReduce.Push.Shard

/-! # The push to the summing rank

The guard applies to the same offset as the address fed to the store. All lanes reach the launch of dependents. -/

namespace Lachesis.AllReduce.Push
open Front Lachesis.Flow

def Turn.shard (w : Turn) (x r l : Nat) : Nat :=
  (w.base + 14336*(x/8*8+r) + 16*l)%2^64

def pairs (v : VectorRead) : List Nat := [pair v 0,pair v 1,pair v 2,pair v 3]

def unicast (κ a o : Nat) (v : VectorRead) : Record :=
  writeVec (heapVec κ a o 4 4) (.strong .relaxed .sys) 4 (pairs v)

def send (κ : Nat) (C : Calls) (r x o i : Nat) (v : VectorRead) : Actions :=
  if o+16 ≤ 3*C.size then [(i+15, if (C.buffer r (x%8)+o)%16 = 0 then
    unicast κ (x%8) o v else .fail ⟨[],[]⟩)] else []

def afterSend (C : Calls) (o i : Nat) : Nat := if o+16 ≤ 3*C.size then i+16 else i+11

variable {S : Launches} {C : Calls} {t : S.Thread} {j r n x y u i : Nat}
    {T : Track (S.prog.env t) (Follows (S := S) t.1)} {w : Turn} {v : VectorRead}

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

theorem transmit (H : History S C) (hl : Launch C t.1.val j r n S.launches[t.1])
    (h : OfText (S.prog.env t) text.line Site.pushEnd 0)
    (hr : r < 8) (hx : x < 2048) (hy : y < 7) (hu : u < 128)
    (p : T.Walk i i 76 0 ([(56,sent (half v 7)), (55,sent (half v 6)),
        (54,sent (half v 5)), (53,sent (half v 4)), (52,sent (half v 3)),
        (51,sent (half v 2)), (50,sent (half v 1)), (49,sent (half v 0)),
        (39,C.buffer r (x%8))] ++ ready C r n x y u w) []) :
    T.Walk i (afterSend C (w.shard x r (128*y+u)) i) 92 0 (ready C r n x y u w)
      (send t.1.val C r x (w.shard x r (128*y+u)) i v) := by
  let b := C.buffer r (x%8)
  let a := x/8*8+r
  let l := 128*y+u
  have ha : a < 2048 := by unfold a; omega
  have hll : l < 896 := by unfold l; omega
  have p := p.alu (ns := [r,x/8*8]) (w := a) h rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.mod_eq_of_lt (by omega),Nat.add_comm])
  have p := p.alu (ns := [a,7168]) (w := a*7168) h rfl rfl rfl rfl rfl
    (by rw [a_mul,Nat.mod_eq_of_lt (by omega)])
  have p := p.alu (ns := [b,w.base]) (w := (b+w.base)%2^64) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [a*7168,2]) (w := 14336*a) h rfl rfl rfl rfl rfl
    (by rw [wideSigned (by omega) (by decide)]; omega)
  have p := p.alu (ns := [(b+w.base)%2^64,14336*a]) (w := (b+(w.base+14336*a))%2^64)
    h rfl rfl rfl rfl rfl (more _ _ _)
  have p := p.alu (ns := [l,16]) (w := 16*l) h rfl rfl rfl rfl rfl
    (by rw [a_wide (by omega) (by decide),Nat.mul_comm])
  let o := w.shard x r l
  have p := p.alu (ns := [(b+(w.base+14336*a))%2^64,16*l]) (w := (b+o)%2^64)
    h rfl rfl rfl rfl rfl (by rw [more]; unfold o Turn.shard; rw [Nat.add_mod_mod])
  have lo : o < 2^64 := Nat.mod_lt _ (by decide)
  have p := p.alu (ns := [(b+o)%2^64,b]) (w := o) h rfl rfl rfl rfl rfl
    (by rw [offset,Nat.mod_eq_of_lt lo])
  have p := p.alu (ns := [3*C.size,18446744073709551600]) (w := 3*C.size-16)
    h rfl rfl rfl rfl rfl (lastStart H)
  have p := p.alu (ns := [o,3*C.size-16]) (w := ind (¬o+16 ≤ 3*C.size))
    h rfl rfl rfl rfl rfl (outside H lo)
  have p := p.branch (w := ind (¬o+16 ≤ 3*C.size)) h rfl rfl rfl
  unfold afterSend send
  by_cases yes : o+16 ≤ 3*C.size
  · rw [ite_eq_left yes,ite_eq_left yes]
    rw [ite_eq_left (ind_zero (not_not.mpr yes))] at p
    have p := p.alu (ns := [sent (half v 0),sent (half v 1)]) (w := pair v 0) h rfl rfl rfl rfl rfl rfl
    have p := p.alu (ns := [sent (half v 2),sent (half v 3)]) (w := pair v 1) h rfl rfl rfl rfl rfl rfl
    have p := p.alu (ns := [sent (half v 4),sent (half v 5)]) (w := pair v 2) h rfl rfl rfl rfl rfl rfl
    have p := p.alu (ns := [sent (half v 6),sent (half v 7)]) (w := pair v 3) h rfl rfl rfl rfl rfl rfl
    have g := hl.buffers_at (H.admits t.1) (show x%8 < 8 by omega)
    have hb : b + 3*C.size < 2^64 := g.bound
    have p := guarded (xs := pairs v) H h g yes p rfl rfl
      (show some (ofInt 64 (↑((b+o)%2^64 : Nat) + 0)) = some (b+o) from
        congrArg some (ofInt_add (by omega) (by omega))) rfl rfl
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  · rw [ite_eq_right yes,ite_eq_right yes]
    have nn : ind (¬o+16 ≤ 3*C.size) ≠ 0 := ind_ne.mpr yes
    rw [ite_eq_right nn] at p
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.AllReduce.Push
