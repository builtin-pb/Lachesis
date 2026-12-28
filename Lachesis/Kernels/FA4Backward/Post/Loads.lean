import Kernels.FA4Backward.Post.First
import Kernels.FA4Backward.Post.Convert

/-! # The 32 accumulator loads in each converter

Each instruction reads two 64-bit elements. Retain the answers in
instruction order and the records in reverse order, as in `Script.Walk`.
The picks used for nonnumeric answers stay attached to the same
instruction until the execution identifies the bytes. -/

namespace Lachesis.Backward.Post
open Front Setup Lachesis.Flow
open AllReduce (readVec)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {S : Launches} (D : Setup S) (x : Grad) (t : S.Thread)

def loadRecord (j : Nat) (z : Told) : Record :=
  readVec (D.vector t (source D x t j) 8 2) .weak z

def loadLog (u : Nat → Told) (k : Nat) : List Record :=
  ((List.range k).map fun j => loadRecord D x t j (u j)).reverse

theorem load_mem (u : Nat → Told) {j : Nat} (hj : j < 32) :
    loadRecord D x t j (u j) ∈ loadLog D x t u 32 := by
  unfold loadLog
  exact List.mem_reverse.mpr (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩)

/-- Register `i` in `rawRegs` is element `i%2` of instruction `i/2`. -/
def loadRaw (u : Nat → Told) (v : Nat → Pick) (i : Nat) :=
  ((u (i/2)).own (i%2)).loaded 8 ((v (i/2)).num (i%2))

variable {D x t} {A : Type} {p : Script A} {a : Nat → A} {f : List A} {log : List Record}
  {n m : Nat} {K : State → Prop} {tail : Regs}

namespace Loads

private theorem push {u : Nat → Told} {z : Told} {j : Nat} :
    loadLog D x t (fun i => if i = j then z else u i) (j+1) =
      loadRecord D x t j z :: loadLog D x t u j := by
  have eq : ((List.range j).map fun i => loadRecord D x t i (if i = j then z else u i)) =
      ((List.range j).map fun i => loadRecord D x t i (u i)) := by
    refine List.map_congr_left fun i hi => ?_
    rw [ite_eq_right (List.mem_range.mp hi).ne]
  rw [loadLog,List.range_succ,List.map_append,eq,List.reverse_append,List.map_singleton,
    List.reverse_singleton]
  simp only [↓reduceIte,List.singleton_append,loadLog]

private theorem pair {d j : Nat} {u : Nat → Told} {v : Nat → Pick} {z : Told} {w : Pick} :
    rawRegs d (loadRaw (fun i => if i = j then z else u i)
      (fun i => if i = j then w else v i)) (2*(j+1)) ++ tail =
    Script.loaded (rawRegs d (loadRaw u v) (2*j) ++ tail) 8 [d+2*j,d+2*j+1] z w := by
  have eq : rawRegs d (loadRaw (fun i => if i = j then z else u i)
      (fun i => if i = j then w else v i)) (2*j) = rawRegs d (loadRaw u v) (2*j) := by
    unfold rawRegs
    refine List.map_congr_left fun i hi => ?_
    have small := List.mem_range.mp (List.mem_reverse.mp hi)
    simp only [loadRaw,ite_eq_right (show i/2 ≠ j by omega)]
  rw [show 2*(j+1) = 2*j+1+1 by omega,rawRegs_succ,rawRegs_succ,eq]
  simp only [loadRaw,show (2*j+1)/2 = j by omega,show (2*j+1)%2 = 1 by omega,
    show 2*j/2 = j by omega,show 2*j%2 = 0 by omega,ite_eq_left (show j = j from rfl)]
  rfl

open private below from Kernels.FA4Backward.Post.Convert in
private theorem run {line : Nat → Flow.Line} {N pc d : Nat} (h : Active D x t)
    (tx : OfText (S.prog.env t) line N 0) (room : pc+32 ≤ N) (pos : 0 < d)
    (site : ∀ j < 32, line (pc+j) = (none,.ld .weak (.sp .global) 8 [d+2*j,d+2*j+1]
      (.disp (d-1) 64 (displacement x j : Int))))
    (base : tail.lookup (d-1) = some (source D x t 0))
    (meet : ∀ j < 32, p.meetings (a j) = 0)
    (shape : ∀ j < 32, ∀ z, p.shape (a j) m (loadRecord D x t j z))
    (k : Nat) (hk : k ≤ 32)
    (cont : ∀ u v, p.Walk t K n (pc+k) m (rawRegs d (loadRaw u v) (2*k) ++ tail)
      f (loadLog D x t u k ++ log)) :
    p.Walk t K (n+k) pc m tail ((List.range k).map a ++ f) log := by
  induction k generalizing n f with
  | zero => exact cont (fun _ => .all) (fun _ => .all)
  | succ j ih =>
    have small : j < 32 := hk
    rw [List.range_succ,List.map_append,List.append_assoc,show n+j.succ = n+1+j by omega]
    refine ih (n:=n+1) (f:=a j :: f) (by omega) ?_
    intro u v
    have addr := (below d (loadRaw u v) tail (2*j) (by omega : d-1 < d)).trans base
    refine Script.load tx (Nat.blt_eq.mpr (by omega)) (site j small)
      (addr:=source D x t j) ?_ ((h.source_access small).elems (w:=8) (n:=2) t (.inl rfl))
      (meet j small) (shape j small) ?_
    · simp [opd,addr,h.source_disp small]
    intro z w _
    have next := cont (fun i => if i = j then z else u i) (fun i => if i = j then w else v i)
    rw [pair,push] at next
    exact next

end Loads

/-- Q PCs 35–66. The last sixteen loads start 1024 bytes after the
corresponding loads in the first half. -/
theorem loadsQ (h : Active D .q t)
    (base : tail.lookup 41 = some (source D .q t 0))
    (meet : ∀ j < 32, p.meetings (a j) = 0)
    (shape : ∀ j < 32, ∀ z, p.shape (a j) m (loadRecord D .q t j z))
    (cont : ∀ u v, p.Walk t K n 67 m (rawRegs 42 (loadRaw u v) 64 ++ tail)
      f (loadLog D .q t u 32 ++ log)) :
    p.Walk t K (n+32) 35 m tail ((List.range 32).map a ++ f) log := by
  refine Loads.run (d:=42) (pc:=35) h h.query_text (by decide) (by decide) ?_
    base meet shape 32 le_rfl cont
  intro j hj
  interval_cases j <;> rfl

/-- K and V PCs 26–57, including the padded rows. -/
theorem loadsKV (h : Active D x t) (hx : x ≠ .q)
    (base : tail.lookup 32 = some (source D x t 0))
    (meet : ∀ j < 32, p.meetings (a j) = 0)
    (shape : ∀ j < 32, ∀ z, p.shape (a j) m (loadRecord D x t j z))
    (cont : ∀ u v, p.Walk t K n 58 m (rawRegs 33 (loadRaw u v) 64 ++ tail)
      f (loadLog D x t u 32 ++ log)) :
    p.Walk t K (n+32) 26 m tail ((List.range 32).map a ++ f) log := by
  refine Loads.run (d:=33) (pc:=26) h (h.kv_text hx) (by decide) (by decide) ?_
    base meet shape 32 le_rfl cont
  intro j hj
  rw [displacement,ite_eq_right hx]
  interval_cases j <;> rfl

end Lachesis.Backward.Post

#print axioms Lachesis.Backward.Post.loadsQ
#print axioms Lachesis.Backward.Post.loadsKV
