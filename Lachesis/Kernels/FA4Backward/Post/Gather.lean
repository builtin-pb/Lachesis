import Kernels.FA4Backward.Post.Output
import Kernels.FA4Backward.Post.Permute

/-! # Fifteen unconditional shared loads in each converter

For each row the text uses four temporary registers for the permuted
address and four for the values kept until the global stores. Number
the answers by store index. Index zero has no record here because its
load is in the first store's branch. -/

namespace Lachesis.Backward.Post
open Front Setup Lachesis.Flow

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

structure Fetched (d : Nat) (tail b' : Regs) (u : Nat → Told) (v : Nat → Pick) : Prop where
  below : Below (d-4) tail b'
  atWord : ∀ j, 0 < j → j < 16 → ∀ i < 4,
    b'.lookup (d+8*(j-1)+i) = some (pending u v j i)

variable {S : Launches} {D : Setup S} {x : Grad} {t : S.Thread}
  {endLog : List Record → Prop} {n m : Nat} {l : List Record} {f : List Act}
  {tail b : Regs}

theorem reload_mem (t : S.Thread) (u : Nat → Told) {j : Nat} (pos : 0 < j) (hj : j < 16) :
    reload t j (u j) ∈ reloads t u 15 := by
  unfold reloads
  apply List.mem_reverse.mpr
  refine List.mem_map.mpr ⟨j-1,List.mem_range.mpr (by omega),?_⟩
  change reload t (j-1+1) (u (j-1+1)) = reload t j (u j)
  rw [Nat.sub_add_cancel pos]

namespace Gather

private structure Lines (line : Nat → Flow.Line) (N pc d a : Nat) : Prop where
  room : pc+75 ≤ N
  add : ∀ k < 15, line (pc+5*k) =
    (none,.alu (.add 32) (d-4+8*k) [.reg a,.imm (1024*(k+1))])
  perm : ∀ k < 15, Permutes line (pc+5*k+1) (d-4+8*k+1) (d-4+8*k)
  ld : ∀ k < 15, line (pc+5*k+4) =
    (none,.ld .weak (.sp .shared) 4 [d+8*k,d+8*k+1,d+8*k+2,d+8*k+3]
      (.disp (d-4+8*k+1+2) 32 0))

private theorem query : Lines finishQ.line 602 360 448 435 := by
  refine ⟨by decide,?_,?_,?_⟩
  · intro k hk; interval_cases k <;> rfl
  · intro k hk; interval_cases k <;> exact ⟨rfl,rfl,rfl⟩
  intro k hk; interval_cases k <;> rfl

private theorem key : Lines finishKV.line 558 317 407 394 := by
  refine ⟨by decide,?_,?_,?_⟩
  · intro k hk; interval_cases k <;> rfl
  · intro k hk; interval_cases k <;> exact ⟨rfl,rfl,rfl⟩
  intro k hk; interval_cases k <;> rfl

/-- One vector load, also valid for the guarded reload at index zero. -/
theorem four (b : Regs) (d : Nat) (z : Told) (w : Pick) :
    let b' := Script.loaded b 4 [d,d+1,d+2,d+3] z w
    Below d b b' ∧ ∀ i < 4, b'.lookup (d+i) = some ((z.own i).loaded 4 (w.num i)) := by
  let word := fun i => (z.own i).loaded 4 (w.num i)
  let regs : Regs := (d+3,word 3)::(d+2,word 2)::(d+1,word 1)::(d,word 0)::b
  change Below d b regs ∧ ∀ i < 4, regs.lookup (d+i) = some (word i)
  unfold regs
  constructor
  · intro i hi
    rw [lookup_low (by omega),lookup_low (by omega),lookup_low (by omega),lookup_low hi]
  intro i hi
  interval_cases i
  · rw [Nat.add_zero,lookup_low (by omega),lookup_low (by omega),lookup_low (by omega)]
    simp
  · rw [lookup_low (by omega),lookup_low (by omega)]
    simp
  · rw [lookup_low (by omega)]
    simp
  simp

variable {line : Nat → Flow.Line} {N pc d a k : Nat}

private theorem vector (h : Active D x t) (tx : OfText (S.prog.env t) line N 0)
    (code : Lines line N pc d a) (hk : k < 15)
    (ptr : b.lookup a = some (plain (tid t/16) (tid t%16)))
    (cont : ∀ (z : Told) (w : Pick) (b' : Regs), Below (d-4+8*k) b b' →
      (∀ i < 4, b'.lookup (d+8*k+i) = some ((z.own i).loaded 4 (w.num i))) →
      (script D x t endLog).Walk t (fun _ => True) n (pc+5*k+5) m b' f
        (reload t (k+1) z :: l)) :
    (script D x t endLog).Walk t (fun _ => True) (n+5) (pc+5*k) m b
      (.reload (k+1) :: f) l := by
  have room := code.room
  have hj : k+1 < 16 := by omega
  refine Go.alu tx (Nat.blt_eq.mpr (by omega)) (code.add k hk)
    (ns:=[plain (tid t/16) (tid t%16),1024*(k+1)]) (by simp [vals,opd,ptr])
    rfl rfl (h.gather_add hj) ?_
  refine permute (p:=script D x t endLog) (r:=row t (k+1)) (i:=tid t%16)
    tx (by omega) (code.perm k hk) (by omega) (by simp) (h.row_lt hj)
    (Nat.mod_lt _ (by decide)) ?_
  intro s keep addr
  refine Script.load tx (Nat.blt_eq.mpr (by omega)) (code.ld k hk)
    (addr:=gather t (k+1)) ?_ (h.gather_elems hj) rfl (fun z => ⟨hj,z,rfl⟩) ?_
  · simp only [opd,addr]
    exact congrArg some (h.gather_disp hj)
  intro z w _
  obtain ⟨old,here⟩ := four s (d+8*k) z w
  refine cont z w _ ?_ here
  intro i hi
  rw [old _ (by omega),keep _ (by omega),lookup_low hi]

private theorem push {u : Nat → Told} {z : Told} :
    reloads t (fun j => if j = k+1 then z else u j) (k+1) =
      reload t (k+1) z :: reloads t u k := by
  have eq : ((List.range k).map fun i =>
      reload t (i+1) (if i+1 = k+1 then z else u (i+1))) =
      ((List.range k).map fun i => reload t (i+1) (u (i+1))) := by
    refine List.map_congr_left fun i hi => ?_
    have lt := List.mem_range.mp hi
    rw [ite_eq_right (show i+1 ≠ k+1 by omega)]
  rw [reloads,List.range_succ,List.map_append,eq,List.reverse_append,List.map_singleton,
    List.reverse_singleton]
  simp only [↓reduceIte,List.singleton_append,reloads]

/-- The row at index `k+1` writes above all four results of each previous
row. It leaves the input pointer and the earlier store operands intact. -/
private theorem run (h : Active D x t) (tx : OfText (S.prog.env t) line N 0)
    (code : Lines line N pc d a) (bound : ∀ z ∈ tail, z.1 < d-4)
    (ptr : tail.lookup a = some (plain (tid t/16) (tid t%16))) (hk : k ≤ 15)
    (cont : ∀ (u : Nat → Told) (v : Nat → Pick) (b' : Regs), Below (d-4) tail b' →
      (∀ j, 0 < j → j < k+1 → ∀ i < 4,
        b'.lookup (d+8*(j-1)+i) = some (pending u v j i)) →
      (script D x t endLog).Walk t (fun _ => True) n (pc+5*k) m b' f
        (reloads t u k ++ l)) :
    (script D x t endLog).Walk t (fun _ => True) (n+5*k) pc m tail
      (((List.range k).map fun j => Act.reload (j+1)) ++ f) l := by
  have ha : a < d-4 := bound _ (Lachesis.Realizable.Layout.lookup_mem ptr)
  induction k generalizing n f with
  | zero =>
    exact cont (fun _ => .all) (fun _ => .all) tail (fun _ _ => rfl) (by intro j hj lt; omega)
  | succ k ih =>
    rw [List.range_succ,List.map_append,List.append_assoc,show n+5*k.succ = n+5+5*k by omega]
    refine ih (n:=n+5) (f:=Act.reload (k+1) :: f) (by omega) ?_
    intro u v b low done
    rw [show pc+5*k.succ = pc+5*k+5 by omega] at cont
    refine vector h tx code hk ((low a ha).trans ptr) ?_
    intro z w b' keep here
    have next := cont (fun j => if j = k+1 then z else u j)
      (fun j => if j = k+1 then w else v j) b'
    rw [push] at next
    refine next ?_ ?_
    · intro i hi
      exact (keep i (by omega)).trans (low i hi)
    intro j pos hj i hi
    rcases (show j < k+1 ∨ j = k+1 by omega) with lt|rfl
    · rw [keep _ (by omega)]
      simpa only [pending,ite_eq_right lt.ne] using done j pos lt i hi
    rw [show k+1-1 = k by omega]
    simpa only [pending,↓reduceIte] using here i hi

end Gather

/-- Q PCs 360–434. -/
theorem gatherQ (h : Active D .q t) (bound : ∀ z ∈ tail, z.1 < 444)
    (ptr : tail.lookup 435 = some (plain (tid t/16) (tid t%16)))
    (cont : ∀ u v b', Fetched 448 tail b' u v →
      (script D .q t endLog).Walk t (fun _ => True) n 435 3 b' f (reloads t u 15 ++ l)) :
    (script D .q t endLog).Walk t (fun _ => True) (n+75) 360 3 tail
      (((List.range 15).map fun j => Act.reload (j+1)) ++ f) l := by
  refine Gather.run (n:=n) (k:=15) h h.query_text Gather.query bound ptr le_rfl ?_
  exact fun u v b' low words => cont u v b' ⟨low,words⟩

/-- K and V PCs 317–391. -/
theorem gatherKV (h : Active D x t) (hx : x ≠ .q) (bound : ∀ z ∈ tail, z.1 < 403)
    (ptr : tail.lookup 394 = some (plain (tid t/16) (tid t%16)))
    (cont : ∀ u v b', Fetched 407 tail b' u v →
      (script D x t endLog).Walk t (fun _ => True) n 392 2 b' f (reloads t u 15 ++ l)) :
    (script D x t endLog).Walk t (fun _ => True) (n+75) 317 2 tail
      (((List.range 15).map fun j => Act.reload (j+1)) ++ f) l := by
  refine Gather.run (n:=n) (k:=15) h (h.kv_text hx) Gather.key bound ptr le_rfl ?_
  exact fun u v b' low words => cont u v b' ⟨low,words⟩

end Lachesis.Backward.Post

#print axioms Lachesis.Backward.Post.gatherQ
#print axioms Lachesis.Backward.Post.gatherKV
