import Kernels.FA4Backward.Main.ComputeStart
import Kernels.FA4Backward.Post.Loads

/-! # Reading the two rows saved by preprocessing

The LSE row is read by four floats at a time. The dot row is read
by two packed pairs. In each case a group owns columns 0–31 or
32–63, then reads the same columns of the other half. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t u : S.Thread}
  {i n m k : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}
set_option maxRecDepth 24576
set_option maxHeartbeats 2400000

open AllReduce (readVec)
open Final (group)
open Post (rawRegs rawRegs_succ)

namespace Stats

def start (dot : Bool) := if dot then 214528 else 214016
def laneWidth (dot : Bool) := if dot then 8 else 4
def count (dot : Bool) := if dot then 2 else 4
def off (g j : Nat) := 256*g+16*j
def loc (t : S.Thread) (dot : Bool) (g j : Nat) :=
  128*group t + start dot + off g j

def elements (t : S.Thread) (dot : Bool) (g j : Nat) :=
  (List.range (count dot)).map fun r =>
    sharedBytes (block t) (loc t dot g j + r * laneWidth dot) (laneWidth dot)

def action (t : S.Thread) (dot : Bool) (g j : Nat) :=
  Act.localStep fun r => ∃ u, r = readVec (elements t dot g j) .weak u

def actions (t : S.Thread) (dot : Bool) (g : Nat) :=
  (List.range 8).map (action t dot g)

structure Reply where
  told : Nat → Told
  pick : Nat → Pick

def raw (dot : Bool) (r : Reply) (i : Nat) :=
  let j := i / count dot
  let k := i % count dot
  ((r.told j).own k).loaded (laneWidth dot) ((r.pick j).num k)

def records (t : S.Thread) (dot : Bool) (g : Nat) (u : Nat → Told) (k : Nat) :=
  ((List.range k).map fun j => readVec (elements t dot g j) .weak (u j)).reverse

variable {dot : Bool} {pc d g j : Nat} {b : Regs}

private theorem push {u : Nat → Told} {z : Told} :
    records t dot g (fun i => if i=j then z else u i) (j+1) =
      readVec (elements t dot g j) .weak z :: records t dot g u j := by
  have eq : ((List.range j).map fun i => readVec (elements t dot g i) .weak
      (if i=j then z else u i)) =
      ((List.range j).map fun i => readVec (elements t dot g i) .weak (u i)) := by
    refine List.map_congr_left fun i hi => ?_
    rw [ite_eq_right (List.mem_range.mp hi).ne]
  rw [records,List.range_succ,List.map_append,eq,List.reverse_append,List.map_singleton,
    List.reverse_singleton]
  simp only [↓reduceIte,List.singleton_append,records]

def regs (dot : Bool) (d j : Nat) : List Reg :=
  if dot then [d+2*j,d+2*j+1]
  else [d+4*j,d+4*j+1,d+4*j+2,d+4*j+3]

private theorem append {u : Nat → Told} {v : Nat → Pick} {z : Told} {w : Pick} :
    rawRegs d (raw dot ⟨fun i => if i=j then z else u i,fun i => if i=j then w else v i⟩)
        (count dot*(j+1)) ++ b =
      Script.loaded (rawRegs d (raw dot ⟨u,v⟩) (count dot*j) ++ b)
        (laneWidth dot) (regs dot d j) z w := by
  have eq : rawRegs d (raw dot ⟨fun i => if i=j then z else u i,
      fun i => if i=j then w else v i⟩) (count dot*j) =
      rawRegs d (raw dot ⟨u,v⟩) (count dot*j) := by
    unfold rawRegs
    refine List.map_congr_left fun i hi => ?_
    have small := List.mem_range.mp (List.mem_reverse.mp hi)
    have ne : i/count dot ≠ j := by cases dot <;> unfold count at * <;> simp at * <;> omega
    simp only [raw,ite_eq_right ne]
  cases dot
  · simp [count] at eq
    change rawRegs d _ (4*j+4) ++ b = _
    rw [rawRegs_succ,rawRegs_succ,rawRegs_succ,rawRegs_succ,eq]
    simp only [raw, count, laneWidth, Bool.false_eq_true,show (4*j )/4 = j by omega,
      show (4*j )%4 = 0 by omega,
      show (4*j+1)/4 = j by omega,
      show (4*j+1)%4 = 1 by omega,
      show (4*j+2)/4 = j by omega,
      show (4*j+2)%4 = 2 by omega,
      show (4*j+3)/4 = j by omega,
      show (4*j+3)%4 = 3 by omega,↓reduceIte]
    rfl
  · simp [count] at eq
    change rawRegs d _ (2*j+2) ++ b = _
    rw [rawRegs_succ,rawRegs_succ,eq]
    simp only [raw, count, laneWidth,show (2*j )/2 = j by omega,
      show (2*j )%2 = 0 by omega,
      show (2*j+1)/2 = j by omega,
      show (2*j+1)%2 = 1 by omega,↓reduceIte]
    rfl

theorem site (h : Active D t) (hg : g < 2) (hj : j < 8) :
    (S.prog.env t).elems (.sp .shared) (laneWidth dot) (regs dot d j).length
      (base t+loc t dot g j) = some (elements t dot g j) := by
  have hb := group_bound t
  have he : (regs dot d j).length = count dot := by cases dot <;> rfl
  rw [he]
  refine h.shared_elems ?_ ?_ ?_ ?_ <;>
    cases dot <;> simp [laneWidth,count,start,loc,off] <;> omega

def ptr (dot : Bool) := if dot then 1205 else 1204

def code (dot : Bool) (g d pc : Nat) : Prop :=
  ∀ j < 8, backward.line (pc+j) =
    (none,.ld .weak (.sp .shared) (laneWidth dot) (regs dot d j)
      (.disp (ptr dot) 32 (off g j : Int)))

open private below from Kernels.FA4Backward.Post.Convert in
theorem run (h : Active D t) (hg : g < 2) (hp : pc+8 ≤ 3164)
    (ok : code dot g d pc) (lo : ptr dot < d)
    (addr : b.lookup (ptr dot) = some (groupBase t (start dot)))
    (k : Nat) (hk : k ≤ 8)
    (cont : ∀ u v, (script t done).Walk t (round 2) n (pc+k) m
      (rawRegs d (raw dot ⟨u,v⟩) (count dot*k) ++ b) f (records t dot g u k ++ log)) :
    (script t done).Walk t (round 2) (n+k) pc m b
      ((List.range k).map (action t dot g) ++ f) log := by
  induction k generalizing n f with
  | zero => exact cont (fun _ => .all) (fun _ => .all)
  | succ j ih =>
    have hj : j < 8 := hk
    rw [List.range_succ,List.map_append,List.append_assoc,show n+j.succ = n+1+j by omega]
    refine ih (n:=n+1) (f:=action t dot g j :: f) (by omega) ?_
    intro u v
    have ha := (below d (raw dot ⟨u,v⟩) b (count dot*j) lo).trans addr
    refine Script.load h.text (Nat.blt_eq.mpr (by omega)) (ok j hj)
      (addr:=base t+loc t dot g j) ?_ (site h hg hj) rfl (fun w => ⟨⟨w,rfl⟩,?_⟩) ?_
    · rw [opd,ha]
      have hb := group_bound t
      have endp : loc t dot g j < 231424 := by
        unfold loc off start; split <;> omega
      exact congrArg some (ofInt_add (a:=groupBase t (start dot))
        (j:=(off g j : Int)) (by unfold groupBase loc; omega) (h.shared_lt endp))
    · intro l o ins met
      obtain ⟨st,hst,mem⟩ := met.mem
      obtain rfl := List.mem_singleton.mp hst
      simp at mem
    intro z w _
    have next := cont (fun i => if i=j then z else u i) (fun i => if i=j then w else v i)
    rw [append,push] at next
    exact next

theorem logA : code false 0 1694 2059 := by intro i hi; interval_cases i <;> rfl
theorem logB : code false 1 1871 2201 := by intro i hi; interval_cases i <;> rfl
theorem dotA : code true 0 2121 2392 := by intro i hi; interval_cases i <;> rfl
theorem dotB : code true 1 2293 2512 := by intro i hi; interval_cases i <;> rfl

end Stats
end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.Stats.run
