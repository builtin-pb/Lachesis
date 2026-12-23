import Proofs.Snapshot.Shared.Project.Periodic

/-!
# Bounding a run by its responses

Between marked instructions each local word measure is monotone
and at least one advances whenever the PC fails to increase. Thus
their sum and the PC form a bounded lexicographic ranking. No
nesting tree of loops and no common trip count are required.
-/
namespace Lachesis.Project.WordLoop
open Flow Warp

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)}
  {ps : List WordLoop} {s : State} {i n : Nat} {marker : Nat → Bool}

def passes (ps : List WordLoop) (marker : Nat → Bool) (a b : Nat) : Bool :=
  marker a || (ps.all (fun p => decide (p.cross a b)) &&
    (decide (a < b) || ps.any (fun p => decide (p.back a b))))

def check (ps : List WordLoop) (marker : Nat → Bool) (code : List Line) :=
  code.zipIdx.all fun ((g,o),a) => (succs a g o).all (passes ps marker a)

def height (ps : List WordLoop) (e : Env Nat L) (s : State) :=
  (ps.map (fun p => p.position e s)).sum

def span (ps : List WordLoop) (size : Nat) := size * (modulus * ps.length + 1)

theorem height_bound : height ps e s ≤ modulus * ps.length := by
  induction ps with
  | nil => simp [height]
  | cons p ps ih =>
    change p.position e s + height ps e s ≤ modulus*(ps.length+1)
    rw [Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add ih bound

variable [DecidableEq L] (x : Tape e rs) (entry : e.entry = 0)
  (ok : ∀ p ∈ ps, Checked p e.code)
  (test : check ps marker e.code)

include entry ok in
theorem growth (hi : i < rs.length)
    (cross : ∀ p ∈ ps, p.cross (x.st i).pc (x.st (i+1)).pc) :
    height ps e (x.st i) ≤ height ps e (x.st (i+1)) ∧
    ((∃ p ∈ ps, p.back (x.st i).pc (x.st (i+1)).pc) →
      height ps e (x.st i) < height ps e (x.st (i+1))) := by
  induction ps with
  | nil => simp [height]
  | cons p ps ih =>
    obtain ⟨le,lt⟩ := advance x (ok p List.mem_cons_self) entry hi (cross p List.mem_cons_self)
    obtain ⟨le',lt'⟩ := ih (fun q h => ok q (by simp [h])) (fun q h => cross q (by simp [h]))
    simp only [height,List.map_cons,List.sum_cons] at *
    refine ⟨by omega,?_⟩
    rintro ⟨q,hq,b⟩
    rcases List.mem_cons.mp hq with rfl|h
    · exact Nat.add_lt_add_of_lt_of_le (lt b) le'
    exact Nat.add_lt_add_of_le_of_lt le (lt' ⟨_,h,b⟩)

def rank (ps : List WordLoop) (e : Env Nat L) (s : State) :=
  s.pc + e.code.length * height ps e s

theorem bounded (hi : i < rs.length) :
    rank ps e (x.st i) < span ps e.code.length := by
  obtain ⟨_,_,_,line,_⟩ := stepFacts (x.step (List.getElem?_eq_getElem hi))
  have lt := (List.getElem?_eq_some_iff.mp line).choose
  have le := Nat.mul_le_mul_left e.code.length (height_bound (ps := ps) (e := e) (s := x.st i))
  rw [rank,span,Nat.mul_add,Nat.mul_one]
  omega

include entry ok test in
theorem builds (hi : i+1 < rs.length) (no : marker (x.st i).pc = false) :
    rank ps e (x.st i) < rank ps e (x.st (i+1)) := by
  obtain ⟨_,g,o,line,ff⟩ := stepFacts (x.step (List.getElem?_eq_getElem (Nat.lt_of_succ_lt hi)))
  obtain ⟨_,_,_,line',_⟩ := stepFacts (x.step (List.getElem?_eq_getElem hi))
  have size := (List.getElem?_eq_some_iff.mp line).choose
  have size' := (List.getElem?_eq_some_iff.mp line').choose
  have move := (nextPc_mem (ff.pc (x.fault_free hi))).resolve_right size'.ne
  have all := List.all_eq_true.mp test ((g,o),(x.st i).pc)
    (List.mk_mem_zipIdx_iff_getElem?.mpr line)
  have good := List.all_eq_true.mp all _ move
  change passes ps marker (x.st i).pc (x.st (i+1)).pc at good
  simp only [passes,no,Bool.false_or,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    List.any_eq_true,Bool.or_eq_true] at good
  obtain ⟨a,b⟩ := growth x entry ok (Nat.lt_of_succ_lt hi) good.1
  unfold rank
  rcases good.2 with lt|hit
  · exact Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_left _ a)
  have bigger := Nat.mul_le_mul_left e.code.length (Nat.succ_le_of_lt (b hit))
  rw [Nat.mul_succ] at bigger
  omega

include entry ok test in
theorem extent (cap : tally (fun i => marker (x.st i).pc) rs.length ≤ n) :
    rs.length ≤ span ps e.code.length * (n+1) := by
  exact tally.elapsed (fuel := fun j => rank ps e (x.st j))
    (fun _ => bounded x) (fun _ => builds x entry ok test) cap

end Lachesis.Project.WordLoop
