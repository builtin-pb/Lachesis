import Kernels.FA4Backward.Main.MmaStep
import Kernels.FA4Backward.Main.Seed

/-! # Registers across a group of eight paired instructions

The input list of a span can include arbitrary lower, live registers.
Expose just the sources at the front of the list while following the
arithmetic. At the join, discard all temporary assignments in one step.
-/

namespace Lachesis.Backward.Main.Chunks
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t : S.Thread} {d n m pc v i : Nat}
  {b c args save : Regs} {log : List Record} {f : List Act} {done : List Record → Prop}

def Live (d : Nat) (b : Regs) : Prop :=
  b.all (fun z => decide (z.1 < d)) = true ∧ Keeps b b

private theorem pair {a : Regs} (ha : Keeps a args) (hb : Keeps a b) :
    Keeps a (args ++ b) := by
  induction args with
  | nil => exact hb
  | cons z xs ih => exact ⟨ha.1,ih ha.2⟩

/-- The sources are still available at their old register numbers. -/
theorem expose (hb : Live d b) (ha : Keeps b args)
    (cont : (script t done).Walk t (round v) n pc m (args ++ b) f log) :
    (script t done).Walk t (round v) n pc m b f log :=
  Go.sel (pair ha hb.2) cont

private theorem unchanged (hb : Live d b) (ha : Keeps b args)
    (new : Regs) (hn : new.all (fun z => decide (d ≤ z.1)) = true) :
    Keeps (new ++ (args ++ b)) b := by
  have low : ∀ r < d, ∀ x, b.lookup r = some x →
      (new ++ (args ++ b)).lookup r = some x := by
    intro r hr x hx
    have miss : new.lookup r = none := by
      cases he : new.lookup r with
      | none => rfl
      | some w =>
        have le : d ≤ r :=
          of_decide_eq_true (List.all_eq_true.mp hn _ (Lachesis.Realizable.Layout.lookup_mem he))
        omega
    rw [List.lookup_append,miss]
    change (args ++ b).lookup r = some x
    rw [List.lookup_append]
    cases hit : args.lookup r with
    | none => exact hx
    | some w =>
      obtain rfl : w = x := Option.some.inj ((ha.lookup hit).symm.trans hx)
      rfl
  suffices ∀ a : Regs, a.all (fun z => decide (z.1 < d)) = true → Keeps b a →
      Keeps (new ++ (args ++ b)) a from this _ hb.1 hb.2
  intro a
  induction a with
  | nil => exact fun _ _ => True.intro
  | cons z xs ih =>
    intro h k
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨low _ h.1 _ k.1,ih h.2 k.2⟩

theorem restore (hb : Live d b) (ha : Keeps b args) (k : Nat)
    (tail : c.drop k = args ++ b)
    (fresh : (c.take k).all (fun z => decide (d ≤ z.1)) = true) : Keeps c b := by
  have keep := unchanged hb ha (c.take k) fresh
  rw [← tail,List.take_append_drop] at keep
  exact keep

theorem retain (hb : Live d b) (ha : Keeps b args) (k : Nat)
    (tail : c.drop k = args ++ b)
    (fresh : (c.take k).all (fun z => decide (d ≤ z.1)) = true)
    (copy : Keeps c save) : Keeps c (save ++ b) :=
  pair copy (restore hb ha k tail fresh)

theorem elect_keep (hb : Live d b) {r a e x y z : Nat}
    (hr : d ≤ r) (ha : d ≤ a) (he : d ≤ e) :
    Keeps ((r,x)::(a,y)::(e,z)::b) b :=
  unchanged hb (args:=[]) True.intro [(r,x),(a,y),(e,z)] (by simp [hr,ha,he])

theorem extend {e : Nat} (hb : Live d b) (le : d ≤ e)
    (lo : save.all (fun z => decide (d ≤ z.1)) = true)
    (hi : save.all (fun z => decide (z.1 < e)) = true)
    (keep : Keeps (save ++ b) save) : Live e (save ++ b) := by
  refine ⟨?_,pair keep (unchanged hb (args:=[]) True.intro save lo)⟩
  rw [List.all_append,hi,Bool.true_and]
  apply List.all_eq_true.mpr
  intro z hz
  exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true (List.all_eq_true.mp hb.1 z hz)) le)

def eight (D : Setup S) (t : S.Thread) (pc : Nat) (p : Nat → Product t) :=
  picked D t pc ((List.range 8).map fun j => Act.mma (p j))

/-- The predicate is shared by the eight consecutive issues. -/
theorem split (D : Setup S) (t : S.Thread) (pc : Nat) (p : Nat → Product t)
    (f : List Act) :
    let g := fun j => gate (lane t = leader D t) [Act.mma (p j)]
    eight D t pc p ++ f =
      elect t pc :: (g 0 ++ (g 1 ++ (g 2 ++ (g 3 ++ (g 4 ++ (g 5 ++ (g 6 ++ (g 7 ++ f)))))))) := by
  by_cases h : lane t = leader D t <;> simp only [eight,picked,gate,h,↓reduceIte] <;> rfl

end Lachesis.Backward.Main.Chunks
