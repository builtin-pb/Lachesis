import Kernels.TopkMask.RangeVector
import Kernels.TopkMask.Instructions

/-! # A list of global loads and their dependent stores

Every visit asks for one vector of replies. The key staging path
splits most stores into four. Both output paths store one vector. -/

namespace Lachesis.TopkMask.VectorPass
open Front Flow

variable {S : Launches}
  {site : Nat → Nat}
  {writes : Nat → Told → Pick → List (Nat × StepOut (Option Nat × Loc))}
  {tail : Script (Option Nat × Loc) Nat} {t : S.Thread} {r j : Nat}

def visit (t : S.Thread) (r : Nat) (site : Nat → Nat)
    (writes : Nat → Told → Pick → List (Nat × StepOut (Option Nat × Loc))) (j : Nat)
    (tail : Script (Option Nat × Loc) Nat) : Script (Option Nat × Loc) Nat :=
  Script.ask (site j) fun m y p =>
    (Action.reads (words t r j 0) y, m,
      (writes j y p).foldr (fun a => Script.put a.1 a.2) tail)

def suffix (t : S.Thread) (r : Nat) (site : Nat → Nat)
    (writes : Nat → Told → Pick → List (Nat × StepOut (Option Nat × Loc)))
    (tail : Script (Option Nat × Loc) Nat) (j : Nat) :=
  (List.range' j (count t - j)).foldr (visit t r site writes) tail

theorem more (hj : j < count t) :
    suffix t r site writes tail j = visit t r site writes j (suffix t r site writes tail (j+1)) := by
  unfold suffix
  rw [show count t - j = count t - (j+1) + 1 by omega]
  rfl

theorem done : suffix t r site writes tail (count t) = tail := by simp [suffix]

private theorem puts (xs : List (Nat × StepOut (Option Nat × Loc)))
    (tail : Script (Option Nat × Loc) Nat) (m : Nat) (o : Replies) :
    xs.foldr (fun a => Script.put a.1 a.2) tail m o = xs ++ tail m o := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (a :: ·) ih

private theorem fold (t : S.Thread) (r : Nat) (site : Nat → Nat)
    (writes : Nat → Told → Pick → List (Nat × StepOut (Option Nat × Loc)))
    (tail : Script (Option Nat × Loc) Nat) (m n i : Nat) (o : Replies) :
    (List.range' i n).foldr (visit t r site writes) tail m o =
    (List.range n).flatMap (fun j =>
      (site (i+j), Action.reads (words t r (i+j) 0) (o j).1) ::
        writes (i+j) (o j).1 (o j).2) ++ tail m (fun j => o (j+n)) := by
  induction n generalizing i o with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.foldr_cons]
    change (_, _) :: (writes i (o 0).1 (o 0).2).foldr (fun a => Script.put a.1 a.2)
      ((List.range' (i+1) n).foldr (visit t r site writes) tail) m (fun k => o (k+1)) = _
    rw [puts, ih, List.range_succ_eq_map]
    simp only [List.flatMap_cons, List.flatMap_map, List.cons_append, List.append_assoc,
      Nat.add_zero, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1]

theorem records (t : S.Thread) (r : Nat) (site : Nat → Nat)
    (writes : Nat → Told → Pick → List (Nat × StepOut (Option Nat × Loc)))
    (tail : Script (Option Nat × Loc) Nat) (m : Nat) (o : Replies) :
    suffix t r site writes tail 0 m o =
    (List.range (count t)).flatMap (fun j =>
      (site j, Action.reads (words t r j 0) (o j).1) ::
        writes j (o j).1 (o j).2) ++ tail m (fun j => o (j + count t)) := by
  simpa only [suffix, Nat.zero_add, Nat.sub_zero] using fold t r site writes tail m (count t) 0 o

variable {n m pc x y z w : Nat} {a : Src Nat} {b : Regs} {bad : StepOut (Option Nat × Loc) → Prop}

theorem load (H : History S) (hr : r < rows S.launches[t.1].ℓ) (hj : j < count t)
    (live : Nat.blt pc Site.length = true) (hsite : site j = pc)
    (line : text.line pc = (none, .ld .weak (.sp .global) 4 [x,y,z,w] a))
    (ha : opd 0 b a = some (S.launches[t.1].ℓ.arg 0 + atByte t r j))
    (cont : ∀ u p, Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) n (pc+1) m (Action.loadRegs b [x,y,z,w].zipIdx u p)
        ((writes j u p).foldr (fun a => Script.put a.1 a.2) (suffix t r site writes tail (j+1)))) :
    Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) (n+1) pc m b (suffix t r site writes tail j) := by
  rw [more hj, visit, hsite]
  refine Action.load (H.ofText t) live line ha (elems H hr hj (by decide)).2 ?_
  intro u p
  exact ⟨some pc, _, Script.asked u p rfl, cont u p⟩

theorem store (H : History S) (hr : r < rows S.launches[t.1].ℓ) (hj : j < count t)
    {xs : List (Src Nat)} {vs : List Nat}
    (live : Nat.blt pc Site.length = true)
    (line : text.line pc = (none, .st .weak (.sp .global) 4 a xs))
    (hl : xs.length = 4) (ha : opd 0 b a = some (S.launches[t.1].ℓ.arg 1 + atByte t r j))
    (hv : vals 0 b xs = some vs)
    (cont : Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) n (pc+1) m b tail) :
    Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) (n+1) pc m b
      (Script.put pc (Action.writes .weak (words t r j 1) vs) tail) :=
  Action.store (H.ofText t) live line ha hv
    (by rw [hl]; exact (elems H hr hj (by decide)).2)
    (tag := some pc) Script.puts cont

theorem at_addr {u d : Nat} (h : b.lookup u = some d) (hd : d < 2 ^ 64) :
    opd 0 b (.disp u 64 0) = some d := by
  rw [opd, h]
  change some (ofInt 64 ((d : Int) + 0)) = some d
  rw [Int.add_zero, ofInt_nat hd]

theorem at_next {u i : Nat} (h : b.lookup u = some (S.launches[t.1].ℓ.arg i + atByte t r j))
    (hd : S.launches[t.1].ℓ.arg i + atByte t r (j+1) + 16 < 2 ^ 64) :
    opd 0 b (.disp u 64 16384) = some (S.launches[t.1].ℓ.arg i + atByte t r (j+1)) := by
  rw [opd, h, atByte_next]
  rw [atByte_next] at hd
  change some (ofInt 64 (((S.launches[t.1].ℓ.arg i + atByte t r j : Nat) : Int) + 16384)) = _
  apply congrArg some
  refine ofInt_add ?_ ?_
  · omega
  · exact lt_of_le_of_lt (Nat.le_add_right _ 16) hd

end Lachesis.TopkMask.VectorPass
#print axioms Lachesis.TopkMask.VectorPass.records
#print axioms Lachesis.TopkMask.VectorPass.load
