import Kernels.GatedDelta.LoaderPage

/-! # The four descriptor prologues -/

namespace Lachesis.GatedDelta
open Front Flow

namespace Site
def seedMap (j : Fin 4) := [5310,5326,5342,6434][j.val]
def seedReg (j : Fin 4) := [6400,6419,6438,7314][j.val]
end Site

def Tree.seedMap {k : KLaunch} (t : Thread k) (j : Fin 4) (q : Tree) : Tree :=
  let join := barWarp t (Site.seedMap j+15) q
  whenElected t (Site.seedMap j)
    (seedPiece t j 0 (seedPiece t j 32 (seedPiece t j 64 (seedPiece t j 96 join)))) join

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {m n : Nat} {b : Regs} {q : Tree}

theorem Walk.low_mono {a a' : Nat} (lo : b.all (fun z => z.1 < a) = true) (h : a ≤ a') :
    b.all (fun z => z.1 < a') = true := by
  rw [List.all_eq_true] at lo ⊢
  exact fun x hx => decide_eq_true ((of_decide_eq_true (lo x hx)).trans_le h)

private theorem quarter (h : Setup k d) (j u : Fin 4)
    (low : b.all (fun z => z.1 < Site.seedReg j) = true)
    (hp : b.lookup (mapReader j) = some (2^18*(mapParam j+1)))
    (hw : b.lookup 2303 = some (work k t.1 0))
    (cont : Walk (env k d t) n (Site.seedMap j+3+3*u.val+3) m b q) :
    Walk (env k d t) (n+3) (Site.seedMap j+3+3*u.val) m b (Tree.seedPiece t j (32*u.val) q) := by
  refine Walk.seedPiece h j (r := Site.seedReg j+3+4*u.val) ?_ ?_ ?_ ?_ ?_ (by omega) (by omega)
    (Walk.low_mono low (by omega)) hp hw cont
  · fin_cases j <;> fin_cases u <;> rfl
  · fin_cases j <;> fin_cases u <;> rfl
  · fin_cases j <;> fin_cases u <;> rfl
  · fin_cases j <;> fin_cases u <;> rfl
  · have : 2303 < Site.seedReg j := by fin_cases j <;> decide
    omega

theorem Walk.seedMap (h : Setup k d) (j : Fin 4)
    (low : b.all (fun z => z.1 < Site.seedReg j) = true)
    (hp : b.lookup (mapReader j) = some (2^18*(mapParam j+1)))
    (hw : b.lookup 2303 = some (work k t.1 0))
    (cont : Walk (env k d t) n (Site.seedMap j+16) (m+2) b q) :
    Walk (env k d t) (n+16) (Site.seedMap j) m b (Tree.seedMap t j q) := by
  have join : Walk (env k d t) (n+1) (Site.seedMap j+15) (m+1) b
      (Tree.barWarp t (Site.seedMap j+15) q) :=
    barWarp h (by fin_cases j <;> rfl) (by fin_cases j <;> rfl) cont
  unfold Tree.seedMap
  refine whenElected h (r := Site.seedReg j) (j := Site.seedMap j+15)
    (by fin_cases j <;> rfl) (by fin_cases j <;> rfl)
    (by fin_cases j <;> rfl) (by fin_cases j <;> rfl) low ?_ ?_
  · exact fun _ => quarter h j 0 low hp hw (quarter h j 1 low hp hw
      (quarter h j 2 low hp hw (quarter h j 3 low hp hw join)))
  · exact fun _ => Go.mono join (by omega)

theorem Tree.Projects.seedPiece (t : Thread k) (j : Fin 4) (o : Nat)
    {ops : List MbOp} (pr : Projects q ops) : Projects (Tree.seedPiece t j o q) ops := by
  apply silent rfl
  apply silent rfl
  exact silent rfl pr

theorem Tree.Projects.seedMap (t : Thread k) (j : Fin 4)
    {ops : List MbOp} (pr : Projects q ops) : Projects (Tree.seedMap t j q) ops := by
  unfold Tree.seedMap
  apply whenElected
  · intro _
    iterate 4 apply seedPiece
    exact silent rfl pr
  · exact fun _ => silent rfl pr

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Walk.seedMap
