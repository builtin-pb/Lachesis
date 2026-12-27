import Kernels.GatedDelta.LoaderSeed
import Kernels.GatedDelta.WalkEdits
import Kernels.GatedDelta.LoaderPoint
import Kernels.GatedDelta.ProductFair

/-! # New ends of the tensor maps, before a task's chunks

The leader waits until the copies before this are done with the maps and
edits them. A barrier and the release of the maps publish the edits. -/

namespace Lachesis.GatedDelta
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {i pc last n m : Nat} {b : Regs} {q : Tree}

/-- Map `j` ends where task `i` does. -/
def Tree.change (d : KDecoded) (t : Thread k) (i : Nat) (j : Fin 4) (q : Tree) : Tree :=
  whenElected t (Site.changeMap j - 3)
    (changes (env k d t) (gl k (work k t.1 j) 128) (GatedDelta.fields k j (Walk.height k j (rowEnd k t.1 i))) q) q

/-- The maps `js` for task `i`, from the election at `pc` to the barrier at `last`. -/
def Tree.renew (d : KDecoded) (t : Thread k) (i : Nat) (js : List (Fin 4)) (pc last : Nat) (q : Tree) : Tree :=
  let old := barWarp t (pc+5) <| js.foldr (change d t i) <| barWarp t last <| fence (.tmapRelease none) q
  whenElected t pc (groupCommit (groupRead 0 old)) old

def Site.changeReg (j : Fin 4) : Nat := [6504,6513,6522,7380][j.val]

/-- The output warp keeps the address of its map, the loader that of its block's workspace. -/
def mapBase (k : KLaunch) (c : Nat) (j : Fin 4) := work k c (if j.val = 3 then 3 else 0)

theorem Walk.change (h : Setup k d) (j : Fin 4) (low : b.all (fun z => z.1 < Site.changeReg j) = true)
    (src : Keeps b (mapArgs k j (mapBase k t.1 j) (rowEnd k t.1 i)))
    (cont : ∀ m, Walk (env k d t) n (Site.changeMap j + mapSteps j) m b q) (m : Nat) :
    Walk (env k d t) (n + mapSteps j + 3) (Site.changeMap j - 3) m b (Tree.change d t i j q) := by
  have hb : (env k d t).bytes (.sp .global) 128 128
      (ofInt 64 (mapBase k t.1 j + (if j.val = 3 then 0 else (128 * j.val : Nat) : Int))) = some (gl k (work k t.1 j) 128) := by
    have lt := (h.work_bounds t.1.isLt j.isLt).2.1
    have := h.below .work
    rw [show (mapBase k t.1 j + (if j.val = 3 then 0 else (128 * j.val : Nat) : Int)) = (work k t.1 j : Int) by
      unfold mapBase; split
      · rename_i e; rw [e,Int.add_zero]
      · unfold work; push_cast; ring,ofInt_nat (by omega)]
    exact h.work_bytes t j.isLt
  have hv : ballot (Site.changeMap j - 3) = some (Site.changeReg j,Site.changeMap j + mapSteps j) := by
    fin_cases j <;> decide +kernel
  have top : (mapArgs k j (mapBase k t.1 j) (rowEnd k t.1 i) ++ b).all (fun z => z.1 < Site.changeReg j) = true := by
    rw [List.all_append,low,Bool.and_true]; fin_cases j <;> rfl
  refine Walk.vote h hv low (fun _ => ?_) (fun _ => Go.mono (cont _) (by omega))
  refine Loader.focused (m' := m+1) src (cont _) fun cont => ?_
  rw [show Site.changeMap j - 3 + 3 = Site.changeMap j by fin_cases j <;> rfl]
  refine Walk.editMap (h.ofText t) j hb fun extra he => ?_
  refine Loader.dropHigh extra.length (Site.changeReg j) cont top ?_ List.drop_left
  rw [List.take_left]
  have : (mapTemps j).all (fun z => Site.changeReg j ≤ z) = true := by fin_cases j <;> rfl
  rw [← he,List.all_map] at this
  exact this

theorem Walk.renew (h : Setup k d) {js : List (Fin 4)} {r : Nat} (hv : ballot pc = some (r,pc+5))
    (hp : Nat.blt (pc+5) Site.length = true) (hc : line (pc+3) = (none,.groupCommit true))
    (hg : line (pc+4) = (none,.asyncWait (.groupRead 0))) (hw : line (pc+5) = (none,.barWarp (.imm full)))
    (low : b.all (fun z => z.1 < r) = true)
    (edits : ∀ m, Walk (env k d t) n (pc+6) m b (js.foldr (Tree.change d t i) <| Tree.barWarp t last <| Tree.fence (.tmapRelease none) q)) :
    Walk (env k d t) (n+6) pc m b (Tree.renew d t i js pc last q) := by
  have lt := Nat.blt_eq.mp hp
  refine Walk.vote h (n := n+3) hv low (fun _ => ?_) (fun _ => Go.mono (barWarp h hp hw (edits _)) (by omega))
  exact groupCommit h (Nat.blt_eq.mpr (by omega)) hc (groupRead h (Nat.blt_eq.mpr (by omega)) hg (barWarp h hp hw (edits _)))

theorem Tree.Projects.change {j : Fin 4} {ops : List MbOp} (sub : Projects q ops) :
    Projects (Tree.change d t i j q) ops := by
  refine .whenElected (fun _ => ?_) fun _ => sub
  unfold changes
  induction GatedDelta.fields k j _ with
  | nil => exact sub
  | cons f fs ih => exact .silent rfl ih

theorem Tree.Fair.change (h : Setup k d) {j : Fin 4} {u : Nat} (hi : i < tasks k t.1) (hu : u = i)
    (sub : Fair t u q) : Fair t u (Tree.change d t i j q) := by
  subst hu
  refine .whenElected (by fin_cases j <;> decide +kernel) ?_ sub
  have ends : 0 < rowEnd k t.1 u ∧ rowEnd k t.1 u ≤ T k := by
    have hs := h.seq_lt t.1.isLt hi
    have := h.rows_pos hs; have := h.rows_end hs
    exact ⟨by unfold rowEnd; omega,h.start_le hs⟩
  rw [show Walk.height k j (rowEnd k t.1 u) = rowEnd k t.1 u by
    unfold Walk.height; split <;> [exact (h.clip _).2.2 ends.1 ends.2; rfl]]
  unfold changes
  suffices ∀ fs, fs ⊆ GatedDelta.fields k j (rowEnd k t.1 u) → Fair t u (fs.foldr (fun fv rest =>
      .ask (Walk.edit (env k d t) (gl k (work k t.1 j) 128) fv.1 fv.2) fun _ _ => rest) q) from this _ (List.Subset.refl _)
  intro fs hf
  induction fs with
  | nil => exact sub
  | cons f fs ih => exact .edit hi (hf (List.mem_cons_self ..)) (ih fun _ hm => hf (List.mem_cons_of_mem _ hm))

theorem Tree.Projects.renew {js : List (Fin 4)} {ops : List MbOp} (sub : Projects q ops) :
    Projects (Tree.renew d t i js pc last q) ops := by
  have old : Projects (barWarp t (pc+5) <| js.foldr (Tree.change d t i) <| barWarp t last <| fence (.tmapRelease none) q) ops := by
    refine .silent rfl ?_
    induction js with
    | nil => exact .silent rfl (.silent rfl sub)
    | cons j js ih => exact .change ih
  exact .whenElected (fun _ => .silent rfl (.silent rfl old)) fun _ => old

theorem Tree.Fair.seedMap {j : Fin 4} {u : Nat} (sub : Fair t u q) : Fair t u (Tree.seedMap t j q) := by
  have join : Fair t u (Tree.barWarp t (Site.seedMap j+15) q) :=
    .barWarp (by fin_cases j <;> decide +kernel) (by
      rw [show published (Site.seedMap j+15) = false by fin_cases j <;> rfl]; exact sub)
  have piece {o : Nat} {q : Tree} (ho : o + 32 ≤ 128) (sub : Fair t u q) : Fair t u (Tree.seedPiece t j o q) := by
    have hv : (pars[mapParam j]?).map Var.size = some 128 := by fin_cases j <;> rfl
    obtain ⟨v,hv,size⟩ := Option.map_eq_some_iff.mp hv
    exact .arg hv (by omega) (.arg hv (by omega) (.seed ho sub))
  exact .whenElected (by fin_cases j <;> decide +kernel)
    (piece (by decide) (piece (by decide) (piece (by decide) (piece (by decide) join)))) join

theorem Tree.Fair.renew (h : Setup k d) {js : List (Fin 4)} (hi : i < tasks k t.1)
    (hp : plainMeet pc = true) (hp' : plainMeet (pc+5) = true) (hl : Site.matrices last = 0) (pub : published last = true)
    (sub : Fair t (i+1) q) : Fair t i (Tree.renew d t i js pc last q) := by
  have old : Fair t i (Tree.barWarp t (pc+5) <| js.foldr (Tree.change d t i) <| Tree.barWarp t last <| Tree.fence (.tmapRelease none) q) := by
    simp only [plainMeet,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at hp'
    refine .barWarp hp'.1 ?_
    rw [hp'.2]
    induction js with
    | nil => exact .barWarp hl (by rw [pub]; exact .fence sub)
    | cons j js ih => exact .change h hi rfl ih
  exact .whenElected hp (.record (fun _ => ⟨rfl,.shared (c := 0) (by simp)⟩) (.record (fun _ => ⟨rfl,.shared (c := 0) (by simp)⟩) old)) old

end Lachesis.GatedDelta
