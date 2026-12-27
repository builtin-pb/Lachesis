import Kernels.GatedDelta.LoaderElect
import Kernels.GatedDelta.HostMaps

/-! # A 32-byte piece of the workspace initialization

Two 16-byte parameter reads in reverse order, then a single vector
store in the original order. Each of the 16 pieces uses this body.
-/

namespace Lachesis.GatedDelta
open Front Flow

def mapReader (j : Fin 4) := [60,61,62,65][j.val]

def seedVec (k : KLaunch) (c : Nat) (j : Fin 4) (off : Nat) :=
  (List.range 4).map fun i => gl k (work k c j + off + i*8) 8

def seedWords (k : KLaunch) (j : Fin 4) (off : Nat) :=
  [(k.arg (mapParam j)).field off 8, (k.arg (mapParam j)).field (off+8) 8,
   (k.arg (mapParam j)).field (off+16) 8, (k.arg (mapParam j)).field (off+16+8) 8]

def Tree.seedPiece {k : KLaunch} (t : Thread k) (j : Fin 4) (off : Nat) (q : Tree) : Tree :=
  parameter k (mapParam j) (off+16) 8 2 <|
  parameter k (mapParam j) off 8 2 <|
  store 8 (seedVec k t.1 j off) (seedWords k j off) q

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {j : Fin 4} {m n pc : Nat}
  {b : Regs} {q : Tree} {off : Nat}

theorem Setup.seed_elems (h : Setup k d) (t : Thread k) (j : Fin 4)
    (ho : off+32 ≤ 128) (ha : off%32 = 0) :
    (env k d t).elems (.sp .global) 8 4 (work k t.1 j + off) =
      some (seedVec k t.1 j off) := by
  obtain ⟨h1,h2,h3⟩ := h.work_bounds t.1.isLt j.isLt
  have hb := h.buffer .work
  obtain ⟨_,hl,-⟩ := h.allocAt hb (a := work k t.1 j + off) (al := 8 * 4)
    (by omega) (by omega) (by decide) (by omega)
  simp only [Env.elems, h.global, hl, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind,
    Option.pure_def, Option.bind_some]
  apply mapM_all
  intro i hi
  rw [List.mem_range] at hi
  exact (h.gl_get hb (a := work k t.1 j+off+i*8) (w := 8) (by omega) (by omega)).1

theorem Setup.seed_load (h : Setup k d) (t : Thread k) (j : Fin 4)
    (ho : off+16 ≤ 128) (ha : off%16 = 0) :
    (env k d t).elems (.sp .param) 8 2 (2^18*(mapParam j+1) + off) =
      some (parVec (mapParam j) off 8 2) := by
  obtain ⟨v, hv, hs, hal⟩ :
      ∃ v, pars[mapParam j]? = some v ∧ v.size = 128 ∧ v.align = 64 := by
    fin_cases j <;> exact ⟨_,rfl,rfl,rfl⟩
  exact h.parElems t hv (by rw [hs,hal]; omega)

theorem regPush {i j n : Nat} {b : Regs} :
    ((j,n)::b).lookup i = if i = j then some n else b.lookup i := by
  rw [List.lookup_cons]
  by_cases h : i = j
  · simp [h]
  · rw [beq_eq_false_iff_ne.mpr h,ite_eq_right h]


theorem Walk.seedPiece (h : Setup k d) (j : Fin 4) {r : Nat}
    (hpc : Nat.blt (pc+2) Site.length = true)
    (hc : line pc = (none, .ld .weak (.sp .param) 8 [r,r+1] (.disp (mapReader j) 64 (off+16 : Nat))))
    (hc' : line (pc+1) = (none, .ld .weak (.sp .param) 8 [r+2,r+3] (.disp (mapReader j) 64 off)))
    (hc'' : line (pc+2) = (none, .st .weak (.sp .global) 8 (.disp 2303 64 (128*j.val + off : Nat))
      [.reg (r+2),.reg (r+3),.reg r,.reg (r+1)]))
    (hr : 2303 < r) (ho : off+32 ≤ 128) (ha : off%32 = 0)
    (low : b.all (fun z => z.1 < r) = true)
    (hp : b.lookup (mapReader j) = some (2^18*(mapParam j+1)))
    (hw : b.lookup 2303 = some (work k t.1 0))
    (cont : Walk (env k d t) n (pc+3) m b q) :
    Walk (env k d t) (n+3) pc m b (Tree.seedPiece t j off q) := by
  have hpc' := Nat.blt_eq.mp hpc
  have hl : mapReader j < 2303 := by fin_cases j <;> decide
  have hm : mapParam j < 16 := by fin_cases j <;> decide
  have addr {a i : Nat} {b : Regs} {z : Nat} (hz : b.lookup z = some a) (hai : a+i < 2^64) :
      opd 0 b (.disp z 64 i) = some (a+i) := by
    rw [opd,hz]
    change some (ofInt 64 ((a : Int) + ↑i)) = _
    rw [← Int.natCast_add,ofInt_nat hai]
  have ht : work k t.1 j + off < 2^64 := by
    have := h.work_bounds t.1.isLt j.isLt
    have := h.below .work
    omega
  have eq : work k t.1 j + off = work k t.1 0 + (128*j.val + off) := by unfold work; omega
  unfold Tree.seedPiece
  refine fixed h (Nat.blt_eq.mpr (by omega)) hc (addr hp (by omega))
    (h.seed_load t j (by omega) (by omega)) ?_
  refine fixed h (Nat.blt_eq.mpr (by omega)) hc' (a := 2^18*(mapParam j+1) + off) ?_
    (h.seed_load t j (by omega) (by omega)) ?_
  · apply addr _ (by omega)
    simp (disch := omega) [put,regPush,hp]
    split_ifs <;> first | rfl | omega
  refine store h hpc hc'' (a := work k t.1 j + off) ?_ ?_ (h.seed_elems t j ho ha) ?_
  · rw [eq]
    apply addr _ (by omega)
    simp (disch := omega) [put,regPush,hw]
    split_ifs <;> first | rfl | omega
  · simp (disch := omega) [vals,opd,put,seedWords,regPush]
  · exact select (base := b) (keep := []) 4 r cont low (by simp [put]) rfl trivial

end Lachesis.GatedDelta
