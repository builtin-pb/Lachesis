import Kernels.MegaMoeEightGpus.PoolD
import Kernels.MegaMoeEightGpus.OwnPlan
import Kernels.MegaMoeEightGpus.ToldB
import Kernels.MegaMoeEightGpus.Parts

/-! # The bytes that belong to a place of the ring

A place is one row's, and one warp's in one turn. For it the warp's lanes store the row's 56 scales, a word each (709, 721); one lane its weight (743) and its origin, three words (746 to 748), and copies its 7,168 bytes (757). Then a lane adds the row to its tile's word (776). -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- The bytes asked about: the origins; the ring's rows, their scales and weights. -/
def Pooled (o : Nat) : Prop := 155357952 ≤ o ∧ o < 165449472 ∨ 391748352 ≤ o ∧ o < 1493244672

/-- What lane `l` stores at line `q` for place `p` begins here, -/
def putAt (q l p : Nat) : Nat := match q with
  | 709 => 1272552192 + 4 * (983040 * l + 256 * (p / 192) + scr (p % 192))
  | 721 => 1272552192 + 4 * (983040 * (32 + l) + 256 * (p / 192) + scr (p % 192))
  | 743 => 1492753152 + 4 * p
  | 746 => 155357952 + 12 * p
  | 747 => 155357952 + 12 * p + 4
  | 748 => 155357952 + 12 * p + 8
  | _ => 391748352 + 7168 * p
/-- and is so many bytes long. -/
def putLen (q : Nat) : Nat := if q = 757 then 7168 else 4

/-- Lanes 24 to 31 store nothing at 721. -/
abbrev Lane (q l : Nat) : Prop := l < 32 ∧ (q = 721 → l < 24)
/-- **Two stores that share a byte are of one line, or of the lanes' two lines for one scale, for one place.** -/
theorem put_inj {q q' l l' p p' o : Nat} (hq : q ∈ 757 :: pullSt) (hq' : q' ∈ 757 :: pullSt) (hp : p < 122880) (hp' : p' < 122880) (hl : Lane q l) (hl' : Lane q' l') (h : putAt q l p ≤ o ∧ o < putAt q l p + putLen q) (h' : putAt q' l' p' ≤ o ∧ o < putAt q' l' p' + putLen q') :
    p = p' ∧ q = q' ∧ (q = 709 ∨ q = 721 → l = l') := by
  have s1 := scr_lt (show p % 192 < 192 from Nat.mod_lt _ (by decide))
  have s2 := scr_lt (show p' % 192 < 192 from Nat.mod_lt _ (by decide))
  have key : scr (p % 192) = scr (p' % 192) → p % 192 = p' % 192 := scr_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  obtain ⟨l1, l2⟩ := hl
  obtain ⟨l3, l4⟩ := hl'
  have l2 : q ≠ 721 ∨ l < 24 := by omega
  have l4 : q' ≠ 721 ∨ l' < 24 := by omega
  simp only [pullSt, List.mem_cons, List.not_mem_nil, or_false] at hq hq'
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [putAt, putLen, reduceIte, Nat.reduceEqDiff] at h h' <;> first
    | (exfalso; omega)
    | (refine ⟨by omega, rfl, by omega⟩)
    | (have h1 : l = l' ∧ p / 192 = p' / 192 ∧ scr (p % 192) = scr (p' % 192) := by omega
       have := key h1.2.2
       exact ⟨by omega, rfl, fun _ => h1.1⟩)

namespace World
/-- Event `e` is what a store or the copy of record `i` writes, for the place that its warp has in the turn. -/
def Put (W : World k C) (e : W.E) (t : Thread k) (i : Nat) : Prop :=
  W.pc t i = 757 ∧ (∃ (e0 : W.E) (y : Ev Loc) (b : Access Loc W.E .unit), W.H.ev e0 = .own t (t, i) 0 y ∧ W.H.ev e = .unit e0 b) ∨
    W.pc t i ∈ pullSt ∧ ∃ x : Nat, W.H.ev e = .own t (t, i) 0 (.acc ⟨MegaMoeEightGpus.bytesOf k k.r (putAt (W.pc t i) (ln t) (W.place t i)) 4, .write .weak x⟩) ∧ (W.runs t)[i]? = some ⟨[[.acc ⟨MegaMoeEightGpus.bytesOf k k.r (putAt (W.pc t i) (ln t) (W.place t i)) 4, .write .weak x⟩]], []⟩
/-- Byte `o` is one that record `i` of thread `t` stores for its place. -/
def Spot (W : World k C) (t : Thread k) (i o : Nat) : Prop := W.pc t i ∈ 757 :: pullSt ∧ Lane (W.pc t i) (ln t) ∧ putAt (W.pc t i) (ln t) (W.place t i) ≤ o ∧ o < putAt (W.pc t i) (ln t) (W.place t i) + putLen (W.pc t i)
/-- The add of the row at place `p`. -/
def AddOf (W : World k C) (p : Nat) (u : Thread k) (i : Nat) (a : W.E) : Prop := W.pc u i = 776 ∧ W.place u i = p ∧ ∃ y : Access Loc Empty .thread, W.H.ev a = .own u (u, i) 0 (.acc y)
end World
end Lachesis.MegaMoeEightGpus
