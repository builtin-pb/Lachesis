import Kernels.FA4Backward.Main.ReduceTrace
import Kernels.FA4Backward.Main.PulseLabel
import Kernels.FA4Backward.Main.LoadReadBridge

/-! # Numbering dQ copies and the four rotating source addresses

Number the eight strips in each query turn consecutively. Each strip
has one vector from each lane and half, a proxy fence and barrier,
then possibly a copy, commit and wait, followed by another barrier.
-/

namespace Lachesis.Backward.Main.Reduce.Shared
open Front Setup Exec Script
open FA4Causal (sm sm_eq)
open Load (Evidence Book)

set_option maxHeartbeats 800000
set_option maxRecDepth 12000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p s b g : Nat}
  {x y q f : H.E} {a : Act} {v : Val} {r : Record}


def startAt (D : Setup S) (t : S.Thread) (n : Nat) :=
  (Load.lead D t).length + 3 + (n/8)*stride D t + leading D t + (n%8)*width D t

def before (D : Setup S) (t : S.Thread) (n : Nat) :=
  (Pulse.reduceBook D t).pre ++ (Pulse.reduceBook D t).page (n/8) ++
    (loadActs t (n/8) ++ retire D t) ++ strips D t (n/8) 0 (n%8)

def leftAt (D : Setup S) (t : S.Thread) (n : Nat) := startAt D t n+3
def rightAt (D : Setup S) (t : S.Thread) (n : Nat) := startAt D t n+(width D t-1)

theorem widths (D : Setup S) (t : S.Thread) :
    5 ≤ width D t ∧ 8 ≤ leading D t := by
  by_cases hw : warp t = 0 <;> by_cases hl : lane t = leader D t <;>
    simp [width,strip,writes4,issueActs,gate,picked,hw,hl,leading,loadActs,retire,release]

theorem elected_width (hw : warp t = 0) (el : lane t = leader D t) :
    width D t = 10 := by simp [width,strip,writes4,issueActs,gate,picked,hw,el]

theorem strip_size (D : Setup S) (t : S.Thread) (i j : Nat) :
    (strip D t i j).length = width D t := by
  by_cases hw : warp t = 0 <;> by_cases hl : lane t = leader D t <;>
    simp [width,strip,writes4,issueActs,gate,picked,hw,hl]

theorem run_size (D : Setup S) (t : S.Thread) (i : Nat) (l : List Nat) :
    (l.flatMap (strip D t i)).length = l.length * width D t := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons,List.length_append,strip_size,ih,List.length_cons,
      Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem turn_size (D : Setup S) (t : S.Thread) (i : Nat) :
    (iteration D t i).length = stride D t := by
  rw [iteration,List.length_append,strips,run_size,List.length_range']
  rfl

theorem turns_size (D : Setup S) (t : S.Thread) (l : List Nat) :
    (l.flatMap (iteration D t)).length = l.length * stride D t := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons,List.length_append,turn_size,ih,List.length_cons,
      Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem front_size (D : Setup S) (t : S.Thread) (n : Nat) :
    (before D t n).length = startAt D t n := by
  simp only [before,Pulse.reduceBook,Book.page,strips,List.length_append,turns_size,run_size,
    List.length_range',startAt,leading]
  rfl

private theorem split_turn {k i : Nat} (lt : i < k) (g : Nat → List Act) :
    ∃ tail, (List.range' 0 k).flatMap g =
      (List.range' 0 i).flatMap g ++ g i ++ tail := by
  refine ⟨(List.range' (i+1) (k-(i+1))).flatMap g,?_⟩
  conv => lhs; rw [show k = i+(k-(i+1)+1) by omega]
  rw [← List.range'_append_1,Nat.zero_add,List.range'_succ,List.flatMap_append,
    List.flatMap_cons,List.append_assoc]

theorem frame (D : Setup S) (hw : warp t < 4) (hn : n < 8*work D t) :
    ∃ tail, Main.actions D t = before D t n ++ strip D t (n/8) (n%8) ++ tail := by
  obtain ⟨tail,script⟩ := Pulse.reduce_exact D hw
  obtain ⟨rest,eq⟩ := split_turn (show n/8 < work D t by omega) (iteration D t)
  obtain ⟨rest',eq'⟩ := split_turn (show n%8 < 8 by omega) (strip D t (n/8))
  change Main.actions D t = (Pulse.reduceBook D t).pre ++
    (List.range' 0 (work D t)).flatMap (iteration D t) ++ tail at script
  rw [eq,iteration,strips,eq'] at script
  refine ⟨rest' ++ rest ++ tail,?_⟩
  simp only [script,before,Pulse.reduceBook,Book.page,strips,List.append_assoc]

theorem hit (D : Setup S) (hw : warp t < 4) (hn : n < 8*work D t)
    (atJ : (strip D t (n/8) (n%8))[j]? = some a) :
    (Main.actions D t)[startAt D t n+j]? = some a := by
  obtain ⟨_,cut⟩ := frame D hw hn
  rw [cut,← front_size D t n,List.append_assoc,List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left,List.getElem?_append_left (List.getElem?_eq_some_iff.mp atJ).1]
  exact atJ

theorem separate (D : Setup S) (t : S.Thread) (lt : n < m) :
    startAt D t n + width D t ≤ startAt D t m := by
  have since : n/8*stride D t+(n%8+1)*width D t ≤
      m/8*stride D t+m%8*width D t := by
    by_cases e : n/8=m/8
    · rw [e]; exact Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (by omega))
    have le := Nat.mul_le_mul_right (stride D t) (show n/8+1 ≤ m/8 by omega)
    have small := Nat.mul_le_mul_right (width D t) (show n%8+1 ≤ 8 by omega)
    rw [Nat.add_mul,Nat.one_mul] at le
    unfold stride at le ⊢
    omega
  rw [Nat.add_mul,Nat.one_mul] at since
  unfold startAt
  omega

theorem bounds (D : Setup S) (t : S.Thread) (n : Nat) :
    leftAt D t n < rightAt D t n ∧ rightAt D t n < startAt D t n + width D t := by
  have := (widths D t).1
  unfold leftAt rightAt
  omega

end Lachesis.Backward.Main.Reduce.Shared
#print axioms Lachesis.Backward.Main.Reduce.Shared.frame
#print axioms Lachesis.Backward.Main.Reduce.Shared.separate
