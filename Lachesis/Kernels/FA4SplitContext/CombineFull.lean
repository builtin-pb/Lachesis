import Kernels.FA4SplitContext.CombineTail

/-! # The four-way unroll C392–555

The shared r33 is at once the second prefetch candidate and the next
group's loop counter. It is updated even in a skipped prefetch.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare

variable {L : Type} {e : Env Reg L} {n m W : Nat} {tail : List (Entry L)}
  {B : Inputs L} {c : Call} {t sh d r h visits k x y : Nat}

def quad (B : Inputs L) (visits k : Nat) :=
  body B 0 k visits ++ (body B 1 (k+1) visits ++
    (body B 2 (k+2) visits ++ body B 3 (k+3) visits))

def groups (B : Inputs L) (visits k : Nat) : Nat → List (Entry L)
  | 0 => []
  | len+1 => quad B visits k ++ groups B visits (k+4) len

def pipeline (B : Inputs L) (visits : Nat) :=
  groups B visits 0 (visits/4) ++ singles B visits (4*(visits/4)) (visits%4)

variable (code : OfText e combine.line 567 W) (V : Ready e c t sh d r h visits B)
include code V

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 9000 in
theorem group (rem : k%4 = 0) (live : k+4 ≤ 4*(visits/4)) (prior : Accum B k x y)
    (again : ∀ a b, Accum B (k+4) a b → k+4 < 4*(visits/4) →
      Walk e n 345 m (chunk c t sh r h visits (k+4) a b) tail)
    (finish : ∀ a b, Accum B (k+4) a b → k+4 = 4*(visits/4) →
      Walk e n 492 m (remainder c t sh r h visits (k+4) a b) tail) :
    Walk e (n+159) 345 m (chunk c t sh r h visits k x y) (quad B visits k ++ tail) := by
  have small := V.live.trans V.vectors.small
  have cap : k+4 ≤ 9 := by omega
  have step (j : Fin 5) (hj : j.val < 4) : visit j k < visits := by
    rw [visit,if_neg (by omega)]
    omega
  simp only [quad,List.append_assoc]
  refine begin_chunk code V.head ?_
  refine iteration (n:=n+125) (k:=k) V code 0 (step _ (by decide)) (fun _ => rem)
    (fun h => False.elim ((by decide : (0 : Fin 5).val ≠ 4) h)) prior ?_
  intro x1 y1 a1
  refine advance (n:=n+119) code 0 (by decide) cap V.head ?_
  refine iteration (n:=n+86) (k:=k) V code 1 (step _ (by decide)) (fun _ => rem)
    (fun h => False.elim ((by decide : (1 : Fin 5).val ≠ 4) h)) a1 ?_
  intro x2 y2 a2
  refine advance (n:=n+80) code 1 (by decide) cap V.head ?_
  refine iteration (n:=n+47) (k:=k) V code 2 (step _ (by decide)) (fun _ => rem)
    (fun h => False.elim ((by decide : (2 : Fin 5).val ≠ 4) h)) a2 ?_
  intro x3 y3 a3
  refine advance (n:=n+41) code 2 (by decide) cap V.head ?_
  refine iteration (n:=n+8) (k:=k) V code 3 (step _ (by decide)) (fun _ => rem)
    (fun h => False.elim ((by decide : (3 : Fin 5).val ≠ 4) h)) a3 ?_
  intro x4 y4 a4
  exact advance_chunk code live small (again x4 y4 a4) (finish x4 y4 a4)

theorem run_groups {len : Nat} (rest : k+4*len = 4*(visits/4)) (pos : 0 < len)
    (prior : Accum B k x y)
    (next : ∀ a b, Accum B (4*(visits/4)) a b →
      Walk e n 492 m (remainder c t sh r h visits (4*(visits/4)) a b) tail) :
    Walk e (n+159*len) 345 m (chunk c t sh r h visits k x y)
      (groups B visits k len ++ tail) := by
  induction len generalizing k x y with
  | zero => omega
  | succ len ih =>
    rw [groups,List.append_assoc]
    refine Go.mono (n:=n+159*len+159) ?_ (by omega)
    refine group code V (by omega) (by omega) prior ?_ ?_
    · intro a b acc repeat_
      exact ih (k:=k+4) (by omega) (by omega) acc
    · intro a b acc stop
      have zero : len = 0 := by omega
      subst len
      rw [stop] at acc ⊢
      exact next a b acc

set_option maxHeartbeats 1400000 in
theorem run_pipeline (pos : 0 < visits)
    (next : ∀ a b, Accum B visits a b → Walk e n 551 m (converting c t r h a b) tail) :
    Walk e (n+492) 330 m ((312,visits)::(311,visits-1)::working c t sh r h)
      (pipeline B visits ++ tail) := by
  have small := V.live.trans V.vectors.small
  have masks := unroll small pos
  have init : Accum B 0 0 0 := ⟨rfl,rfl⟩
  refine Go.alu (ns:=[visits,3]) code rfl rfl rfl rfl rfl masks.2.1 ?_
  refine Go.alu (ns:=[0]) (w:=0) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (ns:=[0,0]) (w:=0) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (ns:=[visits-1,3]) (w:=ind (visits < 4)) code rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_ltu]
    unfold ind
    split <;> split <;> omega
  iterate 4 refine Go.alu (ns:=[0]) (w:=0) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.bra (w:=ind (visits < 4)) code rfl rfl rfl ?_ ?_
  · intro bypass
    rw [ind_ne] at bypass
    rw [pipeline,Nat.div_eq_of_lt bypass,groups,List.nil_append,Nat.mul_zero]
    refine Go.mono (Go.sel ?_ (run_remainder code V (k:=0) (by omega) pos init next)) (by omega)
    repeat' first | exact trivial | refine ⟨rfl,?_⟩
  · intro full
    rw [ind_eq] at full
    refine Go.alu (ns:=[0]) (w:=0) code rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (ns:=[0,0]) (w:=0) code rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (ns:=[visits,0xfffffffc]) code rfl rfl rfl rfl rfl masks.1 ?_
    iterate 3 refine Go.alu (ns:=[0]) (w:=0) code rfl rfl rfl rfl rfl rfl ?_
    rw [pipeline,List.append_assoc]
    refine Go.mono (n:=n+159+159*(visits/4)) ?_ (by omega)
    refine Go.sel (b':=chunk c t sh r h visits 0 0 0) ?_ ?_
    · repeat' first | exact trivial | refine ⟨rfl,?_⟩
    refine run_groups (n:=n+159) code V (by omega) (by omega) init ?_
    intro a b acc
    exact maybe_remainder code V rfl acc next

end Lachesis.FA4SplitContext.Combine
