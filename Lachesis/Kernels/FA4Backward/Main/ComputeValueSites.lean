import Kernels.FA4Backward.Main.IssuerRun

/-! # Product positions within warp 12's elected action list

Use offsets rather than membership. Repeated equal MMA opcodes
in different query turns read different data. The warmup has
three bundles, one intervening turn has six (including two
passes for dQ), and the drain has the remaining three. -/

namespace Lachesis.Backward.Main.Issuer
open Front Setup Chunks Main.Bundle

set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread} {s i q : Nat}

private theorem head_hit {a b : List Act} {k : Nat} {x : Act} (h : a[k]? = some x) :
    (a++b)[k]? = some x := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1,h]

private theorem tail_hit {a b : List Act} {k : Nat} {x : Act}
    (j : Nat) (eq : a.length+j = k) (h : b[j]? = some x) :
    (a++b)[k]? = some x := by
  rw [← eq,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,h]

private theorem dq_item (t : S.Thread) (loop q : Nat) (hi : i < 8) :
    ((List.range 8).flatMap fun k =>
      [Main.elect t (dqPc loop k),.mma (.dq t q k (if k=0 then q != 0 else true))])[1+2*i]? =
        some (.mma (.dq t q i (if i=0 then q != 0 else true))) := by
  rw [Nat.add_comm,List.flatMap_def,flatten_getElem? (n:=2)
    (fun _ h => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; rfl) (by decide : 1 < 2),
    List.getElem?_map,List.getElem?_range hi,Option.map_some,Option.bind_some]
  rfl

private theorem lane_hit {f : Nat → Act} (a : Act) (hi : i < 8) :
    (a::(List.range 8).map f)[1+i]? = some (f i) := by
  rw [Nat.add_comm,List.getElem?_cons_succ,List.getElem?_map,List.getElem?_range hi,Option.map_some]

theorem warm_sites (elect : lane t = leader D t) :
    (warm D t).length = 52 ∧
    ∀ i < 8, (warm D t)[7+i]? = some (.mma (.score t 17408 1024 0 i)) ∧
      (warm D t)[26+i]? = some (.mma (.score t 50176 115712 256 i)) ∧
      (warm D t)[42+i]? = some (.mma (.kv t 0 82944 i (i != 0))) := by
  simp only [warm,a887,a960,a1026,score,kv,eight,report,picked,gate,elect,↓reduceIte]
  refine ⟨by simp,?_⟩
  intro i hi
  refine ⟨?_,?_,?_⟩
  · iterate 9 apply head_hit
    refine tail_hit (4+i) (by simp <;> omega) ?_
    rw [show 4+i = ((1+i)+1)+1+1 by omega]
    iterate 3 rw [List.getElem?_cons_succ]
    exact lane_hit _ hi
  · iterate 4 apply head_hit
    refine tail_hit (4+i) (by simp <;> omega) ?_
    rw [show 4+i = ((1+i)+1)+1+1 by omega]
    iterate 3 rw [List.getElem?_cons_succ]
    exact lane_hit _ hi
  apply head_hit
  refine tail_hit (4+i) (by simp <;> omega) ?_
  interval_cases i <;> rfl

private theorem pass_mode (s : Nat) : (acc s != 0) = (s != 0) := by
  cases s <;> rfl

private theorem dq_steps (he : lane t = leader D t) (loop q : Nat) :
    Chunks.dq D t loop q = (List.range 8).flatMap fun i =>
      [Main.elect t (dqPc loop i),.mma (.dq t q i (if i=0 then q != 0 else true))] := by
  rw [Chunks.dq,List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i _
  rw [dqIssue,picked,gate,ite_eq_left he]

theorem turn_sites (elect : lane t = leader D t) (s : Nat) :
    (turn D t s).length = 98 ∧
    (∀ i < 8, (turn D t s)[4+i]? = some (.mma (.score t 17408 1024 0 i)) ∧
      (turn D t s)[23+i]? = some (.mma (.kv t 256 99328 i (if i=0 then s != 0 else true))) ∧
      (turn D t s)[36+i]? = some (.mma (.score t 50176 115712 256 i)) ∧
      (turn D t s)[88+i]? = some (.mma (.kv t 0 82944 i true))) ∧
    ∀ q < 2, ∀ i < 8, (turn D t s)[50+16*q+2*i]? =
      some (.mma (.dq t q i (if i=0 then q != 0 else true))) := by
  simp only [turn,a1114,a1208,a1398,a1117,a1210,a1404,a1280,aK,score,kv,eight,dq_steps elect,
    report,picked,gate,elect,↓reduceIte,pass_mode]
  refine ⟨by simp [List.length_flatMap],?_,?_⟩
  · intro i hi
    refine ⟨?_,?_,?_,?_⟩
    · iterate 9 apply head_hit
      refine tail_hit (1+i) (by simp <;> omega) ?_
      exact lane_hit _ hi
    · iterate 3 apply head_hit
      refine tail_hit (4+i) (by simp <;> omega) ?_
      rw [show 4+i = ((1+i)+1)+1+1 by omega]
      iterate 3 rw [List.getElem?_cons_succ]
      exact lane_hit _ hi
    · apply head_hit
      refine tail_hit (3+i) (by simp <;> omega) ?_
      iterate 8 apply head_hit
      refine tail_hit (1+i) (by simp <;> omega) ?_
      exact lane_hit _ hi
    · refine tail_hit (3+i) (by simp [List.length_flatMap] <;> omega) ?_
      apply head_hit
      refine tail_hit (1+i) (by simp <;> omega) ?_
      interval_cases i <;> rfl
  intro q hq i hi
  apply head_hit
  refine tail_hit (17+16*q+2*i) (by simp <;> omega) ?_
  iterate 2 apply head_hit
  interval_cases q
  · apply head_hit
    refine tail_hit (1+2*i) (by simp <;> omega) ?_
    exact dq_item t 0 0 hi
  refine tail_hit (1+2*i) (by simp [List.length_flatMap] <;> omega) ?_
  exact dq_item t 0 1 hi

theorem drain_sites (elect : lane t = leader D t) (s : Nat) :
    (∀ i < 8, (a1446 D t s)[9+i]? =
      some (.mma (.kv t 256 99328 i (if i=0 then s != 0 else true)))) ∧
    ∀ q < 2, ∀ i < 8, (a1446 D t s)[26+16*q+2*i]? =
      some (.mma (.dq t q i (if i=0 then q != 0 else true))) := by
  simp only [a1446,a1507,aK,kv,eight,dq_steps elect,report,picked,gate,elect,↓reduceIte,pass_mode]
  constructor
  · intro i hi
    iterate 11 apply head_hit
    refine tail_hit (4+i) (by simp <;> omega) ?_
    rw [show 4+i = ((1+i)+1)+1+1 by omega]
    iterate 3 rw [List.getElem?_cons_succ]
    exact lane_hit _ hi
  intro q hq i hi
  iterate 3 apply head_hit
  interval_cases q
  · apply head_hit
    refine tail_hit (1+2*i) (by simp <;> omega) ?_
    exact dq_item t 1 0 hi
  refine tail_hit (1+2*i) (by simp [List.length_flatMap] <;> omega) ?_
  exact dq_item t 1 1 hi

end Lachesis.Backward.Main.Issuer
#print axioms Lachesis.Backward.Main.Issuer.warm_sites
#print axioms Lachesis.Backward.Main.Issuer.turn_sites
#print axioms Lachesis.Backward.Main.Issuer.drain_sites
