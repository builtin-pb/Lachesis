import Kernels.FA4Backward.Main.ForwardMarks

/-! # Exact barrier sequences of both consumers

Each strip contributes two visits to 4. Each compute turn visits 3
five times, independently of the optional dS release. The eight spill
synchronizations use only the barrier of that four-warp group. -/

namespace Lachesis.Backward.Main.Forward.Marks
open Front Setup Named Script

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {S : Launches} {t u : S.Thread} {D : Setup S} {a : Act}
  {i j pc d g n : Nat} {x : Grad} {q : Bool}

section Reduce
open Main.Reduce

private theorem four (low : warp t < 4) : Marks t [arrive4 t pc] [4] := by
  have st : Seat t 4 := ⟨by decide,Nat.zero_le _,show tid t < 128 by unfold warp at low; omega⟩
  exact sync st (by decide) nil

private theorem strip4 (low : warp t < 4) :
    Marks t (strip D t i j) [4,4] := by
  have issue : Marks t (issueActs D t i j) [] :=
    skip (cat (pick (push rfl nil)) (push rfl (push rfl (push rfl nil))))
  have head : Marks t (writes4 t j) [4] :=
    push rfl (push rfl (push rfl (four low)))
  exact cat (cat head issue) (four low)

private theorem turn4 (D : Setup S) (low : warp t < 4) (i : Nat) :
    Marks t (iteration D t i) (List.replicate 16 4) := by
  have a : Marks t (loadActs t i) [] := by
    refine push rfl (push rfl (push ?_ (push ?_ nil)))
    · exact raw (pc:=2940) (y:=address t 64) (by unfold address FA4Causal.Act.tcAdr; omega)
    exact raw (pc:=2957) (y:=address t 96) (by unfold address FA4Causal.Act.tcAdr; omega)
  have b : Marks t (retire D t) [] :=
    push rfl (push rfl (push rfl (push rfl (push rfl (pick (push rfl nil))))))
  have c : Marks t (strips D t i 0 8) (List.replicate 16 4) :=
    loop (n:=2) (x:=4) (f:=strip D t i) (fun _ => strip4 low) (List.range' 0 8)
  exact cat (cat a b) c

theorem reduce (D : Setup S) (low : warp t < 4) :
    Marks t (Main.actions D t) (List.replicate (16 * work D t) 4 ++ [4]) := by
  apply full
  rw [role,ite_eq_left low]
  have a : Marks t (start t) [] := push rfl (push rfl (push rfl nil))
  have b : Marks t (trailer t) [4] := by
    have tail : Marks t [fixed (wait 0),.barrier t 3161 5 416 false,fixed exitRecord] [] :=
      push rfl (push rfl (push rfl nil))
    have last : Marks t (arrive4 t 3159 :: [fixed (wait 0),.barrier t 3161 5 416 false,
        fixed exitRecord]) [4] := cat (four low) tail
    exact cat (skip (push rfl nil)) last
  have c := loop (n:=16) (x:=4) (turn4 D low) (List.range' 0 (work D t))
  rw [List.length_range'] at c
  exact cat (xs:=[]) a (cat c b)

end Reduce

section Final
open Main.Final

theorem stage (h : 4 ≤ warp t ∧ warp t < 12) : Seat t (bid t) := by
  have id : (bid t).val = warp t/4%2 + 1 := rfl
  unfold warp at h id
  by_cases lt : tid t < 256
  · have eq : bid t = 2 := Fin.ext (show (bid t).val = 2 by omega)
    rw [eq]
    exact ⟨by decide,show 128 ≤ tid t by omega,lt⟩
  have eq : bid t = 1 := Fin.ext (show (bid t).val = 1 by omega)
  rw [eq]
  exact ⟨by decide,show 256 ≤ tid t by omega,show tid t < 384 by omega⟩

theorem small (t : S.Thread) : 1 ≤ (bid t).val ∧ (bid t).val ≤ 2 := by
  change 1 ≤ warp t/4%2 + 1 ∧ warp t/4%2 + 1 ≤ 2
  omega

private theorem groupSize (t : S.Thread) : Named.size (bid t) = 128 := by
  have e := small t
  rcases (show bid t = 1 ∨ bid t = 2 by
    rcases (show (bid t).val = 1 ∨ (bid t).val = 2 by omega) with a|a
    · exact .inl (Fin.ext a)
    exact .inr (Fin.ext a)) with h|h <;> rw [h] <;> rfl

private theorem spill (h : 4 ≤ warp t ∧ warp t < 12) :
    Marks t (syncActs t pc) [(bid t).val] := by
  unfold syncActs
  rw [← groupSize t]
  exact push rfl (sync (stage h) ⟨(small t).1,(small t).2.trans (by decide)⟩ nil)

private theorem drain (h : 4 ≤ warp t ∧ warp t < 12) :
    Marks t (finishStrip t pc) [(bid t).val] := by
  unfold finishStrip
  rw [← groupSize t]
  exact sync (stage h) ⟨(small t).1,(small t).2.trans (by decide)⟩ (push rfl nil)

private theorem tc : Marks t (burst t pc x i) [] := by
  unfold burst
  refine push ?_ (push rfl ?_)
  · exact raw (pc:=pc) (y:=Reduce.address t (column t x i))
      (by unfold Reduce.address FA4Causal.Act.tcAdr column; split <;> omega)
  apply quiet
  intro a ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  rfl

private theorem reduceCall : Marks t (issue D t pc x i) [] := by
  dsimp only [issue]
  apply skip
  split
  · exact cat (pick (push rfl nil)) (push rfl (push rfl nil))
  exact pick (push rfl nil)

private theorem getReady : Marks t (ready t i) [] :=
  cat (push rfl (push rfl nil)) (skip (push rfl (push rfl nil)))

private theorem end8 (D : Setup S) (h : 4 ≤ warp t ∧ warp t < 12) :
    Marks t (program D t) (List.replicate 8 (bid t).val) := by
  have a : Marks t (opening D t) [] := cat (pick (push rfl nil)) getReady
  have b : Marks t (v0 D t) [(bid t).val,(bid t).val] :=
    cat (cat (spill h) reduceCall) (spill h)
  have c : Marks t (v1 D t) [(bid t).val,(bid t).val] :=
    cat (cat (spill h) reduceCall) (cat (drain h) getReady)
  have d : Marks t (k0 D t) [(bid t).val,(bid t).val] :=
    cat (cat (spill h) reduceCall) (spill h)
  have e : Marks t (k1 D t) [(bid t).val,(bid t).val] :=
    cat (cat (spill h) reduceCall) (cat (cat (drain h) (push rfl nil)) (push rfl nil))
  exact cat (cat (cat (cat (cat (cat (cat (cat (cat a tc) b) tc) c) tc) d) tc) e) (push rfl nil)

end Final

section Compute
open Main.Compute

private theorem read (t : S.Thread) (pc d g : Nat) :
    mark (.tcLoad t pc (readCol t d g)) = none :=
  col (pc:=pc) (y:=Reduce.address t (readCol t d g))
    (by unfold Reduce.address FA4Causal.Act.tcAdr readCol; omega)

private theorem write (t : S.Thread) (pc d g : Nat) :
    mark (.tcStore t pc (writeCol t d g)) = none :=
  col (pc:=pc) (y:=Reduce.address t (writeCol t d g))
    (by unfold Reduce.address FA4Causal.Act.tcAdr writeCol; omega)

private theorem stats : Marks t (Stats.actions t q g) [] := by
  apply quiet
  intro a ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  rfl

private theorem ds : Marks t (writes t g) [] := by
  apply quiet
  intro a ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  rfl

private theorem three {l : List Act} {xs : List Nat} (h : 4 ≤ warp t ∧ warp t < 12)
    (f : Marks t l xs) :
    Marks t (.barrier t pc 3 256 true :: l) (3::xs) := by
  unfold warp at h
  exact sync (b:=3) ⟨by decide,show 128 ≤ tid t by omega,show tid t < 384 by omega⟩
    (by decide) f

private theorem signal : Marks t (signalPair D t pc g) [] :=
  pick (push rfl nil)

private theorem scores (h : 4 ≤ warp t ∧ warp t < 12) :
    Marks t (probabilities D t i) [3,3] := by
  have a : Marks t (a1723 t i) [] := push rfl (push rfl (push rfl nil))
  have b : Marks t (a1735 t) [] := push (read ..) (push (read ..) nil)
  have c : Marks t (a1769 D t i) [] :=
    skip (cat (push rfl (push rfl (push rfl (push rfl (push rfl nil))))) (pick (push rfl nil)))
  have d : Marks t (probActs t) [3] :=
    cat (cat (cat stats (push rfl (push rfl (three h (push rfl (push (write ..) nil))))))
      stats) (push (write ..) nil)
  have e : Marks t (notify D t) [3] :=
    cat (cat (push rfl (push rfl (three h (push rfl (push rfl nil))))) signal) (skip (push rfl nil))
  exact cat (cat (cat (cat a b) c) d) e

private theorem turn3 (D : Setup S) (h : 4 ≤ warp t ∧ warp t < 12) (i : Nat) :
    Marks t (iteration D t i) (List.replicate 5 3) := by
  have a : Marks t (lowActs t i) [3] :=
    cat (cat (cat (push rfl (push rfl (push rfl nil)))
      (push (read ..) (push rfl (push rfl (three h (push rfl nil)))))) stats) (push (write ..) nil)
  have b : Marks t (highActs t i) [3] :=
    cat (cat (cat (cat (cat (push (read ..) (push rfl (three h nil))) stats)
      (push (write ..) nil)) (push rfl (push rfl nil))) (skip ds)) (skip ds)
  have c : Marks t (returned D t) [] := cat (push rfl (push rfl (push rfl (push rfl (push rfl nil))))) signal
  have d : Marks t (Main.Compute.send t) [3] :=
    cat (cat (three h nil) (skip (push rfl nil))) (skip (push rfl (push rfl (push rfl (push rfl nil)))))
  exact cat (cat (cat (cat (cat (scores h) a) b) c) ds) d

theorem compute (D : Setup S) (h : 4 ≤ warp t ∧ warp t < 12) :
    Marks t (Main.actions D t) (List.replicate (5 * work D t) 3 ++
      List.replicate 8 (Final.bid t).val) := by
  apply full
  rw [role,ite_eq_right (not_lt.mpr h.1),ite_eq_left h.2]
  have a : Marks t (before t) [] := push rfl (push rfl (push rfl nil))
  have b := loop (n:=5) (x:=3) (turn3 D h) (List.range' 0 (work D t))
  rw [List.length_range'] at b
  exact cat (xs:=[]) a (cat b (end8 D h))

end Compute
end Lachesis.Backward.Main.Forward.Marks
#print axioms Lachesis.Backward.Main.Forward.Marks.compute
#print axioms Lachesis.Backward.Main.Forward.Marks.reduce
