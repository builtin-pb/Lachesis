import Kernels.FA4Backward.Main.LoadReadStatLast
import Kernels.FA4Backward.Main.ComputeValueRecorded
import Kernels.FA4Backward.Main.ComputeValueEntries

/-! # Each compute producer uses the saved statistics of its own row -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxHeartbeats 520000
set_option maxRecDepth 13000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p : Nat} {z : Feed} {b : Bool}
  {x y q f : H.E} {a : Tile.Plane} {v : Val} {r : Record}


open Compute (Producer Logged StatOrigin before iterations stage3 untilGate)

def statPos (pos : S.Thread → Nat → Nat) (p : Producer D) (j : Nat) :=
  pos p.t ((statBook D p.t).baseAt p.i+j)

theorem compute_log (path : Evidence D H pos) (hc : S.prog.Complete H.runs) :
    ∃ C : Logged D H, C.pos = statPos pos ∧ ∀ p, C.Placed p := by
  have start (p : Producer D) :
      ∃ bs, Compute.finish D p.t bs ∧
        (schedule (Main.actions D) (Main.finish D) p.t).Positions p.t 0 (H.runs p.t)
          (Main.actions D p.t) bs.reverse (pos p.t) := by
    obtain ⟨bs,done,sites⟩ := (path.emb p.active).finish (Main.complete path.runs hc p.active)
    change Main.finish D p.t bs at done
    rw [Main.finish,ite_eq_right (not_lt.mpr p.lo),ite_eq_left p.hi] at done
    exact ⟨bs,done,sites⟩
  have outset (p : Producer D) : (statBook D p.t).baseAt p.i =
      (lead D p.t).length+(before p.t).length+(iterations D p.t 0 p.i).length := by
    change (lead D p.t ++ before p.t).length+(iterations D p.t 0 p.i).length = _
    rw [List.length_append]
  have each (p : Producer D) :
      ∃ r : Compute.Transfer, r.Valid D p.t p.i ∧ ∃ m, ∀ j z,
        (r.records p.t p.i m []).reverse[j]? = some z →
        (H.runs p.t)[statPos pos p j]? = some z := by
    obtain ⟨_,done,sites⟩ := start p
    have eq : Main.actions D p.t = lead D p.t ++ Compute.program D p.t := by
      simp only [lead,Main.actions,role,ite_eq_right (not_lt.mpr p.lo),ite_eq_left p.hi,
        List.append_assoc,List.singleton_append]
    rw [eq] at sites
    obtain ⟨r,m,valid,found⟩ := Compute.finish.entries done sites p.turn
    refine ⟨r,valid,m,?_⟩
    simpa only [statPos,outset] using found
  choose R facts using each
  refine ⟨⟨R,statPos pos,fun p => (facts p).1,fun p => (facts p).2⟩,rfl,?_⟩
  intro p
  obtain ⟨_,_,sites⟩ := start p
  exact ⟨_,_,sites,fun j => congrArg (fun n => pos p.t (n+j)) (outset p)⟩

theorem log_window (p : Producer D) :
    let n := 5+(Compute.a1769 D p.t p.i).length+(13*p.g+p.j/4)
    let i := (statBook D p.t).baseAt p.i+n
    Feed.log.pollAt false D p.t p.i < i ∧ i+1 < stage3 D p.t p.i (statGate .log) := by
  intro n i
  have hg := p.half
  have hj := p.col
  change (statBook D p.t).baseAt p.i + 0 < i ∧ i+1 <
    (statBook D p.t).baseAt p.i+(Compute.toGate D p.t p.i).length
  simp only [i,n,Compute.toGate,Compute.beforeFlush,Compute.a1723,Compute.a1735,
    Compute.probActs,Compute.Stats.actions,List.length_map,List.length_range,
    List.length_append,List.length_cons,List.length_nil,↓reduceIte]
  omega

theorem dot_window (p : Producer D) :
    let n := Compute.Transfer.dStart D p.t p.i p.g+((if p.g=0 then 5 else 3)+p.j/4)
    let i := (statBook D p.t).baseAt p.i+n
    Feed.dot.pollAt false D p.t p.i < i ∧ i+1 < stage3 D p.t p.i (statGate .dot) := by
  intro n i
  have hj := p.col
  change (statBook D p.t).baseAt p.i+(Compute.probabilities D p.t p.i).length < i ∧ i+1 <
    (statBook D p.t).baseAt p.i+(untilGate D p.t p.i 4).length
  simp only [i,n,untilGate,Compute.Transfer.dStart,Compute.returned,Compute.a2697,Compute.lowActs,Compute.highActs,
    Compute.a2392,Compute.a2544,Compute.Stats.actions,List.length_map,List.length_range,
    List.length_append,List.length_cons,List.length_nil]
  split_ifs <;> omega

theorem prepared (traffic : Traffic D H pos) (path : Evidence D H pos)
    (hc : S.prog.Complete H.runs)
    (cf : Confined D.c D.A.ℓ H.X) (origin : StatOrigin D H) :
    ∃ C : Logged D H, C.pos = statPos pos ∧ ∀ p, C.Placed p ∧ C.Prepared p := by
  obtain ⟨C,positions,placed⟩ := compute_log path hc
  refine ⟨C,positions,fun p => ⟨placed p,?_⟩⟩
  obtain ⟨m,seen⟩ := C.present p
  rw [positions] at seen
  have bound := p.column_lt
  constructor
  · obtain ⟨x,v,read,take⟩ := p.lse_event (C.valid p) path.runs seen
    obtain ⟨left,right⟩ := log_window p
    have lo : statBase .log ≤ 214016+4*p.column := by
      change 214016 ≤ _; omega
    have hi : 214016+4*p.column+4 ≤ statBase .log+512 := by
      change _ ≤ 214016+512; omega
    have visit : StatUse D H pos p.t .log p.i x :=
      ⟨p.active,⟨p.lo,p.hi⟩,p.turn,.inl rfl,_,4,_,v,left,right,by decide,lo,hi,read⟩
    exact stat_value p visit traffic path hc cf origin read lo hi take
  obtain ⟨x,v,read,take⟩ := p.dot_event (C.valid p) path.runs seen
  obtain ⟨left,right⟩ := dot_window p
  have lo : statBase .dot ≤ 214528+8*(p.column/2) := by
    change 214528 ≤ _; omega
  have hi : 214528+8*(p.column/2)+8 ≤ statBase .dot+512 := by
    change _ ≤ 214528+512; omega
  have visit : StatUse D H pos p.t .dot p.i x :=
    ⟨p.active,⟨p.lo,p.hi⟩,p.turn,.inr rfl,_,8,_,v,left,right,by decide,lo,hi,read⟩
  exact stat_value p visit traffic path hc cf origin read lo hi take

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.prepared
