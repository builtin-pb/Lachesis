import Kernels.FA4Backward.Main.LoadReadVisit
import Kernels.FA4Backward.Main.ComputeValueTimes
import Kernels.FA4Backward.Main.ComputeValueAlign

/-! # A spill's time selects its half of K or V

A store need not itself be a warp meeting. On two complete placements
of a thread, the barrier after the first burst has the same ordinal
and instruction. Its position separates the two sets of stores.
-/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxHeartbeats 520000
set_option maxRecDepth 13000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p : Nat} {z : Feed} {b : Bool}
  {x y q f : H.E} {a : Tile.Plane} {v : Val} {r : Record}


open Final (leftAt rightAt stageRound headAt issueAt)

variable {d d' : Grad} {s s' : Nat}

open Script

theorem strip_test (D : Setup S) (t : S.Thread) (hd : d ≠ .q) (hs : s < 2) (hk : k < 8) :
    spillAt D t d s k < leftAt D t d 0 + 1 ↔ s = 0 := by
  have eq : spillAt D t d s k = headAt D t d s+(k+2) := by
    simp only [spillAt,headAt,Nat.add_assoc]
  rw [eq]
  rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
  · unfold leftAt; omega
  rw [← Final.before_next D t hd]
  unfold rightAt
  omega

theorem Spill.timed {g : Nat → Nat} {log : List Record}
    (w : Spill D H pos t d s k x) (path : Evidence D H pos) (hc : S.prog.Complete H.runs)
    (trace : (schedule (Main.actions D) (finish D) t).Positions t 0 (H.runs t)
      (Main.actions D t) log g)
    (hs : s' < 2) (hj : j < 8) (eq : pos t (spillAt D t d s k) = g (spillAt D t d s' j)) :
    s = s' := by
  obtain ⟨_,_,first⟩ := (path.emb w.active).finish (Main.complete path.runs hc w.active)
  obtain ⟨pc,gate⟩ := (Final.left_gate D w.role w.grad (by decide : 0 < 2)).tag.2
  have barrier := w.active.align_point first trace gate rfl
  have same : s=0 ↔ s'=0 := by
    calc
      s = 0 ↔ spillAt D t d s k < leftAt D t d 0+1 :=
        (strip_test D t w.grad w.strip w.vector).symm
      _ ↔ pos t (spillAt D t d s k) < pos t (leftAt D t d 0+1) := first.mono.lt_iff_lt.symm
      _ ↔ g (spillAt D t d s' j) < g (leftAt D t d 0+1) := by rw [eq,barrier]
      _ ↔ spillAt D t d s' j < leftAt D t d 0+1 := trace.mono.lt_iff_lt
      _ ↔ s' = 0 := strip_test D t w.grad hs hj
  have := w.strip
  omega

theorem store_seen {cell : Cell} {l i n val : Nat}
    (path : Evidence D H pos) (traffic : Traffic D H pos) (hc : S.prog.Complete H.runs)
    (grad : cell.x ≠ .q) (hs : s < 2) (hj : j < 4096)
    (piece : cell.e%64/32 = s) (word : Strips.keyWord cell = j)
    (times : Reduction.Times D H u cell l i n)
    (ev : H.X.ev x = .own u (u,n) 0 (.acc ⟨sharedBytes (block t)
      (Final.src t cell.x+4*j) 4,.write .weak val⟩)) :
    ∃ k, Spill D H pos u cell.x s k x := by
  have base : Bay t cell.x (block t) (Final.src t cell.x+4*j) :=
    ⟨rfl,grad,by omega,by omega⟩
  have here : H.X.In x (some 1,sm (block t) (Final.src t cell.x+4*j)) := by
    rw [In,(fp_own ev).trans (Reduction.shared_map S _ _ 4)]
    exact mem_sharedBytes.mpr ⟨0,by decide,rfl⟩
  have wr : H.X.Writes x := by rw [Writes,acc?,ev]; rfl
  rcases traffic.writers path.runs base.region wr here (not_init_own ev) with
    ⟨_,_,_,_,w⟩|⟨a,d,h,k,w⟩
  · obtain ⟨_,_,_,_,part⟩ := w.event
    rw [issueOf,ev] at part
    cases part
  have same := ((w.bay here).1.equal base).2.1
  subst d
  obtain ⟨_,_,_,spill⟩ := w.event
  have id := (Event.own.inj (spill.symm.trans ev))
  obtain rfl := id.1
  obtain ⟨_,g,trace,atTime⟩ := times
  simp only [ite_eq_right grad] at atTime
  have ord := atTime.2.2.2
  rw [piece,word,Nat.add_assoc] at ord
  have eq := w.timed (j:=j/512) path hc trace hs (by omega)
    (((Prod.mk.inj id.2.1).2).trans ord)
  subst h
  exact ⟨k,w⟩

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.store_seen
