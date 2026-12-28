import Kernels.FA4Backward.Main.ReductionOrdered
import Kernels.FA4Backward.Main.LoadReadKV

/-! # A complete lane log identifies its dQ strip

Store records can repeat verbatim. Barrier 4 after any earlier
strip separates its stores from the stores of every later strip.
Use this event to compare two placements of the same lane log.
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


private theorem earlier {l h : List Record} {g g' : Nat → Nat} (ht : Active D t)
    (hw : warp t < 4) (hn : n < 8*work D t) (hj : j < 2)
    (a : (schedule (Main.actions D) (Main.finish D) t).Positions t 0 (H.runs t)
      (Main.actions D t) l g)
    (b : (schedule (Main.actions D) (Main.finish D) t).Positions t 0 (H.runs t)
      (Main.actions D t) h g')
    (eq : g (startAt D t n+j) = g' (startAt D t m+k)) : m ≤ n := by
  by_contra! lt
  obtain ⟨pc,hit⟩ := (left_gate D hw hn).tag.2
  have gate := ht.align_point a b hit rfl
  have later : leftAt D t n < startAt D t m+k :=
    lt_of_lt_of_le (lt_trans (bounds D t n).1 (bounds D t n).2)
      ((separate D t lt).trans (Nat.le_add_right _ _))
  have before := a.mono (show startAt D t n+j < leftAt D t n by unfold leftAt; omega)
  rw [eq,gate] at before
  exact (b.mono later).not_ge before.le

theorem Store.timed {l : List Record} {g : Nat → Nat} (w : Store D H pos t n j x)
    (path : Evidence D H pos) (hc : S.prog.Complete H.runs)
    (trace : (schedule (Main.actions D) (Main.finish D) t).Positions t 0 (H.runs t)
      (Main.actions D t) l g)
    (hm : m < 8*work D t) (hk : k < 2)
    (eq : pos t (startAt D t n+j) = g (startAt D t m+k)) : n = m := by
  obtain ⟨_,_,first⟩ := (path.emb w.active).finish (Main.complete path.runs hc w.active)
  exact Nat.le_antisymm (earlier (H:=H) w.active w.role hm hk trace first eq.symm)
    (earlier (H:=H) w.active w.role w.turn w.half first trace eq)

theorem turn_eq (D : Setup S) (t : S.Thread) (i : Nat) (hs : s < 8) :
    startAt D t (8*i+s) =
      (prologue D t ++ [firstAction t]).length+3+i*stride D t+leading D t+s*width D t := by
  rw [startAt,show (8*i+s)/8=i by omega,show (8*i+s)%8=s by omega]
  rfl

theorem store_seen {cell : Cell} {l d val : Nat}
    (path : Evidence D H pos) (hc : S.prog.Complete H.runs)
    (hx : cell.x = .q) (hi : i < work D t) (hs : s < 8) (hj : j < 1024)
    (iter : cell.i/32-firstQuery D.c (256*l)/32 = i)
    (piece : cell.e%64/8 = s) (word : Strips.queryWord cell = j)
    (cta : block u = block t) (times : Reduction.Times D H u cell l d b)
    (ev : H.X.ev x = .own u (u,b) 0 (.acc ⟨sharedBytes (block t)
      (source s+4*j) 4,.write .weak val⟩)) :
    ∃ k, Store D H pos u (8*i+s) k x := by
  have here : H.X.In x (some 1,sm (block t) (source s+4*j)) := by
    rw [In,(fp_own ev).trans (Reduction.shared_map S _ _ 4)]
    exact mem_sharedBytes.mpr ⟨0,by decide,rfl⟩
  have wr : H.X.Writes x := by rw [Writes,acc?,ev]; rfl
  have vis := classify path (by unfold source; omega) (not_init_own ev) here
  obtain ⟨v,m,k,w⟩ := vis.writer wr
  obtain ⟨_,_,_,spill⟩ := w.event
  have id := Event.own.inj (spill.symm.trans ev)
  have eq := id.1
  subst v
  obtain ⟨_,g,trace,time⟩ := times
  simp only [ite_eq_left hx] at time
  have ord := time.2.2
  rw [iter,piece,word,← turn_eq D u i hs] at ord
  have bound : 8*i+s < 8*work D u := by rw [work_eq D cta]; omega
  have same := w.timed (k:=j/512) path hc trace bound (by omega)
    (((Prod.mk.inj id.2.1).2).trans ord)
  subst m
  exact ⟨k,w⟩

end Lachesis.Backward.Main.Reduce.Shared
#print axioms Lachesis.Backward.Main.Reduce.Shared.store_seen
