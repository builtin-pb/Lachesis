import Kernels.FA4Backward.Main.ComputeValueCells
import Kernels.FA4Backward.Main.ComputeValueEntries
import Kernels.FA4Backward.Main.ReduceCells

/-! # Which tensor reads supply the scores and dP

The score and dP issue at different points in the transfer. The
subsequent mask and EX2 use the same query column and key row.
Each tcLd unit reads one cell, so its read-from edge suffices to
rule out an object answer. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script Exec
open private read_event from Kernels.FA4Backward.Main.ReduceCells

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {H : History S} {r : Transfer}
  {pos : Nat → Nat} {m d : Nat}

def Producer.readSite (p : Producer D) (d : Nat) :=
  if d=0 then 3+p.g else Transfer.dStart D p.t p.i p.g

private theorem register (p : Producer D) (h : r.Valid D p.t p.i) (m : Nat) (hd : d < 2) :
    ∃ pc n u v, (r.records p.t p.i m []).reverse[p.readSite d]? =
        some (Reduce.tcRead p.t n pc (readCol p.t d p.g) u) ∧
      (if d=0 then r.score p.g p.j else r.gv p.g p.j) = Reduce.word u v p.j % 2^32 := by
  rcases (show d=0 ∨ d=1 by omega) with rfl|rfl
  · obtain ⟨pc,u,v,hit,val⟩ := h.readScore m p.half
    exact ⟨pc,_,u,v,hit,val p.j p.col⟩
  obtain ⟨⟨pc,hit⟩,_⟩ := h.differentiate m p.half
  exact ⟨pc,_,_,(r.delta p.g).choice,hit,rfl⟩

theorem Producer.score_event (p : Producer D) (h : r.Valid D p.t p.i)
    (all : S.prog.Executes H.runs H.X)
    (present : ∀ j z, (r.records p.t p.i m []).reverse[j]? = some z →
      (H.runs p.t)[pos j]? = some z) (hd : d < 2) :
    let l : Place := (some 1,.cell (block p.t) (tid p.t%128) (256*d+p.column))
    ∃ o e v w,
      H.X.ev o = .own p.t (p.t,pos (p.readSite d)) 0 (.issue .tcLd) ∧
      H.X.ev e = .unit o ⟨[l],.read .weak (.feed .tmem) v⟩ ∧
      (if d=0 then r.score p.g p.j else r.gv p.g p.j) = v.loaded 4 w % 2^32 := by
  intro l
  obtain ⟨pc,n,u,v,hit,word⟩ := register p h m hd
  have atCell : (Reduce.cells p.t (readCol p.t d p.g) 32)[p.j]? = some l := by
    rw [Reduce.cells,List.getElem?_map,List.getElem?_range p.col,Option.map_some]
    try dsimp only
    rw [show 32*(warp p.t%4)+lane p.t = tid p.t%128 by unfold warp lane; omega,
      show readCol p.t d p.g + p.j = 256*d+p.column by unfold readCol Producer.column; omega]
  obtain ⟨o,e,own,unit⟩ := read_event all (present _ _ hit) atCell
  exact ⟨o,e,_,v.num p.j,own,unit,word⟩

/-- Applies also to the accumulator reads from a completed dQ, dK,
or dV matrix. No condition on the fallback or floating-point bits. -/
theorem single_cell (D : Setup S) {c j k i n : Nat} {e o w : H.E} {v : Val}
    (read : H.X.ev e = .unit o ⟨[(some 1,.cell c j k)],.read .weak (.feed .tmem) v⟩)
    (rf : H.X.rf w (some 1,.cell c j k) e)
    (atW : (H.X.fp w)[i]? = some (some 1,.cell c j k))
    (word : (H.X.wv w).part 32 i = some n) (fallback : Nat) :
    v.loaded 4 fallback % 2^32 = n := by
  let l : Place := (some 1,.cell c j k)
  have hr : H.X.Reads e := by rw [Exec.Reads,acc?,read]; rfl
  have rv : H.X.rv e = v := by rw [Exec.rv,acc?,read]; rfl
  have fr : H.X.fp e = [l] := by rw [fp_unit read]; rfl
  have width : (H.X.space l).bits = 32 := by
    rw [H.graph.space]
    simp [l,Launches.prog,D.ls,Vars.spaceOf,Space.bits]
  have ret := H.ok.wf.rv_wf _ hr
  rw [rv,fr] at ret
  rcases ret with ⟨obj,s,b,edge,eq⟩ | ⟨⟨x,rfl,_⟩,parts⟩
  · have hit := (H.ok.wf.rf_wf _ _ _ edge).2.2.2
    rw [In,fr,List.mem_singleton] at hit
    subst b
    rw [eq,H.ok.wf.rf_unique _ _ _ _ edge rf] at obj
    cases hw : H.X.wv w <;> simp [hw,Val.obj,Val.part] at obj word
  have got := (parts w l rf).2 0 i n rfl atW (by rw [width]; exact word)
  rw [width] at got
  change x % 2^32 % 2^32 = n
  rw [Nat.mod_mod]
  simpa [Val.part,bits] using got

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.Producer.score_event
#print axioms Lachesis.Backward.Main.Compute.single_cell
