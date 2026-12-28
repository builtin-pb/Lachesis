import Kernels.FA4Backward.Main.ComputeValueFeed

/-! # The issuing events for P and dS

Use the position map of the completed transfer. One tensor store
serves two columns. Each column also has a dS spill, either into
the dQ operand or into the source of the exchange. Retain both
the event name and the bits selected for this column. -/

namespace Lachesis.Backward.Main.Compute.Producer
open Front Setup Script
open FA4Causal (spot)
open FA4Causal.V (halfOf)

set_option maxHeartbeats 1400000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {H : History S} {r : Transfer}
  {pos : Nat → Nat} {m d : Nat}

def tensorSite (p : Producer D) (d : Nat) :=
  if d=0 then 5+(a1769 D p.t p.i).length+(if p.g=0 then 12 else 21)
  else Transfer.dStart D p.t p.i p.g+(if p.g=0 then 13 else 11)

private theorem tensor_record (p : Producer D) (h : r.Valid D p.t p.i)
    (m : Nat) (hd : d < 2) :
    let ws := if d=0 then r.pWords p.g else r.dWords p.g
    ∃ w pc u, (r.records p.t p.i m []).reverse[p.tensorSite d]? =
      some (Reduce.tcWrite p.t w pc (writeCol p.t d p.g) u ((List.range 16).map ws)) := by
  rcases (show d=0 ∨ d=1 by omega) with rfl|rfl
  · obtain ⟨_,pc,u,hit⟩ := h.publish m p.half
    exact ⟨_,pc,u,hit⟩
  obtain ⟨_,_,pc,hit⟩ := h.differentiate m p.half
  exact ⟨_,pc,_,hit⟩

theorem tensor_event (p : Producer D) (h : r.Valid D p.t p.i)
    (all : S.prog.Executes H.runs H.X)
    (present : ∀ j z, (r.records p.t p.i m []).reverse[j]? = some z →
      (H.runs p.t)[pos j]? = some z) (hd : d < 2) :
    let ws := if d=0 then r.pWords p.g else r.dWords p.g
    let l : Place := (some 1,.cell (block p.t) (tid p.t%128) (256*d+p.column/2))
    ∃ o w y, H.X.ev o = .own p.t (p.t,pos (p.tensorSite d)) 0 (.issue .tcSt) ∧
      H.X.ev w = .unit o ⟨[l],.write .weak y⟩ ∧
      bits y (16*(p.column%2)) 16 = halfOf ws p.j := by
  intro ws l
  obtain ⟨n,pc,u,hit⟩ := p.tensor_record h m hd
  have atRun := present _ _ hit
  have issue : ownAt H.runs p.t (pos (p.tensorSite d)) 0 0 = some (.issue .tcSt) := by
    rw [ownAt,atRun]; rfl
  have col := p.col
  have part := tensor_word p.t n pc (writeCol p.t d p.g) u ws (k:=p.j/2) (by omega)
  obtain ⟨w,o,⟨fp,op⟩,ev,iss,_,eq⟩ := all.unit_event atRun part issue
  cases op <;> simp [Op.mapR] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  rw [show writeCol p.t d p.g+p.j/2 = 256*d+p.column/2 by unfold writeCol column; omega] at ev
  refine ⟨o,w,_,iss,ev,?_⟩
  rw [p.parity]
  exact stored_half ws p.j

def spillSite (p : Producer D) :=
  (if p.g = block p.t%2 then (probabilities D p.t p.i).length+(lowActs p.t p.i).length+14
   else (probabilities D p.t p.i).length+(lowActs p.t p.i).length+(highActs p.t p.i).length+
     (returned D p.t).length) + p.j/8

theorem spill_event (p : Producer D) (h : r.Valid D p.t p.i)
    (all : S.prog.Executes H.runs H.X)
    (present : ∀ j z, (r.records p.t p.i m []).reverse[j]? = some z →
      (H.runs p.t)[pos j]? = some z) :
    let base := if p.g = block p.t%2 then 181248+16384*p.g else 132096
    ∃ w a y, H.X.ev w = .own p.t (p.t,pos p.spillSite) 0
      (.acc ⟨sharedBytes (block p.t) a 4,.write .weak y⟩) ∧
      bits y (16*(p.column%2)) 16 = halfOf (r.dWords p.g) p.j ∧
      ∀ b < 2, a+2*(p.column%2)+b = base+spot (tid p.t%128) (32*Final.group p.t+p.j) b := by
  intro base
  have col := p.col
  have store : (r.records p.t p.i m []).reverse[p.spillSite]? =
      (stores p.t base (r.dWords p.g))[p.j/8]? := h.spill m p.half (by omega)
  obtain ⟨hit,addr⟩ := shared_word p.t base (r.dWords p.g) p.col
  rw [← store] at hit
  obtain ⟨w,ev⟩ := Transfer.event all present hit
  rw [p.parity]
  exact ⟨w,_,_,ev,stored_half _ _,addr⟩

end Lachesis.Backward.Main.Compute.Producer
#print axioms Lachesis.Backward.Main.Compute.Producer.tensor_event
#print axioms Lachesis.Backward.Main.Compute.Producer.spill_event
