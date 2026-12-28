import Kernels.FA4SplitContext.W15Sites

/-! # The common prologue has no failed action or asynchronous unit -/

namespace Lachesis.FA4SplitContext.W15
open Front Flow Prepare
open Dispatch (Record Location)

def Clean {L : Type} (x : Entry L) :=
  ∀ ⦃m r⦄, x.shape m r → x.reply r → Ev.fail ∉ r.own.flatten ∧ r.unit = []

namespace Clean
variable {L : Type} {e : Env Reg L} {pc m n w : Nat} {l : L} {v : Nat → Nat}
  {fp : List L} {c : Call} {S : Launches} {t : S.Thread}

theorem read : Clean (Prepare.read pc fp n) := by
  rintro _ _ ⟨_,rfl⟩ _
  simp

theorem twins {ys j} : Clean (Prepare.twins pc fp ys n j) := by
  rintro _ _ ⟨_,_,rfl⟩ _
  simp

theorem exchange : Clean (Prepare.exchange e pc v) := by
  intro m r shape value
  obtain ⟨_,_,_,_,rfl⟩ := exchange_done shape value
  simp [syncEvs,meetEv]

theorem barrier : Clean (Prepare.barrier e pc) := by
  intro m r shape value
  obtain ⟨_,_,_,_,rfl⟩ := barrier_done shape value
  simp [syncEvs,meetEv,barEvs]

theorem fence : Clean (Tile.initFence (L:=L) pc) := by
  rintro _ _ rfl _
  simp

theorem observe {odd} : Clean (Tile.observe pc fp odd) := by
  rintro _ _ ⟨_,_,rfl⟩ _
  simp

theorem release {tx} : Clean (Tile.release pc fp tx) := by
  rintro _ _ ⟨_,rfl⟩ _
  simp

theorem adjust : Clean (Tile.adjust e pc l) := by
  rintro _ _ ⟨s,u,hs,_,rfl|⟨rfl,fail⟩⟩ reply
  · simp [syncEvs,meetEv]
  have got := reply _ _ u.ins rfl
  have agree : Compatible pc (fun _ => 0) u.ins := fun j _ h => Option.some.inj (h.symm.trans (got j))
  rw [agree.site hs] at fail
  contradiction

theorem warp : Clean (Tile.warpSync e pc) := by
  rintro _ _ ⟨s,u,hs,_,rfl|⟨rfl,fail⟩⟩ reply
  · simp [syncEvs,meetEv]
  have got := reply _ _ u.ins rfl
  have agree : Compatible pc (fun _ => 0) u.ins := fun j _ h => Option.some.inj (h.symm.trans (got j))
  rw [agree.site hs] at fail
  contradiction

theorem start : Clean (Tile.start (L:=L)) := by
  rintro _ _ rfl _
  simp

theorem leave : Clean (Tile.leave (L:=L)) := by
  rintro _ _ rfl _
  simp

theorem prologue {x} (hx : x ∈ Tile.prologue e l w) : Clean x := by
  simp only [Tile.prologue,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact exchange | exact fence | exact barrier | exact adjust

set_option maxHeartbeats 500000 in
theorem arguments {x} (hx : x ∈ Tile.arguments c t) : Clean x := by
  simp only [Tile.arguments,List.mem_cons,List.not_mem_nil,or_false] at hx
  repeat' first
    | have eq : x = _ := hx; subst x; first | exact read | exact twins
    | rcases hx with hx|hx

theorem opening {x} (hx : x ∈ Tile.opening c t) : Clean x := by
  rw [Tile.opening,List.mem_cons,List.mem_append] at hx
  rcases hx with rfl|args|base
  · exact start
  · exact arguments args
  exact prologue base

end Clean
end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.Clean.opening
