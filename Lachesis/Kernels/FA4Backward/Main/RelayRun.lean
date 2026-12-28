import Kernels.FA4Backward.Main.Relay
import Kernels.FA4Backward.Main.Prologue

/-! # Entering the relay with the query interval used by all roles -/

namespace Lachesis.Backward.Main.Relay
open Front Setup Script Lachesis.Flow

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {n m : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}

theorem prepare (h : Active D t)
    (cont : (script t done).Walk t (round 2) n 170 m (regs D t 0) f log) :
    (script t done).Walk t (round 2) (n+31) 139 m (Init.ready D t) f log := by
  have hp : pairX D t < D.c.pairs := (D.main_bounds t h.launch).2.1
  have hc := D.inv.sizes
  have tx := h.text
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=pairX D t) rfl ?_
  let x204 := AluOp.apply (.shl 32) [D.c.queries,2]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x204) rfl ?_
  let x205 := AluOp.apply (.shr 32 true) [D.c.queries,31]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x205) rfl ?_
  let x206 := AluOp.apply (.shr 32 false) [x205,27]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x206) rfl ?_
  let x207 := AluOp.apply (.add 32) [D.c.queries,x206]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x207) rfl ?_
  let x208 := AluOp.apply (.shr 32 true) [x207,5]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x208) rfl ?_
  let x209 := AluOp.apply (.shl 32) [x208,7]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x209) rfl ?_
  let x210 := AluOp.apply (.setp .ne 32 false) [x204,x209]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x210) rfl ?_
  let x211 := AluOp.apply (.setp .gt 32 true) [D.c.queries,4294967295]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x211) rfl ?_
  let x212 := AluOp.apply (.and 1) [x211,x210]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x212) rfl ?_
  let x213 := AluOp.apply (.selp) [1,0,x212]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x213) rfl ?_
  let x214 := AluOp.apply (.add 32) [x208,x213]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x214) rfl ?_
  let x215 := AluOp.apply (.shl 32) [pairX D t,8]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x215) rfl ?_
  let x216 := AluOp.apply (.add 32) [D.c.queries,x215]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x216) rfl ?_
  let x217 := AluOp.apply (.sub 32) [x216,D.c.keys]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x217) rfl ?_
  let x218 := AluOp.apply (.shl 32) [x217,2]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x218) rfl ?_
  let x219 := AluOp.apply (.shr 32 true) [x218,31]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x219) rfl ?_
  let x220 := AluOp.apply (.shr 32 false) [x219,25]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x220) rfl ?_
  let x221 := AluOp.apply (.add 32) [x218,x220]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x221) rfl ?_
  let x222 := AluOp.apply (.shr 32 true) [x221,7]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x222) rfl ?_
  let x223 := AluOp.apply (.max 32 true) [x222,0]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x223) rfl ?_
  have tile : x214 = D.c.tiles :=
    (upper hc (limit:=x214) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).2.2.2
  have first : x223 = firstTile D t :=
    (lower hc hp (first:=x223) rfl rfl rfl rfl rfl rfl rfl rfl rfl).2.1
  have pos := h.tiles
  have ub := (Layout.widths hc).2.2.2.1
  have sub : AluOp.apply (.sub 32) [x214,x223] = work D t := by
    rw [tile,first]
    unfold work at *
    exact a_sub_nat (by omega) (by omega)
  refine Go.alu tx rfl rfl rfl rfl rfl sub ?_
  have skip : AluOp.apply (.setp .lt 32 true) [work D t,1] = 0 := by
    rw [a_lts,signed_nat (by omega),signed_nat (by decide)]
    exact ind_zero (by omega)
  refine Go.alu tx rfl rfl rfl rfl rfl skip ?_
  refine Go.past tx rfl rfl (w:=0) rfl rfl ?_
  refine h.map_zero (p:=352) rfl rfl rfl (by decide) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine h.map_zero (p:=104) rfl rfl rfl (by decide) ?_
  refine h.map_rank (p:=104) (r:=1) rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=Issuer.rank t)
    (a_flip (Nat.mod_lt _ Nat.two_pos) (by decide)) ?_
  refine h.map_rank (p:=104) (r:=Issuer.rank t) rfl rfl rfl rfl
    (by unfold Issuer.rank; omega) (by decide) ?_
  exact Go.sel (by trivial) cont

def program (D : Setup S) (t : S.Thread) := actions D t 0 (work D t)

theorem walk (h : Active D t)
    (cont : ∀ j l, (script t done).Walk t (round 2) n 1610 j (Init.ready D t) f l) :
    (script t done).Walk t (round 2) (n+22*work D t+31) 139 m (Init.ready D t)
      (program D t ++ f) log := by
  refine prepare h ?_
  unfold program
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h.tiles.1.ne'
  rw [hk]
  exact loop h (by omega) cont

theorem agree (D : Setup S) {u : S.Thread} (e : SameWarp t u) :
    (program D t).filterMap point = (program D u).filterMap point := by
  unfold program actions
  rw [work_eq D e.2.1]
  induction List.range' 0 (work D u) with
  | nil => rfl
  | cons i l ih =>
    simp only [List.flatMap_cons,List.filterMap_append,ih]
    apply congrArg (· ++ List.filterMap point (List.flatMap (step D u) l))
    simp only [step,picked,gate_points,List.filterMap_cons,List.filterMap_nil,
      List.filterMap_append,work_eq D e.2.1]
    simp only [
      notifyPeer,giveBack,giveLocal,fixed,Act.poll,Act.signal,point,elect,together,ite_self]

end Lachesis.Backward.Main.Relay
#print axioms Lachesis.Backward.Main.Relay.walk
#print axioms Lachesis.Backward.Main.Relay.agree
