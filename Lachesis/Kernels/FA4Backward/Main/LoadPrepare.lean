import Kernels.FA4Backward.Main.LoadRegs

/-! # Enter the tensor copy sequence

Use the same interval as the relay. Compute each statistics pointer
in 64-bit arithmetic. Preserve the first query tile, its row offset,
and both K offsets. The compiler's three window masks remain in
the decoded text but no longer supply the completion addresses. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Script Lachesis.Flow

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {n m i k : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}

theorem interval (h : Active D t) : Span t 194 219 2 2
    (Init.ready D t) (r335 D t) 0 [] := by
  intro n m log f done cont
  have hp : pairX D t < D.c.pairs := (D.main_bounds t h.launch).2.1
  have hc := D.inv.sizes
  have lim := hc.grid.2
  have packWidth := (grid h).1
  have half : AluOp.apply (.shr 32 false) [pack D t,1] = pack D t/2 := by
    rw [a_shr_div (P:=2) rfl,Nat.mod_eq_of_lt (by omega : pack D t < 2^32)]
  have tx := h.text
  refine Go.alu tx rfl rfl rfl rfl rfl (rank_test t) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=pairX D t) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=pack D t) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=batch D t) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl half ?_
  let x243 := AluOp.apply (.shl 32) [D.c.queries, 2]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x243) rfl ?_
  let x244 := AluOp.apply (.shr 32 true) [D.c.queries, 31]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x244) rfl ?_
  let x245 := AluOp.apply (.shr 32 false) [x244, 27]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x245) rfl ?_
  let x246 := AluOp.apply (.add 32) [D.c.queries, x245]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x246) rfl ?_
  let x247 := AluOp.apply (.shr 32 true) [x246, 5]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x247) rfl ?_
  let x248 := AluOp.apply (.shl 32) [x247, 7]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x248) rfl ?_
  let x249 := AluOp.apply (.setp .ne 32 false) [x243, x248]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x249) rfl ?_
  let x250 := AluOp.apply (.setp .gt 32 true) [D.c.queries, 4294967295]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x250) rfl ?_
  let x251 := AluOp.apply (.and 1) [x250, x249]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x251) rfl ?_
  let x252 := AluOp.apply (.selp) [1, 0, x251]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x252) rfl ?_
  let x253 := AluOp.apply (.add 32) [x247, x252]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x253) rfl ?_
  let x254 := AluOp.apply (.shl 32) [pairX D t, 8]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x254) rfl ?_
  let x255 := AluOp.apply (.add 32) [D.c.queries, x254]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x255) rfl ?_
  let x256 := AluOp.apply (.sub 32) [x255, D.c.keys]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x256) rfl ?_
  let x257 := AluOp.apply (.shl 32) [x256, 2]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x257) rfl ?_
  let x258 := AluOp.apply (.shr 32 true) [x257, 31]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x258) rfl ?_
  let x259 := AluOp.apply (.shr 32 false) [x258, 25]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x259) rfl ?_
  let x260 := AluOp.apply (.add 32) [x257, x259]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x260) rfl ?_
  let x261 := AluOp.apply (.shr 32 true) [x260, 7]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x261) rfl ?_
  let x262 := AluOp.apply (.max 32 true) [x261, 0]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x262) rfl ?_
  have hi := upper hc (tiles:=x247) (rem:=x252) (limit:=x253) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have lo := lower hc hp (start:=x254) (first:=x262) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have first : x262 = firstTile D t := lo.2.1
  refine Go.sel ?_ (cont log)
  unfold r335
  rw [← first,← lo.1]
  have h247 := hi.2.1
  have h252 := hi.2.2.1
  have h253 := hi.2.2.2
  rw [h247,h252,h253]
  trivial

private theorem offset (h : Active D t) {x : Buffer} (hx : x = .dot ∨ x = .log₂) :
    let u := D.c.plane x * batch D t
    let v := D.c.stride x * pack D t + u
    AluOp.apply (.mulLo 64) [D.c.plane x,batch D t] = u ∧
    AluOp.apply (.madLo 64) [D.c.stride x,pack D t,u] = v ∧
    AluOp.apply (.shl 64) [v,2] = v*4 ∧
    AluOp.apply (.add 64) [D.c.base x,v*4] = origin D t x := by
  have hi := (inside h hx (first_lt h)).2.1
  unfold source origin at hi
  simp only [a_mul,a_mad,a_shl (w:=64) (k:=2) (P:=4) rfl,a_add,origin]
  omega

theorem addresses (h : Active D t) : Span t 219 233 2 2
    (r335 D t) (r349 D t) 0 [] := by
  intro n m log f done cont
  obtain ⟨hp,hb⟩ := grid h
  have g := D.inv.sizes.grid
  have pw : AluOp.apply (.cvt 64 32 false) [pack D t] = pack D t := by rw [a_cvt]; omega
  have bw : AluOp.apply (.cvt 64 32 false) [batch D t] = batch D t := by rw [a_cvt]; omega
  have row : AluOp.apply (.shl 32) [firstTile D t,5] = 32*firstTile D t := by
    have lim := (Layout.widths D.inv.sizes).2.2.2.1
    have lo := first_lt h
    rw [a_shl (P:=32) rfl]; omega
  obtain ⟨a,b,c,d⟩ := offset (x:=.log₂) h (.inr rfl)
  obtain ⟨e,f',g',j⟩ := offset (x:=.dot) h (.inl rfl)
  obtain ⟨q,v,r,_⟩ := tile_masks t
  refine Go.alu h.text rfl rfl rfl rfl rfl pw ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl bw ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl a ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl b ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl c ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl d ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl e ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl f' ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl g' ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl j ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl q ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl row ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl v ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl r ?_
  exact Go.sel (by trivial) (cont log)

theorem rank (h : Active D t) : Span t 233 241 2 2
    (r349 D t) (r357 D t) 1 [.broadcast 233 (block t%2)] := by
  intro n m log f done cont
  have hi := (Layout.widths D.inv.sizes).2.2.2.2
  have hp : pairX D t < D.c.pairs := (D.main_bounds t h.launch).2.1
  have zero : AluOp.apply (.shr 32 false) [block t%2,31] = 0 := by
    rw [a_shr_div (P:=2147483648) rfl]; omega
  have add : AluOp.apply (.add 32) [block t%2,0] = block t%2 := by rw [a_add]; omega
  have even : AluOp.apply (.and 32) [block t%2,4294967294] = 0 := by
    rcases Nat.mod_two_eq_zero_or_one (block t) with e|e <;> rw [e] <;> rfl
  have r : AluOp.apply (.sub 32) [block t%2,0] = block t%2 := by
    rw [a_sub_nat (by omega) (by omega)]; omega
  have s : AluOp.apply (.shl 32) [block t%2,7] = 128*(block t%2) := by
    rw [a_shl (P:=128) rfl]; omega
  have u : AluOp.apply (.add 32) [128*(block t%2),256*pairX D t] =
      256*pairX D t + 128*(block t%2) := by rw [a_add]; omega
  have v : AluOp.apply (.shl 32) [block t%2,6] = 64*(block t%2) := by
    rw [a_shl (P:=64) rfl]; omega
  refine announce h rfl rfl (x:=block t%2) rfl (by omega) ?_
  intro w
  refine Go.alu h.text rfl rfl rfl rfl rfl zero ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl add ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl even ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl r ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl s ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl u ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl v ?_
  exact Go.sel (by trivial) (cont _)

theorem prepare (h : Active D t) : Span t 194 241 2 2
    (Init.ready D t) (r357 D t) 1 [.broadcast 233 (block t%2)] := by
  have w310 : Span _ _ _ _ _ _ _ _ _ := interval h
  have w335 : Span _ _ _ _ _ _ _ _ _ := w310.thenDo (addresses h) (by decide) (by decide)
  intro n m log f done cont
  exact w335.thenDo (rank h) (by decide) (by decide) cont

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.prepare
