import Kernels.FA4Backward.Main.ReduceAddress
import Kernels.FA4Backward.Main.Dispatch

/-! # Entering the dQ loop

The two broadcasts select warp and rank. The schedule uses the same
signed gap and ceiling quotient as the issuer and the load warp. The
loop counter is the negative of the number of remaining tiles.
-/

namespace Lachesis.Backward.Main.Reduce
open Front Setup Script Lachesis.Flow

set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

variable {S : Launches} {D : Setup S} {t : S.Thread}

def start (t : S.Thread) : List Act :=
  [.barrier t 2880 ⟨5,by decide⟩ 416 true,
   .broadcast 2886 (warp t),.broadcast 2888 (block t%2)]

def r2910 (D : Setup S) (t : S.Thread) : Regs :=
  [(2692,block t%2),(2689,warp t),(84,base t+144),(32,base t),(17,D.c.base (.accum .q)),
   (16,D.c.stride (.accum .q)),(15,D.c.plane (.accum .q)),(8,D.c.keys),(7,D.c.queries),
   (4,Load.batch D t),(3,Load.pack D t),(2,pairX D t),(0,tid t)]

private theorem lowWarp : ∀ w < 4,
    let s := AluOp.apply (.shr 32 true) [w,31]
    let n := AluOp.apply (.shr 32 false) [s,30]
    let y := AluOp.apply (.add 32) [w,n]
    let z := AluOp.apply (.and 32) [y,4294967292]
    AluOp.apply (.sub 32) [w,z] = w := by decide +kernel

theorem broadcast (h : Active D t) (hw : warp t < 4) :
    Span t 2880 2889 2 2 (Init.ready D t) (r2910 D t) 3 (start t) := by
  intro n m log f done cont
  refine barrier h rfl rfl rfl ?_
  intro u
  refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (lowWarp _ hw) ?_
  refine announce h rfl rfl rfl (by omega) ?_
  intro v
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=block t%2) rfl ?_
  refine announce h rfl rfl rfl (by omega) ?_
  intro w
  exact Go.sel (by trivial) (cont _)

def r2940 (D : Setup S) (t : S.Thread) : Regs :=
  [(2721,high D t),(2716,firstTile D t),(2707,D.c.tiles),(2706,0),(2701,D.c.tiles),
   (2692,block t%2),(2689,warp t),(84,base t+144),(32,base t),(17,D.c.base (.accum .q)),
   (0,tid t)]

theorem interval (h : Active D t) :
    Span t 2889 2919 2 2 (r2910 D t) (r2940 D t) 0 [] := by
  intro n m log f done cont
  have hp : pairX D t < D.c.pairs := (D.main_bounds t h.launch).2.1
  have hc := D.inv.sizes
  have tx := h.text
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=pairX D t) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=Load.pack D t) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=Load.batch D t) rfl ?_
  let x2731 := AluOp.apply (.shl 32) [D.c.queries, 2]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x2731) rfl ?_
  let x2732 := AluOp.apply (.shr 32 true) [D.c.queries, 31]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x2732) rfl ?_
  let x2733 := AluOp.apply (.shr 32 false) [x2732, 27]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x2733) rfl ?_
  let x2734 := AluOp.apply (.add 32) [D.c.queries, x2733]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x2734) rfl ?_
  let x2735 := AluOp.apply (.shr 32 true) [x2734, 5]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x2735) rfl ?_
  let x2736 := AluOp.apply (.shl 32) [x2735, 7]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x2736) rfl ?_
  let x2737 := AluOp.apply (.setp .ne 32 false) [x2731, x2736]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x2737) rfl ?_
  let x2738 := AluOp.apply (.setp .gt 32 true) [D.c.queries, 4294967295]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x2738) rfl ?_
  let x2739 := AluOp.apply (.and 1) [x2738, x2737]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x2739) rfl ?_
  let x2740 := AluOp.apply (.selp) [1, 0, x2739]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x2740) rfl ?_
  let x2741 := AluOp.apply (.add 32) [x2735, x2740]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x2741) rfl ?_
  let x2742 := AluOp.apply (.shl 32) [pairX D t, 8]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x2742) rfl ?_
  let x2743 := AluOp.apply (.add 32) [D.c.queries, x2742]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x2743) rfl ?_
  let x2744 := AluOp.apply (.sub 32) [x2743, D.c.keys]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x2744) rfl ?_
  let x2745 := AluOp.apply (.shl 32) [x2744, 2]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x2745) rfl ?_
  let x2746 := AluOp.apply (.shr 32 true) [x2745, 31]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x2746) rfl ?_
  let x2747 := AluOp.apply (.shr 32 false) [x2746, 25]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x2747) rfl ?_
  let x2748 := AluOp.apply (.add 32) [x2745, x2747]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x2748) rfl ?_
  let x2749 := AluOp.apply (.shr 32 true) [x2748, 7]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x2749) rfl ?_
  let x2750 := AluOp.apply (.max 32 true) [x2749, 0]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x2750) rfl ?_
  have hi := upper hc (tiles:=x2735) (rem:=x2740) (limit:=x2741) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have lo := lower hc hp (start:=x2742) (first:=x2750) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have first : x2750 = firstTile D t := lo.2.1
  have pos := h.tiles
  have ub := (Layout.widths hc).2.2.2.1
  have limit := hi.2.2.2
  have sub : AluOp.apply (.sub 32) [x2741,x2750] = work D t := by
    rw [limit,first]
    unfold work at *
    exact a_sub_nat (by omega) (by omega)
  refine Go.alu tx rfl rfl rfl rfl rfl sub ?_
  obtain ⟨hp',hb⟩ := Load.grid h
  have grid := hc.grid
  have pw : AluOp.apply (.cvt 64 32 false) [Load.pack D t] = Load.pack D t := by rw [a_cvt]; omega
  have bw : AluOp.apply (.cvt 64 32 false) [Load.batch D t] = Load.batch D t := by rw [a_cvt]; omega
  obtain ⟨a,b⟩ := high_eq h
  refine Go.alu tx rfl rfl rfl rfl rfl pw ?_
  refine Go.alu tx rfl rfl rfl rfl rfl bw ?_
  refine Go.alu tx rfl rfl rfl rfl rfl a ?_
  refine Go.alu tx rfl rfl rfl rfl rfl b ?_
  have skip : AluOp.apply (.setp .lt 32 true) [work D t,1] = 0 := by
    rw [a_lts,signed_nat (by omega),signed_nat (by decide)]
    exact ind_zero (by omega)
  refine Go.alu tx rfl rfl rfl rfl rfl skip ?_
  refine Go.past tx rfl rfl (w:=0) rfl rfl ?_
  refine Go.sel ?_ (cont log)
  have div := hi.2.1
  have rem := hi.2.2.1
  rw [div,rem,limit,first]
  trivial

def counter (D : Setup S) (t : S.Thread) (i : Nat) := 2^32-work D t+i

def frame (D : Setup S) (t : S.Thread) (i : Nat) : Regs :=
  [(2741,i%2),(2740,D.c.tiles-1),(2739,counter D t i),
   (2737,base t+227328),(2736,base t+223232),(2735,base t+219136),
   (2734,address t 96),(2733,1024+152),(2731,block t%2*8192),
   (2730,address t 64),(2727,base t+215040),(2726,base t+tid t*16),
   (2721,high D t),(2716,tile D t i),(2707,D.c.tiles),(2689,warp t),
   (84,base t+144),(17,D.c.base (.accum .q))]

private theorem mask : ∀ j < 128,
    let y := AluOp.apply (.shl 32) [j,4]
    let z := AluOp.apply (.shl 32) [j,16]
    let w := AluOp.apply (.and 32) [z,6291456]
    AluOp.apply (.and 32) [y,2032] = j*16 ∧
    AluOp.apply (.or 32) [w,64] = FA4Causal.Act.tcAdr (j/32) 64 ∧
    AluOp.apply (.or 32) [w,96] = FA4Causal.Act.tcAdr (j/32) 96 := by decide +kernel

theorem setup (h : Active D t) (hw : warp t < 4) :
    Span t 2919 2938 2 2 (r2940 D t) (frame D t 0) 0 [] := by
  intro n m log f done cont
  have ht : tid t < 128 := by unfold warp at hw; omega
  obtain ⟨row,c0,c1⟩ := mask _ ht
  have rank : AluOp.apply (.shl 32) [block t%2,13] = block t%2*8192 := by
    rw [a_shl (P:=8192) (by decide)]
    omega
  have ub := (Layout.widths D.inv.sizes).2.2.2.1
  have lb := Load.first_lt h
  have sub : AluOp.apply (.sub 32) [firstTile D t,D.c.tiles] = counter D t 0 := by
    rw [a_sub]
    unfold ofInt counter work
    omega
  have zero : AluOp.apply (.sub 32) [counter D t 0,0] = counter D t 0 := by
    rw [a_sub_nat (by omega) (by unfold counter work; omega),Nat.sub_zero]
  have pred : AluOp.apply (.add 32) [D.c.tiles,4294967295] = D.c.tiles-1 := by
    rw [a_add]; omega
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=tid t) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl row ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=tid t*16) (by omega)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=215040) (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl c0 ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl rank ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=152) (by decide)) ?_
  refine h.map_zero (p:=152) rfl rfl rfl (by decide) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl c1 ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=219136) (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=223232) (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=227328) (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl sub ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl zero ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl pred ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.sel ?_ (cont log)
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

end Lachesis.Backward.Main.Reduce
#print axioms Lachesis.Backward.Main.Reduce.setup
