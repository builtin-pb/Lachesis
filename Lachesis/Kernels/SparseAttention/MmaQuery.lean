import Kernels.SparseAttention.MmaRegs
import Kernels.SparseAttention.BoxQ
import Kernels.SparseAttention.GatherAddress

/-! # Staging Q and copying it into columns 256 to 399, PCs 2486–2597 -/

namespace Lachesis.SparseAttention
open Front Flow SparseAttention.Mma

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000


namespace Tree

def queryCopy (c s p : Nat) (q : Tree) : Tree :=
  arrive c 229408 p 0 8192 <| wait c 229408 (p+1) <| fence (.thread .release .cta) <|
  fence .tcAfter <| cp c s 0 <| cp c s 1 <| commit c 229424 p <|
  arrive c 229400 p 0 65536 <| wait c 229400 (p+1) <| fence (.thread .release .cta) <|
  fence .tcAfter <| (List.range 16).foldr (fun l => cp c s (2+l)) (commit c 229416 p q)

def queryStage (k : KLaunch) (c r s p : Nat) (q : Tree) : Tree :=
  qLoad k c r s true 0 p <| qLoad k c r s true 1 p <|
    (List.range 8).foldr (fun l => qLoad k c r s false l p) (queryCopy c s p q)

end Tree

def Mma.loopRegs (k : KLaunch) (p i j N : Nat) : Regs :=
  (2735,i)::(2756,j)::(2746,N)::(2779,p%2)::(2736,p%2)::base k

namespace Walk
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m s p i j N e : Nat} {q : Tree}

private theorem parity (p : Nat) :
    AluOp.apply .selp [1,0,AluOp.apply (.setp .ne 32 false) [p%2,0]] = p%2 := by
  rcases Nat.mod_two_eq_zero_or_one p with a|a <;> rw [a] <;> rfl

theorem queryStage (h : Setup k d) {r I : Nat} (hr : r < rows k) (hs : s < 3)
    (cont : Walk (env k d t) n 2598 m (loopRegs k p I 0 (tiles k r)) q) :
    Walk (env k d t) (n+112) 2486 m
      ((2752,s)::(2747,AluOp.apply (.setp .ne 32 false) [p%2,0])::(2746,tiles k r)::row k r p I)
      (Tree.queryStage k t.1 r s p q) := by
  have T := h.ofText t
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine policy h rfl rfl rfl rfl ?_
  refine qLoad h rfl rfl hr hs (by decide) (by rcases stages hs with rfl|rfl|rfl <;> rfl) rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine policy h rfl rfl rfl rfl ?_
  refine qLoad h rfl rfl hr hs (by decide) (by rcases stages hs with rfl|rfl|rfl <;> rfl) rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := adr (65536*s+8192*0)) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine policy h rfl rfl rfl rfl ?_
  refine qLoad h rfl rfl hr hs (by decide) (by rcases stages hs with rfl|rfl|rfl <;> rfl) rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := adr (65536*s+8192*1)) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine policy h rfl rfl rfl rfl ?_
  refine qLoad h rfl rfl hr hs (by decide) (by rcases stages hs with rfl|rfl|rfl <;> rfl) rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := adr (65536*s+8192*2)) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine policy h rfl rfl rfl rfl ?_
  refine qLoad h rfl rfl hr hs (by decide) (by rcases stages hs with rfl|rfl|rfl <;> rfl) rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := adr (65536*s+8192*3)) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine policy h rfl rfl rfl rfl ?_
  refine qLoad h rfl rfl hr hs (by decide) (by rcases stages hs with rfl|rfl|rfl <;> rfl) rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := adr (65536*s+8192*4)) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine policy h rfl rfl rfl rfl ?_
  refine qLoad h rfl rfl hr hs (by decide) (by rcases stages hs with rfl|rfl|rfl <;> rfl) rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := adr (65536*s+8192*5)) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine policy h rfl rfl rfl rfl ?_
  refine qLoad h rfl rfl hr hs (by decide) (by rcases stages hs with rfl|rfl|rfl <;> rfl) rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := adr (65536*s+8192*6)) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine policy h rfl rfl rfl rfl ?_
  refine qLoad h rfl rfl hr hs (by decide) (by rcases stages hs with rfl|rfl|rfl <;> rfl) rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := adr (65536*s+8192*7)) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine policy h rfl rfl rfl rfl ?_
  refine qLoad h rfl rfl hr hs (by decide) (by rcases stages hs with rfl|rfl|rfl <;> rfl) rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine arrive h rfl rfl (.inl rfl) rfl rfl rfl (by decide) fun _ => ?_
  refine Go.alu T rfl rfl rfl rfl rfl (parity p) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine wait h rfl rfl rfl rfl rfl (by decide) (response_phase p) ?_
  refine fence h rfl rfl ?_
  refine fence h rfl rfl ?_
  refine cp h rfl rfl hs (by decide) rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine cp h rfl rfl hs (by decide) rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine commit h rfl rfl rfl (by decide) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine arrive h rfl rfl (.inl rfl) rfl rfl rfl (by decide) fun _ => ?_
  refine wait h rfl rfl rfl rfl rfl (by decide) (response_phase p) ?_
  refine fence h rfl rfl ?_
  refine fence h rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.kWord s 2) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine cp h rfl rfl hs (by decide) rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.kWord s 3) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine cp h rfl rfl hs (by decide) rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.kWord s 4) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine cp h rfl rfl hs (by decide) rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.kWord s 5) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine cp h rfl rfl hs (by decide) rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.kWord s 6) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine cp h rfl rfl hs (by decide) rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.kWord s 7) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine cp h rfl rfl hs (by decide) rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.kWord s 8) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine cp h rfl rfl hs (by decide) rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.kWord s 9) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine cp h rfl rfl hs (by decide) rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.kWord s 10) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine cp h rfl rfl hs (by decide) rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.kWord s 11) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine cp h rfl rfl hs (by decide) rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.kWord s 12) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine cp h rfl rfl hs (by decide) rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.kWord s 13) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine cp h rfl rfl hs (by decide) rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.kWord s 14) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine cp h rfl rfl hs (by decide) rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.kWord s 15) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine cp h rfl rfl hs (by decide) rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.kWord s 16) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine cp h rfl rfl hs (by decide) rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.kWord s 17) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine cp h rfl rfl hs (by decide) rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine commit h rfl rfl rfl (by decide) ?_
  exact Go.sel (b' := loopRegs k p I 0 (tiles k r)) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ cont

end Walk
end Lachesis.SparseAttention
