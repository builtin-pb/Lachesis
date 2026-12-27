import Kernels.SparseAttention.SoftMask
import Kernels.SparseAttention.SoftAdd

/-! # From the loaded halves to the 32 scores

The packed mask selects local terms at the stage of this tile.
Peer terms go out unconditionally and are added after the rendezvous. -/

namespace Lachesis.SparseAttention
open Front Flow Soft
variable {k : KLaunch} {d : KDecoded} {t : Thread k}

def Tree.exchangeScores (t : Thread k) (i : Nat) (next : (Nat → Nat) → Tree) : Tree :=
  softFetch t i fun f g =>
    maskLoad t i fun word => softStore t g <|
      softAdd t i (fun l => if word.testBit l then f l else negInf) next

def Soft.frame (t : Thread k) (r p i j x y z : Nat) : Regs :=
  (206,4096*wp t)::(208,1024)::(210,t.2.val)::(212,16*ln t)::atStage t r p i j x y z

namespace Walk
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option pp.maxSteps 150

private theorem exchangeStep (h : Setup k d) {n m i : Nat} {b : Regs} {f g : Nat → Nat}
    {next : (Nat → Nat) → Tree} (hw : wp t < 4)
    (live : ∀ x v, b.lookup x = some v → x < 139)
    (tid : b.lookup 0 = some t.2.val) (warp : b.lookup 7 = some (wp t))
    (stage : b.lookup 132 = some (adr (8*(i%3))))
    (cont : ∀ word score, Walk (env k d t) n 460 (m+2)
      (sums score ++ (exchangeRegs t word ++ blocks f g b)) (next score)) :
    Walk (env k d t) (n+256) 204 m (blocks f g b)
      (Tree.maskLoad t i fun word => Tree.softStore t g <|
        Tree.softAdd t i (fun l => if word.testBit l then f l else negInf) next) := by
  have small : ∀ x v, (blocks f g b).lookup x = some v → x < 206 := by
    have le : ∀ x v, b.lookup x = some v → x < 206 := fun x v hv => (live x v hv).trans (by decide)
    unfold blocks
    exact under rfl le
  have a : (blocks f g b).lookup 132 = some (adr (8*(i%3))) := by
    change b.lookup 132 = _; exact stage
  have w : (blocks f g b).lookup 7 = some (wp t) := by change b.lookup 7 = _; exact warp
  have u : (blocks f g b).lookup 0 = some t.2.val := by change b.lookup 0 = _; exact tid
  refine maskLoad h hw small u w a fun word => ?_
  let B := exchangeRegs t word ++ blocks f g b
  have sm : ∀ x v, B.lookup x = some v → x < 228 :=
    under rfl (fun x v hv => (small x v hv).trans (by decide))
  have S : ∀ l < 32, B.lookup (139+l) = some (f l) := by intro l hl; interval_cases l <;> rfl
  have U : ∀ l < 32, (masked word f ++ B).lookup (172+l) = some (g l) := by
    intro l hl; interval_cases l <;> rfl
  have addr : ∀ l < 8, (masked word f ++ B).lookup (221-l) =
      some (adr (exchange (peer (wp t)) (ln t) l)) := by intro l hl; interval_cases l <;> rfl
  refine maskUse h (w := word) sm S rfl ?_
  refine softStore h hw (under rfl (fun x v hv => (sm x v hv).trans (by decide))) ?_ U addr ?_
  · change (blocks f g b).lookup 7 = _; exact w
  exact softAdd h hw sm rfl rfl rfl a (cont word)

theorem exchangeScores (h : Setup k d) {n m r p i j x y z : Nat}
    {next : (Nat → Nat) → Tree} (hw : wp t < 4) (hi : i < 2^28)
    (cont : ∀ score, Walk (env k d t) n 460 (m+5)
      (sums score ++ frame t r p i j x y z) (next score)) :
    Walk (env k d t) (n+282) 174 m (loop t r p i j x y z) (Tree.exchangeScores t i next) := by
  refine softFetch h hw hi fun f g => ?_
  refine exchangeStep h hw (low rfl) rfl rfl rfl fun word score => ?_
  refine Go.sel ?_ (cont score)
  repeat' first | refine And.intro rfl ?_ | exact True.intro

end Walk
end Lachesis.SparseAttention
