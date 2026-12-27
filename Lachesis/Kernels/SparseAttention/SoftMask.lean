import Kernels.SparseAttention.SoftFetch
import Kernels.SparseAttention.MaskUseBits

/-! # Handing back the scores and reading the four bytes for this warp -/

namespace Lachesis.SparseAttention
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k}

namespace Soft

def key (t : Thread k) (j : Nat) := 64*j+32*(wp t/2)
def maskAt (t : Thread k) (i : Nat) := 229376 + 8*(i%3) + 4*(wp t/2)

def exchangeRegs (t : Thread k) (word : Nat) : Regs :=
  (227,word)::(206,4096*wp t)::(208,1024)::(210,t.2.val)::(212,16*ln t)::
  (List.range 8).map fun u => (221-u,adr (exchange (peer (wp t)) (ln t) u))

private theorem laneOffsets :
    ∀ x : Fin 128, AluOp.apply (.and 32) [AluOp.apply (.shl 32) [x,4],496] =
      16*(x.val%32) := by decide +kernel

end Soft
open Soft

def Tree.maskLoad (t : Thread k) (i : Nat) (next : Nat → Tree) : Tree :=
  tcWait t 220 false <| fence .tcBefore <| arrive t.1 229544 i t.2 0 <|
    .ask (read [smBytesAt t.1 (maskAt t i) 4] (fun _ _ => True)) fun u p => next (values 4 u p 0)

namespace Walk

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option pp.maxSteps 210

theorem maskLoad (h : Setup k d) {n m i : Nat} {b : Regs} {next : Nat → Tree}
    (hw : wp t < 4) (live : ∀ x v, b.lookup x = some v → x < 206)
    (tid : b.lookup 0 = some t.2.val) (warp : b.lookup 7 = some (wp t))
    (stage : b.lookup 132 = some (adr (8*(i%3))))
    (cont : ∀ word, Walk (env k d t) n 228 (m+1) (exchangeRegs t word ++ b) (next word)) :
    Walk (env k d t) (n+24) 204 m b (Tree.maskLoad t i next) := by
  have T := h.ofText t
  have lim : t.2.val < 128 := by unfold wp at hw; omega
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have hp := peer_lt hw
  have cases : wp t = 0 ∨ wp t = 1 ∨ wp t = 2 ∨ wp t = 3 := by omega
  have add (a c : Nat) (small : a+c < 2^32) : AluOp.apply (.add 32) [a,c] = a+c :=
    (a_add ..).trans (Nat.mod_eq_of_lt small)
  have dest (u : Nat) (hu : u < 8) :
      AluOp.apply (.add 32) [adr (4096*peer (wp t)) + 16*ln t,204800+512*u] =
        adr (exchange (peer (wp t)) (ln t) u) := by
    rw [a_add]; unfold exchange adr; omega
  refine Go.alu T rfl rfl (ns := [wp t,12]) (by simp [vals,opd,warp]) rfl rfl (w := 4096*wp t)
    (by rcases cases with e|e|e|e <;> rw [e] <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := 4096*peer (wp t))
    (by rcases cases with e|e|e|e <;> rw [e] <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := 1024) rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := adr (4096*peer (wp t))) (add _ _ (by omega)) ?_
  refine Go.alu T rfl rfl (ns := [t.2.val]) (by simp [vals,opd,List.lookup_cons,tid]) rfl rfl (w := t.2.val) rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := 16*ln t) (laneOffsets ⟨_,lim⟩) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (add _ _ (by unfold adr; omega)) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (dest 7 (by decide)) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (dest 6 (by decide)) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (dest 5 (by decide)) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (dest 4 (by decide)) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (dest 3 (by decide)) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (dest 2 (by decide)) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (dest 1 (by decide)) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (dest 0 (by decide)) ?_
  refine tcWait h rfl rfl ?_
  refine fence h rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine arrive h rfl rfl (.inl rfl) rfl rfl rfl (by decide) fun _ => ?_
  refine Go.alu T rfl rfl (ns := [wp t,1]) (by simp [vals,opd,List.lookup_cons,warp]) rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := 4*(wp t/2))
    (by rcases cases with e|e|e|e <;> rw [e] <;> rfl) ?_
  refine Go.alu T rfl rfl (ns := [adr (8*(i%3)),4*(wp t/2)])
    (by simp [vals,opd,List.lookup_cons,stage]) rfl rfl (add _ _ (by unfold adr; omega)) ?_
  refine load h (a := adr (maskAt t i)) rfl rfl ?_ ?_ ?_
  · change some (ofInt 32 (((adr (8*(i%3))+4*(wp t/2) : Nat) : Int)+229376)) = _
    rw [ofInt_add (b := adr (maskAt t i)) (by unfold adr maskAt; omega) (by unfold adr maskAt; omega)]
  · have hb : maskAt t i + 4 ≤ smBytes := by unfold maskAt smBytes; omega
    rw [List.length_singleton,Env.elems_one,
      h.bytesOwn t (.inl rfl) hb (by decide) (by unfold maskAt; omega) (by decide)]
    rfl
  intro u v _
  refine carry 22 (cont (values 4 u v 0)) live rfl rfl ?_
  repeat' first | refine And.intro rfl ?_ | exact True.intro

end Walk
end Lachesis.SparseAttention
