import Kernels.SparseAttention.OutputRegs
import Kernels.SparseAttention.OutputCells

/-! # The four conditional accumulator loads -/

namespace Lachesis.SparseAttention.Walk
open Front Lachesis.Flow Output

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {b : Regs}
  {r i n m a j : Nat} {q : Tree} {live : Bool}

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option pp.maxSteps 200

private theorem oAddr (hw : wp t < 4) (hj : j < 4) :
    AluOp.apply (.add 32) [2097152*wp t,64*j] = tc t j := by
  rw [a_add,Nat.mod_eq_of_lt (by omega)]; rfl

private theorem oAt (hw : wp t < 4) (hj : j < 4) : tmemAt (tc t j) 0 0 = tc t j := by
  unfold tmemAt Output.tc; omega

private theorem oRead (h : Setup k d) (hw : wp t < 4) (hj : j < 4)
    {ds : List Nat} {src : Src Nat} {next : Told → Pick → Tree}
    (hp : Nat.blt (loadPC j) Site.length = true)
    (hc : line (loadPC j) = (none,.tcLd .s32x32b false ds src 0 0))
    (ha : opd 0 b src = some (tc t j))
    (hlen : ds.length = 64)
    (cont : ∀ u v, True → Walk (env k d t) n (loadPC j+1) (m+1)
      ((ds.zip (tcValues 64 u v)).reverse ++ b) (next u v)) :
    Walk (env k d t) (n+1) (loadPC j) m b
      (.ask (Tree.tcRead t (loadPC j) (tc t j) (cells t j) (fun _ _ => True)) next) := by
  rw [← oAt hw hj]
  refine tcLd h hp hc ha ?_ ?_
  · rw [hlen]
    exact tc_at hw (by omega)
  · simpa only [cells,List.length_map,List.length_range] using cont

private theorem dropAddress {pc x y : Nat} {ds lo hi : Regs}
    (low : ∀ x v, b.lookup x = some v → x < 1557)
    (bound : 1557 ≤ x)
    (ok : (lo ++ hi).all (fun z => z.1 < x) = true)
    (cont : Walk (env k d t) n pc m ((ds ++ lo ++ hi) ++ b) q) :
    Walk (env k d t) n pc m (ds ++ (x,y) :: ((lo ++ hi) ++ b)) q := by
  rw [List.append_assoc ds, List.append_assoc ds] at cont
  intro s hs
  refine cont s ⟨hs.pc,hs.mt,?_,trivial⟩
  intro z v hz
  apply hs.kn
  rw [List.lookup_append] at hz ⊢
  cases hd : ds.lookup z with
  | some a => simpa only [hd,Option.some_or] using hz
  | none =>
    rw [hd,Option.none_or] at hz
    have h : z < x := by
      rw [List.lookup_append] at hz
      cases a : (lo ++ hi).lookup z with
      | some w => exact Walk.low ok z w a
      | none => rw [a,Option.none_or] at hz; exact (low z v hz).trans_le bound
    rw [Option.none_or,List.lookup_cons,beq_eq_false_iff_ne.mpr (Nat.ne_of_lt h)]
    exact hz

local macro "load64" h:term:max ht:term:max hw:term:max hj:term:max
    cont:term:max low:term:max : tactic =>
  `(tactic| (
    refine Go.past $ht rfl rfl rfl rfl ?_
    refine Go.alu $ht rfl rfl rfl rfl rfl (oAddr $hw $hj) ?_
    refine oRead $h $hw $hj rfl rfl rfl rfl ?_
    intro u v _
    refine tcWait $h rfl rfl ?_
    exact dropAddress $low (by decide) rfl ($cont (fun z => (u.unit 0 z).loaded 4 (v.num z)))))

theorem oLoad (h : Setup k d) (hw : wp t < 4) (hj : j < 4)
    (low : ∀ x v, b.lookup x = some v → x < 1557)
    (cont : ∀ xs : Nat → Nat, Walk (env k d t) n (loadPC j+2)
      (m + if live then 2 else 0)
      ((vals64 j (fun z => masked live (xs z)) ++ regs t (i%3) j live a ++ base t r i) ++ b)
      (Tree.oWrite t (i%3) j (factor live a) (fun z => masked live (xs z))
        (Tree.oBarrier t j (Tree.oSend t r (i%3) j q)))) :
    Walk (env k d t) (n+4) (loadPC j-2) m
      ((dead j live ++ regs t (i%3) j live a ++ base t r i) ++ b)
      (Tree.oBatch t r (i%3) j live a q) := by
  have ht := h.ofText t
  cases live
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl|rfl|rfl|rfl <;>
      exact Go.taken ht rfl rfl rfl (show 1 ≠ 0 by decide) (Go.mono (cont (fun _ => 0)) (by omega))
  · simp only [Tree.oBatch, ↓reduceIte]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl|rfl|rfl|rfl
    · load64 h ht hw hj cont low
    · load64 h ht hw hj cont low
    · load64 h ht hw hj cont low
    · load64 h ht hw hj cont low

end Lachesis.SparseAttention.Walk
