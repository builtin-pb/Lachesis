import Kernels.SparseAttention.MaskRoleAssemble
import Kernels.SparseAttention.Arithmetic
import Proofs.Kit.StepFacts

/-! # Reusing one of the three mask slots

The barrier pair rotates with the total tile count, even across row
boundaries. The byte within that slot is indexed by the lane. -/

namespace Lachesis.SparseAttention
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k}

def Tree.emitMask (t : Thread k) (a r i : Nat) (q : Tree) : Tree :=
  wait t.1 (229600+8*(a%3)) (a/3) <|
    store 1 [[sm t.1 (229376+8*(a%3)+ln t)]] [maskByte k r (64*i+8*ln t)] <|
      arrive t.1 (229576+8*(a%3)) (a/3) (ln t) 0 q

namespace Walk
open MaskRole
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option pp.maxSteps 300
variable {n m p a r i : Nat} {q : Tree}

private theorem maskStore (k : KLaunch) (r i : Nat) (l : Loc) (q : Tree) :
    Tree.store 1 [[l]] [packed (fun j => selected k r (i+j))] q =
      Tree.store 1 [[l]] [maskByte k r i] q := by
  have low : maskByte k r i < 2^8 := (stored k r i).symm.trans_lt (Nat.mod_lt _ (by decide))
  change Tree.record none (fun _ =>
    ⟨[[.acc ⟨[l], .write .weak (packed (fun j => selected k r (i+j)) % 2^8)⟩]], []⟩) q =
    Tree.record none (fun _ =>
    ⟨[[.acc ⟨[l], .write .weak (maskByte k r i % 2^8)⟩]], []⟩) q
  rw [stored,Nat.mod_eq_of_lt low]

theorem emitMask (h : Setup k d) (hl : ln t < 8) (ha : a < 2^28)
    (cont : Walk (env k d t) n 2943 m (tile k (ln t) p a r i) q) :
    Walk (env k d t) (n+16) 2927 m
      ((3108,packed (fun j => selected k r (64*i + 8*ln t + j)))::tile k (ln t) p a r i)
      (Tree.emitMask t a r i q) := by
  have T := h.ofText t
  have hb : a < 2^32 := by omega
  have hsh : AluOp.apply (.shl 32) [a%3,3] = 8*(a%3) := by
    rw [a_shl (P := 8) rfl]; omega
  have hv : Phase.odd .parity (1 - (a/3)%2) = ((a/3)%2 == 0) := by
    rcases Nat.mod_two_eq_zero_or_one (a/3) with e|e <;> rw [e] <;> rfl
  unfold Tree.emitMask
  rw [← maskStore]
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (div3 hb) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (mod3 hb) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (previous (by omega : a/3 < 2^32)) ?_
  refine Go.alu T rfl rfl rfl rfl rfl hsh ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := 1024) rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := adr (8*(a%3))) (by rw [a_add]; unfold adr; omega) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := adr (229600+8*(a%3))) (by rw [a_add]; unfold adr; omega) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine wait h rfl rfl ?_ rfl rfl (by unfold smBytes; omega) hv ?_
  · change some (ofInt 32 (((adr (229600+8*(a%3))) : Int) + 0)) = _
    rw [add_zero,ofInt_nat (by unfold adr; omega : adr (229600+8*(a%3)) < 2^32)]
  refine Go.alu T rfl rfl rfl rfl rfl (w := adr (8*(a%3)+ln t)) (by rw [a_add]; unfold adr; omega) ?_
  refine store h (a := adr (229376+8*(a%3)+ln t)) rfl rfl ?_ rfl ?_ ?_
  · change some (ofInt 32 (((adr (8*(a%3)+ln t)) : Int) + 229376)) = _
    exact congrArg some (ofInt_add (by unfold adr; omega) (by unfold adr; omega))
  · rw [List.length_singleton,Env.elems_one,
      h.bytesOwn t (.inl rfl) (by unfold smBytes; omega : 229376+8*(a%3)+ln t+1 ≤ smBytes)
        (by decide) (Nat.mod_one _) (by decide)]
    rfl
  refine Go.alu T rfl rfl rfl rfl rfl (w := adr (229576+8*(a%3))) (by rw [a_add]; unfold adr; omega) ?_
  refine arrive h rfl rfl (.inl rfl) ?_ rfl rfl (by unfold smBytes; omega) fun _ => ?_
  · change some (ofInt 32 (((adr (229576+8*(a%3))) : Int) + 0)) = _
    rw [add_zero,ofInt_nat (by unfold adr; omega : adr (229576+8*(a%3)) < 2^32)]
  refine Go.sel ?_ cont
  repeat' first | refine And.intro rfl ?_ | exact True.intro

theorem maskNext (h : Setup k d) (hr : r < rows k) (hi : i < tiles k r) (ha : a < 2^28)
    (another : i+1 < tiles k r → Walk (env k d t) n 2853 m (tile k (ln t) p (a+1) r (i+1)) q)
    (done : i+1 = tiles k r → Walk (env k d t) n 2947 m ((3013,p%2)::saved k (ln t) (a+1)) q) :
    Walk (env k d t) (n+4) 2943 m (tile k (ln t) p a r i) q := by
  have T := h.ofText t
  have ht := h.tiles_le hr
  have ne : AluOp.apply (.setp .ne 32 false) [i+1,tiles k r] = ind (¬i+1 = tiles k r) := by
    rw [a_ne,Nat.mod_eq_of_lt (by omega : i+1 < 2^32),Nat.mod_eq_of_lt (by omega : tiles k r < 2^32)]
  refine Go.alu T rfl rfl rfl rfl rfl (w := a+1) (by rw [a_add]; omega) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := i+1) (by rw [a_add]; omega) ?_
  refine Go.alu T rfl rfl rfl rfl rfl ne ?_
  refine Go.bra T rfl rfl rfl ?_ ?_
  · intro yes
    have := ind_ne.mp yes
    refine Go.sel ?_ (another (by omega))
    repeat' first | refine And.intro rfl ?_ | exact True.intro
  · intro no
    have := ind_eq.mp no
    refine Go.sel ?_ (done (by omega))
    repeat' first | refine And.intro rfl ?_ | exact True.intro

end Walk
end Lachesis.SparseAttention
