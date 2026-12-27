import Kernels.DeepSeekRouter.Cluster.TileStep

/-! # Striding through one expert by cluster rank -/

namespace Lachesis.Router.Cluster
open Front Flow

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i : Nat} {b : Regs}

structure LoopFrame (t : S.Thread) (k : KLaunch) (start count : Nat) (b : Regs) : Prop where
  low : Segment.Below 830 b
  base : b.lookup 18 = some (Arr.tokenAt.addr k)
  log : b.lookup 26 = some (field k 104 4)
  batch : b.lookup 38 = some (Arr.batch.addr k)
  limit : b.lookup 39 = some (Arr.limit.addr k)
  startReg : b.lookup 829 = some start
  tiles : b.lookup 765 = some (rounded k count)

def loopRegs (t : S.Thread) (k : KLaunch) (start count j : Nat) (b : Regs) : Regs :=
  [(830,j),(951,start*tile k+count),(838,tid t)] ++ b

theorem LoopFrame.step {start count : Nat} {k : KLaunch}
    (v : LoopFrame t k start count b) (j : Nat) :
    TileFrame t k start count j (loopRegs t k start count j b) := by
  refine ⟨?_,v.base,v.log,v.batch,v.limit,v.startReg,rfl,rfl,rfl⟩
  intro x hx
  simp only [loopRegs,List.cons_append,List.nil_append,List.mem_cons] at hx
  rcases hx with rfl|rfl|rfl|hx
  · change 830 < 952; decide
  · change 951 < 952; decide
  · change 838 < 952; decide
  · exact (v.low _ hx).trans (by decide)

def remaining (n j x : Nat) := x < n ∧ j ≤ x ∧ x%8 = j%8

theorem remaining_head (n j x : Nat) (h : j < n) :
    remaining n j x ↔ x = j ∨ remaining n (j+8) x := by
  unfold remaining
  omega

theorem emit_append (t : S.Thread) (k : KLaunch) (start count : Nat) (xs ys : Stores) :
    emit t k start count (xs ++ ys) = emit t k start count xs ++ emit t k start count ys :=
  List.map_append

private theorem liveTile (c : Call g A B) {j x : Nat} (hx : x ≤ 2048)
    (live : j < rounded A.ℓ x) : j*tile A.ℓ < x := by
  have size := tactic_bounds c
  have bound : x + tile A.ℓ - 1 < 2^31 := by omega
  unfold rounded at live
  rw [show (x+(tile A.ℓ-1))%2^32 = x+tile A.ℓ-1 by omega,
      toInt_small bound, ← Int.natCast_ediv, ofInt_nat ((Nat.div_le_self _ _).trans_lt (by omega))] at live
  have := (Nat.le_div_iff_mul_le (show 0 < tile A.ℓ by omega)).mp (Nat.succ_le_of_lt live)
  rw [Nat.succ_mul] at this
  omega

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1100000 in
theorem tileLoop {i : Nat} (H : History g S A B) (ht : t.1.val = 1) (start count : Nat)
    (known : LoopFrame t A.ℓ start count b) (hc : count ≤ 2048)
    (fits : start + rounded A.ℓ count ≤ capacity A.ℓ) (j : Nat) (live : j < rounded A.ℓ count)
    (q : Segment T i i 1244 11 3 (loopRegs t A.ℓ start count j b) []) :
    ∃ k zs, Covers A.ℓ start count (remaining (rounded A.ℓ count) j) zs ∧
      k ≤ i+4000*(rounded A.ℓ count-j) ∧
      Segment T i k 1532 11 3 b (emit t A.ℓ start count zs) := by
  let n := rounded A.ℓ count
  have lt : n ≤ 512 := by have := room H.contract; unfold n; omega
  have h := text H ht
  obtain ⟨l,xs,cover,time,q⟩ := oneTile H ht start count j (known.step j) hc (by omega) (liveTile H.contract hc live) q
  have q := q.alu (ns := [j,8]) (w := j+8) h rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt (by unfold n at lt; omega))
  have q := q.alu (ns := [j+8,n]) (w := ind (j+8 < n)) h rfl rfl
    (by simp [vals,opd,loopRegs,List.lookup_cons,known.tiles,n]) rfl rfl
    (padLt (by unfold n at lt; omega) (by omega))
  have head : ∀ x, remaining n j x ↔ x = j ∨ remaining n (j+8) x :=
    fun x => remaining_head n j x live
  have dis : ∀ x, x = j → ¬remaining n (j+8) x := by unfold remaining; omega
  by_cases more : j+8 < n
  · have q := q.branch h rfl rfl (congrArg some (ind_one more))
    have v := q.frame [(830,j+8),(951,start*tile A.ℓ+count),(838,tid t)] 5
      known.low rfl rfl ⟨rfl,rfl,rfl,trivial⟩
    obtain ⟨k,ys,rest,time₂,w⟩ := tileLoop H ht start count known hc fits (j+8) more v.resume
    refine ⟨k,xs ++ ys,cover.append rest dis head,by omega,?_⟩
    rw [emit_append]
    exact v.join w
  · have q := q.next h rfl rfl (congrArg some (ind_zero more))
    have v := q.frame [] 5 known.low rfl rfl trivial
    have rest : Covers A.ℓ start count (remaining n (j+8)) [] :=
      Covers.empty (by unfold remaining; omega)
    have all := cover.append rest dis head
    rw [List.append_nil] at all
    exact ⟨l+3,xs,all,by omega,v⟩
termination_by rounded A.ℓ count - j
decreasing_by omega

end Lachesis.Router.Cluster
