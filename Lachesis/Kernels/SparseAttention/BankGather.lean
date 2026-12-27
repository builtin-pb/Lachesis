import Kernels.SparseAttention.BankBoxes
import Kernels.SparseAttention.BankMeet
import Kernels.SparseAttention.Gather

/-! # Gather payments

The position of the half transfer determines its barrier. Inverting
the seat gives the warp of the issuer, even for a skipped transfer. -/

namespace Lachesis.SparseAttention.Bank.Checks
open Front

variable {boot : Prop} {k : KLaunch} {runs : Thread k → List Rec} {t : Thread k} {q : Tree}
    {r j p u i g I b : Nat}

private theorem complete (h : AtTile k runs t.1 b r j) (hi : i < 8)
    (skip : skipped k r j u = true) (more : Checks boot runs t q) :
    Checks boot runs t (Tree.complete t.1 (Box.target (b%3) i) (b/3) (1+16*u) q) := by
  refine marked ?_ more
  intro w
  refine ⟨.tick (.complete (by unfold Word Box.target; omega)
    (by unfold Box.target; omega) (by omega)),?_⟩
  intro o n v eq _ _
  cases eq
  rw [show (1+16*u-1)/16 = u by omega,show 3*(b/3)+(Box.target (b%3) i-229488)/16 = b
    by unfold Box.target; omega]
  exact ⟨_,_,h,skip⟩

private theorem transferBox (h : AtTile k runs t.1 b r j) (hu : u < 4) (hg : g < 4)
    (hi : i < 8) (live : skipped k r j u = false) (more : Checks boot runs t q) :
    Checks boot runs t (Tree.gather k t.1 r j (b%3) u g i (b/3) q) := by
  have hs : b%3 < 3 := by omega
  have box : 229488 ≤ Box.target (b%3) i ∧ Box.target (b%3) i < 229536 := by
    unfold Box.target; omega
  have pay : payment (Box.target (b%3) i) = 512 := by unfold payment; split_ifs <;> omega
  refine marked ?_ more
  intro w
  refine ⟨?_,?_⟩
  · rw [← pay]
    refine .tick (.tile (by unfold Word Box.target; omega) (.inr (.inr box))
      (by unfold Box.seat; omega) ?_ (Clean.landed hs hu hg hi) (Clean.landed hs hu hg hi))
    intro l hl
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hl
    exact Safe.host
  · intro o n v eq _ _
    cases eq
    rw [show (Box.seat u g i-1)/16 = u by unfold Box.seat; omega,
      show 3*(b/3)+(Box.target (b%3) i-229488)/16 = b by unfold Box.target; omega]
    exact ⟨_,_,h,live⟩

private theorem half (h : AtTile k runs t.1 b r j) (hu : u < 4) (hi : i ≤ 4)
    (live : skipped k r j u = false) (more : Checks boot runs t q) :
    Checks boot runs t (Tree.gHalf k t.1 r j (b%3) u i (b/3) q) := by
  refine batch (fun g hg q rest => ?_) more
  exact batch (fun x hx _ cont => transferBox h hu hg (by omega) live cont) rest

private theorem pay (h : AtTile k runs t.1 b r j) (hu : u < 4) (more : Checks boot runs t q) :
    Checks boot runs t (Tree.gPay k t.1 r j (b%3) u (b/3) q) := by
  unfold Tree.gPay
  split
  · rename_i sk
    exact complete h (by decide) sk (complete h (by decide) sk more)
  · rename_i sk
    have live := Bool.eq_false_iff.mpr sk
    exact half h hu (by decide) live (half h hu (by decide) live more)

private theorem gatherTile (h : AtTile k runs t.1 (I+j) r j) (hu : u < 4)
    (more : Checks boot runs t q) : Checks boot runs t (Tree.gTile k t.1 r p I u j q) := by
  dsimp only [Tree.gTile,Tree.gRead,Tree.gFree]
  refine batch (fun _ _ _ rest => nc rest) ?_
  split
  · exact wait (by unfold Word; decide) (wait (by unfold Word; omega) (pay h hu more))
  split
  · exact wait (by unfold Word; decide) (wait (by unfold Word; omega) (pay h hu more))
  · exact wait (by unfold Word; omega) (pay h hu more)

private theorem gatherElect (h : Visit k t.1 0 0 (tasks k runs t.1) r p I)
    (hu : u < 4) (more : Checks boot runs t q) :
    Checks boot runs t (Tree.gElect t u r p I q) := by
  refine elect ?_
  split
  · refine batch (fun j hj _ rest => gatherTile ⟨_,_,h,hj,rfl⟩ hu rest) ?_
    dsimp only [Tree.gDone]
    split
    · exact wait (by unfold Word; decide) (plain (by unfold Word; decide) rfl (barWarp more))
    · exact plain (by unfold Word; decide) rfl (barWarp more)
  · exact barWarp more

theorem gather (jobs : Jobs k t.1 (tasks k runs t.1)) (hw : wp t < 8) :
    Checks boot runs t (Tree.g t (tasks k runs t.1)) := by
  refine shfl (param (param (param (param (param ?_)))))
  suffices ∀ r xs p I, Jobs k r xs →
      (∀ a b c, Visit k r p I xs a b c → Visit k t.1 0 0 (tasks k runs t.1) a b c) →
      Checks boot runs t (Tree.gRows t (wp t-4) r p I xs) from
    this _ _ _ _ jobs fun _ _ _ h => h
  intro r xs p I js
  induction js generalizing p I with
  | stop =>
    intro cast
    rw [Tree.gRows]
    exact nc (gatherElect (cast _ _ _ .here) (by omega) (response exit))
  | next _ ans _ _ ih =>
    intro cast
    rw [Tree.gRows,ans]
    exact nc (gatherElect (cast _ _ _ .here) (by omega)
      (response (ih _ _ fun _ _ _ h => cast _ _ _ (.later ans h))))

end Lachesis.SparseAttention.Bank.Checks
#print axioms Lachesis.SparseAttention.Bank.Checks.gather
