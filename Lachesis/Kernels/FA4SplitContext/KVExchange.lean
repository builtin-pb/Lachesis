import Kernels.FA4SplitContext.KVCross
import Kernels.FA4SplitContext.CopyClassSender
import Kernels.FA4SplitContext.MatrixRingSource

/-! # No other warp can advance either side of the exchange -/
namespace Lachesis.FA4SplitContext.Tile.KV
open Front Flow Exec Ring2
open Corr.Fix (Block)
open Loader (Runner)
open Matrix (Reader)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {B : Block c}
  {R : Runner H B t} {M : Reader H B u} {s i j k m n d p' : Nat}
  {e w q : H.E} {full : Bool}
open Loader

theorem full_arr (U : H.Units) (hs : s<4)
    (send : Low.Sender H t.2.1.val (fullOff s) e) :
    (plan R M s).Arr true e := by
  suffices ∃ k d, k%4=s ∧ R.Payment k d e by
    obtain ⟨k,d,rfl,h⟩ := this
    exact ⟨k/4,d,Arr.fill (by rwa [number])⟩
  obtain ⟨j,hj,⟨eq,open_|⟨d,hd,sent⟩⟩|⟨eq,open_|⟨d,hd,sent⟩⟩⟩ := R.sender U hs send
  · refine ⟨2*j,0,eq,by omega,Nat.zero_le _,?_⟩
    simp only [if_true,Runner.payAt,Index.even,Index.parts,if_pos (by omega : 2*j%2=0)]
    exact open_
  · refine ⟨2*j,d+1,eq,by omega,by unfold Loader.Index.parts;split <;> omega,?_⟩
    rw [if_neg (Nat.succ_ne_zero _),Runner.payAt,Index.even,show 3+2*(d+1)=5+2*d by omega]
    exact sent
  · refine ⟨2*j+1,0,eq,by omega,Nat.zero_le _,?_⟩
    simp only [if_true,Runner.payAt,Index.odd,Index.parts,if_neg (by omega : ¬(2*j+1)%2=0)]
    exact open_
  refine ⟨2*j+1,d+1,eq,by omega,by unfold Loader.Index.parts;split <;> omega,?_⟩
  rw [if_neg (Nat.succ_ne_zero _),Runner.payAt,Index.odd,show 3+2*(d+1)=5+2*d by omega]
  exact sent

theorem classified (U : H.Units) (hs : s<4)
    (send : Low.Sender H t.2.1.val (atWord s full) e) :
    (plan R M s).Arr full e := by
  cases full with
  | true => exact full_arr U hs send
  | false =>
    rw [← R.owner,M.owner] at send
    obtain ⟨k,hk,slot,gave⟩ := M.sender (s:=s) send
    rw [Nat.mod_eq_of_lt hs] at slot
    subst s
    exact ⟨k/4,0,Arr.give (by rwa [number]) (by rwa [number])⟩

theorem exchange (R : Runner H B t) (M : Reader H B u) (U : H.Units) : Exchange R M := by
  intro s hs
  apply law hs
  intro b active
  obtain ⟨z,_,word⟩ := isolated hs (fun _ h => classified U hs h)
    (R:=R) (M:=M) (full:=b) (.inl active)
  exact ⟨z,word⟩

end Lachesis.FA4SplitContext.Tile.KV
#print axioms Lachesis.FA4SplitContext.Tile.KV.exchange
