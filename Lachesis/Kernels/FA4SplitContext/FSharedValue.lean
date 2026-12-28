import Kernels.FA4SplitContext.FData
import Kernels.FA4SplitContext.FVerified

/-! # Ordinary shared reads cannot target either mailbox barrier -/
namespace Lachesis.FA4SplitContext.Numeric
open Front Exec
open Dispatch (Location)
variable {S : Launches} {c : Call} {p f a : Launched} {H : History c S p f a}
  {t : S.Thread} {k j pc x : Nat} {v : Val} {fp : List Location}

private theorem ordinary
    (h : Tile.Traffic t pc k ⟨fp,.read .weak .ret v⟩)
    (mem : (some 1,Loc.byte "__dynamic_shmem__0" (some (x,none)) j) ∈ fp) :
    j < 2368 ∨ 2384 ≤ j := by
  cases h with
  | safe away =>
    by_contra! lt
    exact away _ mem x j lt.1 (by omega) rfl
  | payload lo hi _ _ =>
    obtain ⟨i,_,eq⟩ := W15.shared_byte mem
    simp at eq
    omega

theorem shared_source (F : Frame H) (A : Links H) : Shared H := by
  intro t q k off n r v ht lo ev w l rf
  obtain ⟨wr,_,hit,read⟩ := H.ok.wf.rf_wf _ _ _ rf
  rw [In,W15.shared_fp ev] at read
  refine source A wr hit ?_
  obtain ⟨i,_,rfl⟩ := W15.shared_byte read
  obtain ⟨j,_,rfl,own⟩ := H.own ev
  obtain ⟨st,hr,at_⟩ := Option.bind_eq_some_iff.mp own
  obtain ⟨row,rowAt,mem⟩ := Option.bind_eq_some_iff.mp at_
  obtain ⟨pc,good⟩ := Tile.verified F ht ev hr
  exact .shared _ _ (by omega) (ordinary (good.own rowAt _ (List.mem_of_getElem? mem)) read)

end Lachesis.FA4SplitContext.Numeric
#print axioms Lachesis.FA4SplitContext.Numeric.shared_source
