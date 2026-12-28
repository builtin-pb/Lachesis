import Kernels.FA4SplitContext.CombineFollow
import Kernels.FA4SplitContext.CombineBytes

/-! # A combine shared writer is always in the byte's own block -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Exec Prepare

variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {w : H.E} {b i j x : Nat} {r : Dispatch.Record}

theorem exists_tid (H : History c S p f a) (ht : t.1.val = 2) {n : Nat} (hn : n < 256) :
    ∃ u : S.Thread, u.1 = t.1 ∧ u.2.1.val = t.2.1.val ∧ u.2.2.val = n := by
  have size : S.launches[t.1].ℓ.nthreads = 256 := by
    rw [H.third ht,KLaunch.nthreads,H.contract.combine.2.1]; rfl
  exact ⟨⟨t.1,t.2.1,⟨n,by rwa [size]⟩⟩,rfl,rfl,rfl⟩

namespace Shared

theorem Writer.block (W : Writer H w x j t i r) (ht : t.1.val = 2) (hr : (H.runs t)[i]? = some r)
    (F : Frame H) (G : Supply H) (R : Replies) : t.2.1.val = x := by
  by_cases live : t.2.1.val < 2*c.queries
  · obtain ⟨b,⟨hb,lo,hi⟩,_⟩ := request H.contract live
    have A : Active c t b := ⟨ht,hb,lo,hi⟩
    obtain ⟨z,⟨P⟩⟩ := path H ht hb lo hi R
    rcases W.position A hr (log_checked A P F G) with ⟨_,hit⟩|⟨_,_,hit,_⟩|hit|⟨_,hit⟩ <;>
      exact (at_addr hit).1
  obtain ⟨z,⟨P⟩⟩ := idle H ht (Nat.le_of_not_lt live)
  have le : i ≤ P.pre.length := by
    by_contra! later
    obtain ⟨e,k,y,ev⟩ := W.seen
    have post := CScan.past_back P F ht (Nat.le_of_not_lt live) G.scan
      (fun _ h => H.visible_before ev later h)
    have small := (List.getElem?_eq_some_iff.mp hr).1
    rw [P.steps_eq,post,List.append_nil] at small
    omega
  obtain ⟨_,x,hx,shape⟩ := shape_at P le hr W.event
  obtain ⟨_,hit⟩ := W.cold (back_quiet x (List.mem_of_getElem? hx) shape)
  exact (at_addr hit).1

theorem at_byte (F : Frame H) (G : Supply H) (R : Replies)
    (wr : H.X.Writes w) (ni : ¬H.X.IsInit w) (hit : H.X.In w (addr x j)) :
    ∃ t : S.Thread, t.1.val = 2 ∧ t.2.1.val = x ∧
      ∃ i r, (H.runs t)[i]? = some r ∧ Writer H w x j t i r := by
  obtain ⟨t,ht,i,r,hr,W⟩ := writer H wr ni hit
  exact ⟨t,ht,W.block ht hr F G R,i,r,hr,W⟩

end Shared
end Lachesis.FA4SplitContext.Combine
