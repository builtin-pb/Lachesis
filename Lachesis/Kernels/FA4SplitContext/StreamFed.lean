import Kernels.FA4SplitContext.StreamEnds
import Kernels.FA4SplitContext.StreamLocal
import Kernels.FA4SplitContext.StreamFeed

/-! # Every ordinary byte is numerical, including at a cut -/
namespace Lachesis.FA4SplitContext.Verification
open Front Exec
open Dispatch (Location)
variable {c : Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {w r d e : H.E} {l : Location} {x j : Nat}
variable (V : Verification H)
include V

theorem fed : H.X.Fed := by
  rintro ⟨κ,b⟩ r w rd ni plain hit wr hw
  obtain ⟨t,who,_⟩ := H.by_thread ni
  cases κ with
  | none =>
    rcases H.three t with ht|ht|ht
    · exact V.outer_global (.inl ht) who rd plain hit wr hw
    · by_cases ini : H.X.IsInit w
      · exact V.global_feed ht who rd plain hit wr ini hw
      exact .inl (V.global_num wr ini hw)
    exact V.outer_global (.inr ht) who rd plain hit wr hw
  | some i =>
    rcases H.three t with ht|ht|ht
    · exact V.first_feed ht who rd plain hit wr hw (by simp)
    · obtain rfl : i=1 := (Option.some.inj ((H.address_tag who hit).resolve_left (by simp))).trans ht
      exact V.local_feed b rd ni plain hit wr hw
    exact V.last_feed ht who rd plain hit wr hw (by simp)

theorem clean (e : H.E) : ¬H.X.ReadsLeftover e := by
  rintro ⟨plain,w,l,rf,old,_⟩
  obtain ⟨n,h⟩ := V.fed.source H.ok plain rf
  rw [h] at old
  cases old

theorem handoff : Accesses c f.ℓ H.X c.count := V.access V.fed

end Lachesis.FA4SplitContext.Verification
#print axioms Lachesis.FA4SplitContext.Verification.handoff
