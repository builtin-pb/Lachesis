import Proofs.Snapshot.Fp8Gemm.Iterations.MmaLocation
import Proofs.Snapshot.Fp8Gemm.Iterations.Receipt

/-! # Previous visits forced by a wait, even in the middle of a later assignment -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ}
  {n j k : Nat}

variable {h : Host ℓ program a b c} {v : View h runs G}
local notation "X" => v.run t
local notation "L" => List.length (runs t)

open Prologue Traffic
variable {win : Nat → Nat → Fin 32} {m p : Nat}

theorem finished {f : Nat → Segment} {hit : Nat → Prop} {spec : Nat → Segment → Prop}
    (track : Track v t hit spec f)
    (atK : (X).Occurs (f n) p k)
    (bnd : n < ((v.book t).last+1)*count ℓ) (lt : m < n) :
    spec m (f m) ∧ (f m).last ≤ L ∧ (f m).last < k := by
  have earlier := Segments.order track m n (Nat.zero_le _) lt bnd (atK.lo.trans atK.live)
  exact ⟨(Segments.row track m (Nat.zero_le _) (lt.trans bnd)).2.2.2,
    earlier.le.trans (atK.lo.trans atK.live),earlier.trans_le atK.lo⟩

namespace Mma.Worker
variable {w : Worker v win t}

theorem At.wait (a : w.At 900 n k) :
    Query (runs t) k (bytes t.1 (8*(n%8)) 8) ((n/8+1)%2 == 0) :=
  a.image.full a.toOccurs

theorem At.prior (a : w.At p n k) (lt : m < n) :
    ∃ j < k, w.At 900 m j := by
  obtain ⟨im,live,earlier⟩ := finished w.track a.toOccurs a.bound lt
  obtain ⟨j,ord,q⟩ := im.acquisition.complete rfl live
  exact ⟨j,ord.trans earlier,q,lt.trans a.bound⟩

end Mma.Worker

namespace Load.Worker
variable {w : Worker v win t} {site : Part → Nat}

theorem At.wait (a : w.At Part.waitAt n k) :
    Query (runs t) k (bytes t.1 (64+8*(n%8)) 8) (n/8%2 == 0) := by
  obtain ⟨_,_,im,hit⟩ := a
  exact im.empty hit

theorem At.prior (a : w.At site n k) (lt : m < n) :
    ∃ j < k, w.At Part.waitAt m j := by
  obtain ⟨bnd,p,_,atK⟩ := a
  obtain ⟨⟨q,im⟩,live,earlier⟩ := finished w.track atK bnd lt
  obtain ⟨j,ord,hit⟩ := im.acquisition.complete rfl live
  exact ⟨j,ord.trans earlier,lt.trans bnd,q,im,hit⟩

end Load.Worker

end Lachesis.Gemm.Iterations
