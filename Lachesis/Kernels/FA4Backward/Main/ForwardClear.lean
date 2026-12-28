import Kernels.FA4Backward.Main.ForwardBand

/-! # Certifying the polls in a prefix

The script tags rule out mbarriers or give the exact action at an
index. A signal or asynchronous send has a single own stage. A
pending parity wait needs two. It remains to certify just the
scheduled tests. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named Load

set_option maxRecDepth 12288
set_option maxHeartbeats 1100000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j n m c p k pc : Nat}
  {a : Act} {l : List Act} {b : Book}

def Charge (σ : Stall S) (D : Setup S) (pos : S.Thread → Nat → Nat) (t : S.Thread)
    (n : Nat) (a : Act) :=
  (∀ ⦃m r⦄, shape t a m r → r.own.length = 1) ∨ ¬Stopped σ D t (pos t) n

abbrev Clear (σ : Stall S) (D : Setup S) (pos : S.Thread → Nat → Nat) (t : S.Thread) :=
  Tagged Init.offsets t (Charge σ D pos t)

theorem clear_at (list : Clear σ D pos t n l)
    (atN : l[j]? = some a) (act : (Main.actions D t)[n+j]? = some a)
    (poll : PollAt D t (n+j)) : ¬ Stopped σ D t (pos t) (n+j) := by
  intro stop
  obtain ⟨d,q,sc,v,_,entry,hp⟩ := poll
  obtain ⟨x,hx,_,_,_,_,_,_,_,_,_,_,_,hs⟩ := stop.pending
  cases Option.some.inj (hx.symm.trans hp)
  obtain ⟨⟨u,rfl⟩,_⟩ := id hs
  cases Option.some.inj (act.symm.trans hp)
  rcases list atN with no|brief|yes
  · have good := (Port.off no hs).1 _ (.head _) _ (.head _)
    change ∃ c p, p ∉ Init.offsets ∧ sharedBytes d q 8 = sharedBytes c p 8 at good
    obtain ⟨_,_,free,eq⟩ := good
    exact free ((Port.same eq).2 ▸ entry)
  · cases brief hs
  exact yes stop

theorem walk_clear (list : Clear σ D pos t n l)
    (entry : ∀ ⦃j a⦄, l[j]? = some a → (Main.actions D t)[n+j]? = some a)
    (lo : n ≤ i) (hi : i < n + l.length) (poll : PollAt D t i) :
    ¬ Stopped σ D t (pos t) i := by
  obtain ⟨d,rfl⟩ : ∃ d, i = n+d := ⟨i-n,by omega⟩
  have hit := List.getElem?_eq_getElem (show d < l.length by omega)
  exact clear_at list hit (entry hit) poll

theorem Charge.shift (answer : ¬Stopped σ D t (pos t) i) (eq : n = i) :
    Charge σ D pos t n a := .inr (eq.symm ▸ answer)

theorem Charge.post {fp : List Place} {sc : Scope} {wr : Wr} {tx : Nat} :
    Charge σ D pos t n (.signal fp sc wr tx) := by
  left
  rintro _ _ ⟨⟨_,rfl⟩,_⟩
  rfl

theorem Charge.cast : Charge σ D pos t n (.commitBoth t p) := by
  left
  rintro _ _ ⟨⟨_,rfl⟩,_⟩
  rfl

theorem Charge.exchange : Charge σ D pos t n (Compute.copy t) := by
  left
  rintro _ _ ⟨⟨_,rfl⟩,_⟩
  rfl

theorem reports : Clear σ D pos t n (Issuer.report D t pc p) :=
  Tagged.chosen fun _ => .cast

theorem arm : Clear σ D pos t n (Load.expect D t pc p k) :=
  Tagged.chosen fun _ => .post

theorem watcher : Clear σ D pos t n (picked D t 746 [Load.witness t]) :=
  Tagged.chosen fun _ => .post

theorem statistic {x : Buffer} :
    Clear σ D pos t n (Load.stats D t pc x j p k) := by
  apply Tagged.chosen
  intro _
  left
  rintro _ _ ⟨⟨_,rfl⟩,_⟩
  rfl

theorem tensor {x : Tile.Plane} :
    Clear σ D pos t n (Load.tensor D t pc x j k) := by
  apply Tagged.chosen
  intro _
  left
  rintro _ _ ⟨⟨_,rfl⟩,_⟩
  rfl

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.clear_at
