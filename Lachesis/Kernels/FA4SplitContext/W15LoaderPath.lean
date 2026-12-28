import Kernels.FA4SplitContext.W15Loader

/-! # Matching W14 through the request selection

An arbitrary continuation from PC 962 is enough. Even an early cut in
the continuation cannot alter any lane's earlier offers. -/

namespace Lachesis.FA4SplitContext.W15.Loader
open Front Flow Prepare
open Dispatch (Location)

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {m n x b : Nat} {es : List (Entry Location)} {z : State}
  (F : Frame H) (D : Domains H) (ht : t.1.val = 1) (warp : t.2.2.val / 32 = 14)

def Continuations (S : Launches) (c : Call) (x b : Nat) : Prop :=
  ∀ u : S.Thread, u.1.val = 1 → u.2.1.val = x → u.2.2.val/32 = 14 →
    ∃ n tail, Walk (S.prog.env u) n 962 (16+(if b = 0 then 0 else 1)+2)
      (Tile.Loader.admitted c (S.prog.env u).lane x b) tail

include F D

theorem paths (hb : b < c.batch) (lo : c.tickets b ≤ x) (hi : x < c.tickets (b+1))
    (next : Continuations S c x b) :
    Paths H x 14 (plan c (some b)) (16+(if b = 0 then 0 else 1)+2) := by
  intro u hu ux uw
  obtain ⟨z,run⟩ := H.issued.1 u
  obtain ⟨n,tail,walk⟩ := next u hu ux uw
  subst x
  have sim := Tile.Loader.live_loader H hu uw hb lo hi walk
  exact ⟨_,_,_,_,⟨tail,rfl⟩,trivial,live F D hu,segment sim run⟩

include ht warp

theorem resting (ended : c.tickets c.batch ≤ t.2.1.val)
    (P : Combine.Path H t (Tile.Loader.resting c p f t) z 239)
    (vis : ∀ r, (H.runs t)[P.pre.length]? = some r → H.Visible t P.pre.length r) :
    P.post = [] := by
  refine complete F P ht trivial (idle F D ht) ?_ vis
  intro u hu ux uw
  obtain ⟨z,run⟩ := H.issued.1 u
  have sim := Tile.Loader.idle_loader H hu (uw.trans warp) (ux.symm ▸ ended)
  exact ⟨_,_,_,_,⟨[],List.append_nil _⟩,trivial,idle F D hu,segment sim run⟩

theorem past_choice (hb : b < c.batch) (lo : c.tickets b ≤ t.2.1.val)
    (hi : t.2.1.val < c.tickets (b+1)) (next : Continuations S c t.2.1.val b)
    (P : Combine.Path H t (Tile.Loader.working c p f t b ++ es) z n)
    (post : P.post ≠ [])
    (vis : ∀ r, (H.runs t)[P.pre.length]? = some r → H.Visible t P.pre.length r) :
    (Tile.Loader.working c p f t b).length ≤ P.done.length := by
  refine past F P ht trivial ⟨es,rfl⟩ (live F D ht) ?_ post vis
  rw [warp]
  exact paths F D hb lo hi next

end Lachesis.FA4SplitContext.W15.Loader

#print axioms Lachesis.FA4SplitContext.W15.Loader.resting
#print axioms Lachesis.FA4SplitContext.W15.Loader.past_choice
