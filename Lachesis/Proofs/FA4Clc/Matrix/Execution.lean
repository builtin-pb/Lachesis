import Proofs.FA4Clc.Matrix.Warp
import Proofs.FA4Clc.Routing.Handoff
import Proofs.Kit.Barriers.Access.Cells

/-!
# Synchronization and local execution of the matrix instructions

A CTA's handoffs use the same response stream as its instruction
positions. Extract the waits and fences from those positions as
needed, including on runs that stop before the end of a tile.
-/

namespace Lachesis.FA4Clc.Proof.Matrix

open Front Flow Flow.Barriers
open FA4 (Point Profile Thread prior_reached)
open FA4.Protocol (At)
open FA4.Matrix (Engine Marker Link)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {b : Block w}
  {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}

structure Execution (w : Work ℓ) (f : Profile ℓ runs)
    (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) : Prop where
  threads : ℓ.nthreads = 512
  unpaired : d.paired = false
  space : Footprints.Holds Out.storage d ℓ
  supports : ∀ {g z}, (g,z) ∈ d.body → ∃ u, uses z = some u
  windows : d.body.all fun l => Cells.byteWindows l.2
  events : (ℓ.prog d).Executes runs G
  admitted : G.Admitted
  live : ∀ t, ((tape t).st (runs t).length).fault = false
  matrix : Trace w f tape
  flow : Routing.Handoffs f (Site w f) G
  sync : ∀ {t u : Thread ℓ} {b : Block w}, t.1 = w.home → f.reached t b.warpP →
    u.1 = t.1 → u.2.val/32 = t.2.val/32 → Link f G u b.warpP t b.warpP

namespace Execution

variable (H : Execution w f tape G) {t : Thread ℓ} {p : Point} {s : FA4.Site}
  {n a k : Nat} {m : Marker} {i : E}

include H

theorem next_live (hit : n < (runs t).length) : ((tape t).st (n+1)).fault = false :=
  ((show (tape t).Live (runs t).length from ⟨le_rfl,H.live t⟩).earlier hit).2

theorem lane (k : Nat) (hk : k < 512) : ∃ t : Thread ℓ, t.1 = w.home ∧ t.2.val = k :=
  ⟨(w.home,⟨k,by rwa [H.threads]⟩),rfl,rfl⟩

theorem engine : ∃ u, Engine f w.home.val u := by
  obtain ⟨t,ht,ht'⟩ := H.lane 384 (by decide)
  obtain ⟨u,⟨h1,h2,hw⟩,-⟩ := f.unique t
  exact ⟨u,by rw [h1,ht],by rw [h2,ht'],hw⟩

theorem prior (hl : Site w f t p s) : f.Prior d t p := (H.matrix.site hl).1

theorem commit (home : t.1 = w.home) (hl : Site w f t p (.commit a n))
    (hp : At f G t p 0 i) : G.asyncOp i = some .commit := by
  refine Routing.commit (tape := tape) (a := a) (m := n) H.events.upTo ?_ hp
  intro j eq hit
  rw [← H.matrix.pc home hit,eq]
  exact (H.matrix.site hl).2

theorem before (home : t.1 = w.home) (hm : Mark w f t p m) : f.Prior d t p :=
  (H.matrix.mark home hm).1

theorem fence {z : Fence} (home : t.1 = w.home)
    (hf : m = .after ∧ z = .tcAfter ∨ m = .before ∧ z = .tcBefore)
    (hm : Mark w f t p m) (hr : f.reached t p) :
    ∃ x n, At f G t p 0 x ∧ G.ev x = .own t (t,n) 0 (.fence z) := by
  obtain ⟨n,hn,hp⟩ := hr
  have hit := List.getElem?_eq_getElem hn
  have mark := H.matrix.mark_record (H.next_live hn) hit home hm hp
  have hrec : (runs t)[n] = ⟨[[.fence z]],[]⟩ := by
    rcases hf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact mark
  rw [hrec] at hit
  obtain ⟨x,hx⟩ := H.events.own_of (k := 0) (j := 0) (x := .fence z) hit rfl
  exact ⟨x,n,⟨n,_,hn,hp,hx⟩,hx⟩

theorem tcWait {store : Bool} (home : t.1 = w.home)
    (hm : Mark w f t p (.wait store)) (hr : f.reached t p) :
    ∃ x n, At f G t p 2 x ∧ G.ev x = .own t (t,n) 2 (.asyncWait (.tc store)) := by
  obtain ⟨n,hn,hp⟩ := hr
  have hit := List.getElem?_eq_getElem hn
  obtain ⟨s,mt,hrec⟩ := H.matrix.mark_record (H.next_live hn) hit home hm hp
  rw [hrec] at hit
  obtain ⟨x,hx⟩ := H.events.own_of (k := 2) (j := 0)
    (x := .asyncWait (.tc store)) hit rfl
  exact ⟨x,n,⟨n,_,hn,hp,hx⟩,hx⟩

end Execution

end Lachesis.FA4Clc.Proof.Matrix
