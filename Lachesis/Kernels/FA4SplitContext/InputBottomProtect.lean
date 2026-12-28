import Kernels.FA4SplitContext.InputBottomData
import Kernels.FA4SplitContext.InputBottomPhase
import Kernels.FA4SplitContext.InputBottomState

/-! # Barrier safety from the legality of each arriving update -/
namespace Lachesis.FA4SplitContext.Tile.Input.Bottom
open Front Flow Exec
open Corr.Fix.Output (atByte)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {x j o : Nat} {w d : H.E} {done : Prop}
  (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
  (small : j<272) (ok : Low.slot o) (place : atByte x j ∈ shared x o 8)
include F D G R small ok place

private theorem home_use (mem : H.X.IsMemOp d) (ni : ¬H.X.IsInit d)
    (hit : H.X.In d (atByte x j)) : H.X.originCta d=H.X.home (atByte x j) := by
  have use : H.X.Writes d ∨ H.X.obj d ∨ H.X.blocks d := by
    rcases mem with rd|wr
    · exact .inr (.inl (Corr.Fix.Overlay.read_kind F D G R small rd hit).1)
    exact .inl wr
  rcases Low.access F ok.1 ok.small ni use place hit with
    ⟨_,_,_,_,_,ht,hx,_,st,_⟩|⟨_,_,_,_,_,_,_,_,ht,hx,ev,iss,_⟩
  · exact origin ht hx st.event
  rw [home,originCta,ev]
  simp only [ctaOf,thOf,iss,H.cta_location,ht,hx]

private theorem earlier (co : H.X.co w d) (obj : (H.X.wv w).obj) (wd : H.X.WriteOnly d)
    (nd : ¬H.X.IsInit d) (hit : H.X.In w (atByte x j)) (atD : H.X.In d (atByte x j)) :
    False := by
  by_cases ni : H.X.IsInit w
  · cases (initial ni hit).symm.trans obj
  have first := (Low.write F ok wd.1 nd place atD).resolve_right fun h => wd.2 h.reading.1
  have wr := (H.ok.wf.co_wf _ _ co).1
  have ne : d≠w := by rintro rfl; exact H.ok.wf.co_irrefl _ co
  rcases barrier F D G R small ok place (.inr wr) ni hit with
    fresh|⟨_,_,z,hz,order⟩
  · exact ne (Low.unique F first fresh)
  obtain rfl := Low.unique F first hz
  exact H.ok.co_cycle co (H.ok.co_of_cause wd.1 wr ⟨_,atD,hit⟩ ne order)

theorem protect_word (yes : keep (1024+j))
    (legal : ∀ ⦃a⦄, Low.Sender H x o a → ∀ op ∈ H.X.acc? a, op.2.defined) :
    H.X.Protected (atByte x j) done := by
  constructor
  · intro w d ne wr mem nw nd hit atD _
    rcases barrier_order F D G R (by omega) yes wr nw hit mem nd atD with
      eq|atomic|forward|reverse
    · exact (ne eq).elim
    · exact .inl atomic
    · exact .inr (.inl forward)
    exact .inr (.inr (.inl reverse))
  · intro d w rd _ plain hit
    cases plain.symm.trans (Corr.Fix.Overlay.read_kind F D G R small rd hit).1
  · intro _ d ni mem hit
    exact defined F D G R ok legal small place ni mem hit
  · intro w d co _ obj wd nd hit atD
    exact earlier F D G R small ok place co obj wd nd hit atD
  · intro _ d ni mem hit strong
    have space : H.X.space (atByte x j) = .shared := by
      simp only [H.graph.space,atByte,Launches.prog,Option.bind_some,H.launches]
      rfl
    rw [space]
    simp
  · intro _ d remote
    exact (remote.2.2.2 (home_use F D G R small ok place remote.1 remote.not_init remote.2.1)).elim
  intro _ _ a wr ni hit _
  rcases Low.write F ok wr ni place hit with fresh|send
  · obtain ⟨_,_,_,_,ev⟩ := fresh
    rw [wv,acc?,ev]
    rfl
  obtain ⟨s,val⟩ := state send (legal send)
  rw [val]
  rfl

end Lachesis.FA4SplitContext.Tile.Input.Bottom
#print axioms Lachesis.FA4SplitContext.Tile.Input.Bottom.protect_word
