import Kernels.FA4Backward.Main.ComputeValueClassify
import Kernels.FA4Backward.Main.ComputeValueClosing

/-! # The grant is first and the local free is last on every visited cell -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec

set_option maxRecDepth 14000
set_option maxHeartbeats 1400000

variable {S : Launches} {D : Setup S} {H : History S} {e f : H.E}
  {d c r : Nat} {pos : S.Thread → Nat → Nat} {l : Place}

theorem Census.opened (a : Census D H pos) (path : Load.Evidence D H pos)
    (v : Visit H e (some 1,.cell c r d)) (ng : ¬Opens H e) :
    ∃ g, GrantCells D H pos c g ∧ H.X.In g (some 1,.cell c r d) ∧ H.X.Cause g e := by
  rcases a v with g|⟨_,_,_,x⟩|z
  · exact (ng g.1.opens).elim
  · obtain ⟨g,hg,edge⟩ := x.grant path
    have hit := hg.contains x.label.bounds
    exact ⟨_,hg,hit,(hg.touch hit).cause x.touch (by rintro rfl; exact ng hg.opens) edge⟩
  obtain ⟨g,hg,edge⟩ := z.1.grant path
  have hit := hg.contains (z.1.bounds v.2.2)
  exact ⟨_,hg,hit,(hg.touch hit).cause (z.1.touch v.2.2)
    (grant_free_ne hg.opens z.1.closes) edge⟩

theorem Census.initial (a : Census D H pos) (path : Load.Evidence D H pos)
    (v : Visit H e (some 1,.cell c r d)) (hg : Opens H f)
    (hit : H.X.In f (some 1,.cell c r d)) (ne : f ≠ e) :
    H.X.Cause f e := by
  have single := (a.opening hg hit).2
  have ng : ¬Opens H e := fun he => ne (single.eq (a.opening he v.2.2).2)
  obtain ⟨g,given,inside,cause⟩ := a.opened path v ng
  obtain rfl := single.eq (a.opening given.opens inside).2
  exact cause

theorem Census.last (a : Census D H pos) (path : Load.Evidence D H pos)
    (v : Visit H e (some 1,.cell c r d)) (hz : Closes H f)
    (hit : H.X.In f (some 1,.cell c r d)) (ne : e ≠ f) :
    H.X.Cause e f := by
  obtain ⟨free,single⟩ := a.closing hz hit
  rcases a v with g|⟨_,_,_,x⟩|z
  · exact a.initial path ⟨hz.facts.1,.inl hz.facts.2.1,hit⟩ g.1.opens v.2.2 ne
  · exact x.touch.cause (free.touch hit) ne (x.close path free)
  exact (ne (z.2.eq single)).elim

theorem endpoints (path : Load.Evidence D H pos) : Endpoints H := by
  have a := census (D:=D) (H:=H) (pos:=pos) (fun _ h => path.emb h)
  refine ⟨fun {_ _} cell v => a.only cell v,?_,?_,?_,?_,fun {_ _ _} cell v hit => a.whole cell v hit⟩
  · rintro e _ ⟨_,_,_,rfl⟩ v ng
    obtain ⟨g,hg,hit,edge⟩ := a.opened path v ng
    exact ⟨g,hg.opens,hit,edge⟩
  · rintro g e _ ⟨_,_,_,rfl⟩ hg hit v ne
    exact a.initial path v hg hit ne
  · rintro e f _ ⟨_,_,_,rfl⟩ hz hit v ne
    exact a.last path v hz hit ne
  rintro e f _ ⟨_,_,_,rfl⟩ he hf x y
  exact (a.closing he x).2.eq (a.closing hf y).2

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.endpoints
