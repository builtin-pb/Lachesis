import Kernels.FA4SplitContext.W15Heap
import Kernels.FA4SplitContext.W15Race

/-! # No object overwritten by a blind W15 store -/

namespace Lachesis.FA4SplitContext.W15
open Front Exec
open Dispatch (Location)

variable {S : Launches} {c : Call} {t : S.Thread} {p f a : Launched}
  {H : History c S p f a} {w d : H.E} {x : Nat} {l : Location}

theorem no_owed_mail (M : MailOnly H) (hx : x < c.grid)
    (hl : l ∈ Tile.shared x 2384 16) (wr : H.X.Writes w) (hit : H.X.In w l) :
    (H.X.wv w).obj = false := by
  by_cases init : H.X.IsInit w
  · obtain ⟨q,v,ev⟩ := init
    rw [In,fp,ev,List.mem_singleton] at hit
    subst q
    rw [wv,ev,H.graph.initial_value ev]
    obtain ⟨j,_,rfl⟩ := shared_byte hl
    simp only [Launches.prog,Option.bind_some,H.launches]
    rfl
  obtain ⟨_,_,_,_,_,_,_,_,_,ev,_⟩ := M x hx l hl w wr init hit
  rw [wv,acc?,ev]
  rfl

theorem no_blind (F : Frame H) (D : Domains H) (G : Setup H)
    (ht : t.1.val=1) (warp : t.2.2.val/32=15) (pres : H.Present t)
    (who : H.X.thOf w = some t) (ok : Proper H w)
    (co : H.X.co d w) (obj : (H.X.wv d).obj) : H.X.Reads w := by
  by_contra nr
  obtain ⟨wd,ww,l,hd,hw⟩ := H.ok.wf.co_wf _ _ co
  obtain ⟨_,_,_,ev,_,effect⟩ := observe F D G ht warp pres who


  rcases ok.blind ww nr hw with sp|⟨x,hl⟩
  · rcases effect.heap ht ev hw sp with ⟨_,_,_,_,_,e⟩|⟨_,e⟩ <;>
      exact nr (by rw [Reads,acc?,e]; rfl)
  have eq : t.2.1.val=x := by
    obtain ⟨_,_,rfl⟩ := shared_byte hl
    rcases ok.area _ hw with sp|sp|here|sp
    · simp only [H.graph.space,Launches.prog,Option.bind_some,H.launches] at sp
      cases sp
    · simp only [H.graph.space,Launches.prog,Option.bind_some,H.launches] at sp
      cases sp
    · obtain ⟨_,_,_,_,_,_,_,_,home,_⟩ := H.graph
      have dst := here.2
      simp only [originCta,ctaOf,ev,who,Option.map_some,Option.getD_some,
        H.cta_location,ht,home] at dst
      exact (Prod.mk.inj dst).2
    simp only [H.graph.space,Launches.prog,Option.bind_some,H.launches] at sp
    cases sp
  subst x
  cases obj.symm.trans (no_owed_mail D.mail (Tile.limits H ht).1 hl wd hd)

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.no_blind
