import Kernels.FA4Backward.Post.SafeSpill
import Kernels.FA4Backward.Pre.SafeValidity

/-! # A converter's private data are ordinary shared bytes

A spill cannot overwrite a synchronization object. Its only possible
coherence predecessor is the initial byte. A reload has
an actual spill as its source even in a prefix. -/

namespace Lachesis.Backward.Post
open Front Exec Setup Script

variable {S : Launches} {D : Setup S} {x : Grad} {t : S.Thread} {H : History S}
    {e : H.E} {l : Place}

private theorem placed (h : Active D x t) (ok : H.Sound) (ev : SharedEvent H e x t l)
    (hit : H.X.In e l) (atL : ∃ p, l = (some t.1.val,
      .byte sharedName (some (block t,none)) p)) :
    SimpleAccess.PlaceOK H e l := by
  refine .inr ⟨.inr ev.space,?_,fun _ => ⟨?_,?_,?_⟩⟩
  · intro wr
    cases ev with
    | load _ _ _ _ _ _ read _ => simp [Writes,acc?,read,Op.writes] at wr
    | spill _ _ _ z _ _ write _ => exact ⟨z,by simp [wv,acc?,write]⟩
  · obtain ⟨p,rfl⟩ := atL
    obtain ⟨_,_,_,_,_,_,_,_,home,_⟩ := H.graph
    cases ev with
    | load _ _ _ _ _ _ he _ | spill _ _ _ _ _ _ he _ =>
      rw [originCta,he,H.graph.own_cta he,home]; rfl
  · intro w rf
    obtain ⟨_,_,_,_,_,_,_,_,write⟩ := ev.source h ok rf
    simp [wv,acc?,write,Val.obj]
  intro w co hw
  obtain ⟨p,rfl⟩ := atL
  obtain ⟨wr,we,_⟩ := H.ok.wf.co_wf w e co
  by_cases init : H.X.IsInit w
  · obtain ⟨z,v,he⟩ := init
    simp only [In,fp,he,List.mem_singleton] at hw
    subst z
    rw [wv,he,H.graph.initial_value he]
    change (((some t.1.val).bind (S.launches[·]?)).elim Val.leftover
      (fun g => g.ℓ.init g.d (.byte sharedName (some (block t,none)) p))).obj = false
    rw [Option.bind_some,List.getElem?_eq_getElem t.1.isLt]; rfl
  have ne : ¬H.X.IsInit e := by
    cases ev with
    | load _ _ _ _ _ _ he _ | spill _ _ _ _ _ _ he _ => exact not_init_own he
  rw [h.launch] at hw hit
  obtain rfl := shared_unique D ok wr we init ne (x:=x) hw hit
  exact (H.ok.wf.co_irrefl _ co).elim

theorem Active.placed (h : Active D x t) (ok : H.Sound) (who : H.X.thOf e = some t)
    (l : Place) (hi : H.X.In e l) : SimpleAccess.PlaceOK H e l := by
  rcases h.events ok who hi with aux|shared|heap
  · exact .inl aux
  · apply Post.placed h ok shared hi
    cases shared with
    | load _ _ _ _ _ _ _ mem | spill _ _ _ _ _ _ _ mem =>
      obtain ⟨_,_,rfl⟩ := shared_mem.mp mem
      exact ⟨_,rfl⟩
  exact SimpleAccess.heap heap hi

end Lachesis.Backward.Post
#print axioms Lachesis.Backward.Post.Active.placed
