import Proofs.FA4.Allocator.Grant
import Proofs.Kit.Matrix.Handoff

/-! # Barrier 2 publishes the grant

The grant precedes the performing lane's release. Each slot load follows
its own barrier acquire. The same release path up to that acquire also
carries the grant of the cells before a lane's first Tensor Memory issue.
-/

namespace Lachesis.FA4.Allocator

open Lachesis.Front
open Protocol (At Label)
attribute [local irreducible] rectangle

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {d : KDecoded} {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t u : Thread ℓ} {c k i pc : Nat} {p : Point} {a a' : E} {l : Loc}
  {x x' : Access Loc Empty .thread} {v : Val} {r : StepOut Loc}

theorem grant_label (f : Profile ℓ runs) (ht : t.2.val/32 = 12) :
    Label f t ⟨0,0,558⟩ (.bar 2 416 true 0 t.2.val) := by
  simp [Label,siteAt,Site.entry,ht]

namespace Context

variable (H : Context d f G)
include H

theorem base (hi : ¬G.IsInit a) (ha : G.In a l) (hl : l ∈ slot c) : Handle f G c a :=
  locate_base H.trace H.full H.events.upTo (H.scope.base hi ha hl) ha hl

theorem start (ht : Lead c u) (hc : t.1.val = c)
    (hl : Label f t ⟨0,0,pc⟩ (.bar 2 416 true 0 t.2.val))
    (hp : f.reached t p) (hlt : (⟨0,0,pc⟩ : Point) < p) :
    f.reached u ⟨0,0,556⟩ ∧ ∃ q, At f G t ⟨0,0,pc⟩ 3 q ∧ G.tcgen05 q = false ∧
      ∀ {k a x}, Here f G u ⟨0,0,556⟩ k a x → ∃ s, Relation.ReflGen G.CarriedBy a s ∧ G.BasePath s q := by
  obtain ⟨hr,a,q,ha,hq,_,ho,hs,hplain,hend⟩ := H.flow.hand (w := .bar 2) (m := 1)
    hl rfl (prior_reached (H.labels.prior hl.role) hp hlt)
    (Fin.ext (ht.1.trans hc.symm)) (grant_label f ht.warp) (j := 0) (seat := u.2.val) rfl (by decide)
  obtain ⟨i,hi,hp⟩ := hr
  obtain ⟨j,hj,hj'⟩ := (H.trace.prior ht.warp).1.prior hi
    (show (⟨0,0,556⟩ : Point) < f.pos u i by rw [hp]; decide)
  have hpath := Exec.Obs.path H.admitted ho hs
  refine ⟨⟨j,lt_trans hj hi,hj'⟩,q,hq,hend,?_⟩
  intro k x op h
  have ha' : At f G u ⟨0,0,558⟩ 2 a := ha
  have hpo := (h.position H.events.upTo).po H.events.upTo ha' (by decide)
  obtain ⟨_,_,he⟩ := h
  exact hpath.po_acc hpo he hplain

theorem publish (hc : t.1.val = c) (ht : t.2.val/32 = 12)
    (ha : Here f G t ⟨0,0,559⟩ 0 a ⟨slot c,.read .weak .ret v⟩) :
    ∃ u : Thread ℓ, ∃ w, Lead c u ∧ Here f G u ⟨0,0,556⟩ 4 w ⟨slot c,.write .weak 0⟩ ∧
      w ≠ a ∧ G.Cause w a := by
  obtain ⟨u,hu⟩ := H.leader hc
  have hq := ha.position H.events.upTo
  obtain ⟨hr,q,hq',hs,hpath⟩ := H.start hu hc (grant_label f ht) hq.reached (by decide)
  obtain ⟨_,_,w,_,_,_,hw⟩ := H.grant hu hr
  obtain ⟨s,hws,hsq⟩ := hpath hw
  have hra : G.tcgen05 a = false := by obtain ⟨_,_,he⟩ := ha; simp [Exec.tcgen05,he]
  have hb : G.BaseCause w a :=
    ⟨s,a,hws,.refl,.single (hsq.trans (Exec.path_plain (hq'.po H.events.upTo hq (by decide)) (.inl hs) hra))⟩
  have hne : w ≠ a := by
    rintro rfl
    obtain ⟨_,_,h1⟩ := hw
    obtain ⟨_,_,h2⟩ := ha
    rw [h1] at h2
    simp at h2
  exact ⟨u,w,hu,hw,hne,hb.cause hne hw.proxy ha.proxy⟩

theorem value (hc : t.1.val = c) (ht : t.2.val/32 = 12)
    (ha : Here f G t ⟨0,0,559⟩ 0 a ⟨slot c,.read .weak .ret v⟩) : v = .num 0 := by
  obtain ⟨u,w,hu,hw,hne,hc'⟩ := H.publish hc ht ha
  have hn : ¬G.IsNc a := by
    obtain ⟨_,_,he⟩ := ha
    simp [Exec.IsNc,he]
  have hv : G.wv w = .num 0 := by
    obtain ⟨_,_,he⟩ := hw
    simp [Exec.wv,Exec.acc?,he]
  have hr : G.rv a = G.wv w := by
    apply H.admitted.read_last (ha.rd rfl) ha.ni hn (hw.wr rfl) hw.ni (hw.fp.trans ha.fp.symm)
      (.inr ⟨0,8,hv,fun l hl => by
        rw [ha.fp] at hl
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
        rw [H.events.space]
        rfl,Nat.two_pow_pos _⟩) hne hc'
    intro y l hy hi hy' hl _ hne
    rw [Exec.In,ha.fp] at hl
    cases H.base hi hy' (c := c) hl with
    | store hz he =>
      cases hz.unique hu
      exact (hne (H.same_take hz (.inr (.inr rfl)) (he.position H.events.upTo) (hw.position H.events.upTo))).elim
    | load _ _ he =>
      obtain ⟨_,_,he'⟩ := he
      simp [Exec.Writes,Exec.acc?,he',Op.writes] at hy
  obtain ⟨_,_,he⟩ := ha
  simpa [Exec.rv,Exec.acc?,he,Op.rv?] using hr.trans hv

/-- Every deallocation uses zero, including a candidate for the next step. -/
theorem zero (hb : Base runs t k) : k = 0 := by
  obtain ⟨v,j,hr,hl⟩ := hb
  obtain ⟨e,he⟩ := H.events.own_of (k := 0) (j := 0)
    (x := .acc ⟨slot t.1,.read .weak .ret v⟩) hr rfl
  have hi : ¬ G.IsInit e := by simp [Exec.IsInit,he]
  have ha : G.In e (shared t.1 280) := by rw [Exec.In,Exec.fp,he]; exact List.Mem.head _
  have hm : shared t.1 280 ∈ slot t.1 := List.Mem.head _
  cases H.base hi ha hm with
  | store _ hw =>
    obtain ⟨_,_,hew⟩ := hw
    cases he.symm.trans hew
  | load hc ht h =>
    have hv := H.value hc ht h
    obtain ⟨_,_,he'⟩ := h
    cases he.symm.trans he'
    subst v
    exact hl

end Context
end Lachesis.FA4.Allocator
