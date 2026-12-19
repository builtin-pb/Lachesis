import Proofs.FA4.Protocol.Placement
import Proofs.FA4.Protocol.Prior

/-!
# The return of the entry barrier

Every thread contributes a distinct seat. In particular the lane which
initializes the mbarriers contributes its own seat before the return, in
the admitted restriction as well as in a whole execution.
-/

namespace Lachesis.FA4.Protocol

open Lachesis.Front Lachesis.Exec.Protocol

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t u : Thread ℓ} {p p' : Point} {s s' : Site} {w : Word} {m j k b n : Nat} {a q z : E}
  {keep : Word → Prop} {c : Fin ℓ.nctas}

def Unique (f : Profile ℓ runs) (keep : Word → Prop) : Prop :=
  ∀ {t u : Thread ℓ} {p p' s s' w m j}, keep w → t.1 = u.1 →
    Label f t p s → s.sends = some (w,m,j) → Label f u p' s' → s'.sends = some (w,m,j) →
    t = u ∧ p = p'

theorem Context.rules (h : Context d f G) (hu : Unique f keep)
    (hw : ∀ c w, (plan f G keep).Active (c,w) → ∃ z, (plan f G keep).Word G (c,w) z)
    (hr : ∀ {c w m p a}, (plan f G keep).arr (c,w) (m+1) p a → (plan f G keep).Earlier G a →
      ∃ q, (plan f G keep).wait (c,w) (m+1) q ∧ G.Before q a)
    (hf : ∀ {c w j q}, (plan f G keep).wait (c,w) (j+2) q → w.mode.named = false →
      (plan f G keep).Earlier G q → ∀ p, p < w.mode.slots →
      ∃ a, (plan f G keep).arr (c,w) j p a ∧ G.Cause a q) :
    (plan f G keep).Rules G := by
  refine ⟨h.cut.events.finite_noninitial,fun x => x.2.mode_valid,fun x => hw x.1 x.2,
    fun ha => send_bounds ha,?_,fun ha hb => send_seat ha hb,?_,?_,?_,?_⟩
  · rintro x m p a a' ⟨hk,t,r,s,ht,hl,hs,ha⟩ ⟨_,u,r',s',hv,hl',hs',ha'⟩
    obtain ⟨rfl,rfl⟩ := hu hk (ht.trans hv.symm) hl hs hl' hs'
    cases hl.unique hl'
    exact ha.same_event ha' hl h.trace h.cut.events
  · rintro ⟨c,w⟩ _ _ _ ha
    exact (send_info h.trace h.cut.events ha).2
  · rintro ⟨c,w⟩ _ _ hq
    exact (wait_info h.trace h.cut h.admitted hq).2
  · rintro ⟨c,w⟩ _ _ _ ha; exact hr ha
  · rintro ⟨c,w⟩ _ _ hq; exact hf hq

def entryPlan (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) :=
  plan f G (· = .bar 0)

theorem Context.entry_rules (h : Context d f G) : (entryPlan f G).Rules G := by
  apply h.rules
  · intro t u p p' s s' w m j hk hc hl hs hl' hs'
    change w = .bar 0 at hk
    subst w
    obtain ⟨rfl,_,hj⟩ := hl.entry_send hs
    obtain ⟨rfl,_,hj'⟩ := hl'.entry_send hs'
    exact ⟨Prod.ext hc (Fin.ext (hj.symm.trans hj')),rfl⟩
  · intro c w ha
    obtain ⟨hk,_⟩ := active_touch ha
    change w = .bar 0 at hk
    subst w
    exact h.bar_word c (by decide : 0 < 16) rfl
  · rintro c w m j a ⟨hk,_,_,_,_,hl,hs,_⟩
    change w = .bar 0 at hk
    subst w
    cases (hl.entry_send hs).2.1
  · rintro c w j q ⟨hk,_⟩ hn
    change w = .bar 0 at hk
    subst w
    cases hn

theorem Context.entry_receives (h : Context d f G) (hq : At f G t entryPt 3 q) (hc : u.1 = t.1) :
    ∃ a, At f G u entryPt 2 a ∧ G.Sync a q := by
  have htu : t.2.val < 512 := by rw [← h.block]; exact t.2.isLt
  have huu : u.2.val < 512 := by rw [← h.block]; exact u.2.isLt
  have hw : (entryPlan f G).wait (t.1,.bar 0) 1 q := ⟨rfl,t,entryPt,_,rfl,Label.entry f t htu,rfl,hq⟩
  obtain ⟨a,⟨_,v,p,s,hv,hl,hs,ha⟩,_,_,hsync⟩ :=
    ((h.entry_rules.good h.admitted q).wait hw).reached 0 (by decide) u.2.val huu
  obtain ⟨rfl,_,he⟩ := hl.entry_send hs
  have heq : u = v := Prod.ext (hc.trans hv.symm) (Fin.ext he)
  subst v
  cases hl.unique (Label.entry f u huu)
  exact ⟨a,ha,hsync⟩

theorem Fresh.unique (hz : Fresh f G c b z) (hz' : Fresh f G c b a) (h : Context d f G) : z = a := by
  obtain ⟨_,_,_,hc,hl,hz⟩ := hz
  obtain ⟨_,_,_,hc',hl',hz'⟩ := hz'
  obtain ⟨rfl,rfl⟩ := hl.init_unique hl' (hc.trans hc'.symm)
  obtain ⟨i,r,hr,hp,hrec⟩ := h.trace.record hz.reached hl
  obtain ⟨_,_,rfl⟩ := hrec
  exact hz.same_event hz' h.cut.events hr hp rfl

theorem Context.entry_init (h : Context d f G) (hq : At f G t entryPt 3 q)
    (hw : (Word.mb b).Valid) : ∃ z, Fresh f G t.1 b z ∧ G.BasePath z q := by
  obtain ⟨u,p,hc,hl,hp⟩ := init_exists f t.1 h.block hw
  obtain ⟨a,ha,hsync⟩ := h.entry_receives hq hc
  have hlt : u.2.val < 512 := by rw [← h.block]; exact u.2.isLt
  have he := Label.entry f u hlt
  obtain ⟨i,_,hr,hi,hrec⟩ := h.trace.record (At.reached ha) he
  obtain ⟨_,_,_,_,_,_,rfl,_⟩ := hrec
  have hev := ha.single h.cut.events hr hi (by rfl)
  obtain ⟨j,_,hr',hj,hrec'⟩ := h.trace.record (prior_reached (h.trace.prior hl.role) ha.reached hp) hl
  obtain ⟨n,_,rfl⟩ := hrec'
  have hi' := (List.getElem?_eq_some_iff.mp hr).1
  have hj' := (List.getElem?_eq_some_iff.mp hr').1
  have hji := (f.lt hj' hi').mp (by rw [hi,hj]; exact hp)
  have hm : ownAt runs u j 0 0 = some (.acc ⟨mbFp u.1.val b,.fresh n⟩) := by rw [ownAt,hr']; rfl
  obtain ⟨z,hz⟩ := h.cut.earlier hev (by simp [Exec.obj,Exec.acc?,hev,Op.obj,Upd.obj])
    (by simp [Exec.Reads,Exec.acc?,hev,Op.reads]) (.inl hji) hm
  have htq : t.2.val < 512 := by rw [← h.block]; exact t.2.isLt
  obtain ⟨iq,_,hrq,hiq,hrecq⟩ := h.trace.record (At.reached hq) (Label.entry f t htq)
  obtain ⟨_,_,_,_,_,_,rfl,_⟩ := hrecq
  have hevq := hq.single h.cut.events hrq hiq (by rfl)
  exact ⟨z,⟨u,p,_,hc,hl,⟨j,_,hj',hj,hz⟩⟩,
    (h.cut.events.access_order hz hev (.inl hji)).base.trans
      (hsync.base (by simp [Exec.IsRestrictedFence,hev]) (by simp [Exec.IsRestrictedFence,hevq]))⟩

end Lachesis.FA4.Protocol
