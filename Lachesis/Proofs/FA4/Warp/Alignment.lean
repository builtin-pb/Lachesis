import Proofs.FA4.Profile
import Proofs.FA4.Warp.Facts
import Proofs.Kit.Warp.Order

/-!
# Alignment of selected meeting points within a warp

Each lane meets at the same site for a given meeting count. For a site that the warp
cannot skip, it therefore also meets in the same loop iteration. The proof works for
any selection of such sites, without numbering all the other meetings.
-/

namespace Lachesis.FA4

open Lachesis.Front Lachesis.Warp

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {S : Nat → Prop}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {D : E → Prop}

structure WarpPoints (d : KDecoded) (f : Profile ℓ runs) (S : Nat → Prop) : Prop where
  sites : ∀ {t i k j l o ins}, ownAt runs t i k j = some (.meet l o ins) → (f.pos t i).pc = o.site
  mark : ∀ {t i}, i < (runs t).length → S (f.pos t i).pc → ∃ l, Visit (runs t) i l
  prior : ∀ {t u : Thread ℓ} {p}, f.reached t p → S p.pc →
    u.1 = t.1 → u.2.val / 32 = t.2.val / 32 → f.Prior d u p

namespace WarpPoints

theorem same (h : WarpPoints d f S) (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hr : (ℓ.prog d).Runs runs) (hP : Inputs ℓ d runs)
    {c w m : Nat} {t u : Thread ℓ} {i j : Nat}
    (hi : Visit (runs t) i (.meet c w m)) (hj : Visit (runs u) j (.meet c w m))
    (hs : S (f.pos t i).pc) : f.pos t i = f.pos u j := by
  induction m using Nat.strong_induction_on generalizing t u i j with
  | _ m ih =>
    have no_lt : ∀ {t u : Thread ℓ} {i j : Nat},
        Visit (runs t) i (.meet c w m) → Visit (runs u) j (.meet c w m) →
        S (f.pos t i).pc → f.pos t i < f.pos u j → False := by
      intro t u i j hi hj hs hlt
      obtain ⟨ht1, ht2⟩ := hi.location hr
      obtain ⟨hu1, hu2⟩ := hj.location hr
      obtain ⟨j', hj', hp⟩ := (h.prior (u := u) ⟨i, hi.length, rfl⟩ hs
        (Fin.ext (by omega)) (by omega)).prior hj.length hlt
      have hjl := lt_trans hj' hj.length
      have hs' : S (f.pos u j').pc := hp.symm ▸ hs
      obtain ⟨l, h'⟩ := h.mark hjl hs'
      obtain ⟨n, hn, rfl⟩ := hj.before hr hj' h'
      obtain ⟨i', hi', h''⟩ := hi.prior hr hn
      have hpos := ih n hn h' h'' hs'
      have heq := f.inj hi.length (lt_trans hi' hi.length) (hp.symm.trans hpos)
      omega
    obtain ⟨k, q, o, ins, hown⟩ := hi.at_event
    obtain ⟨k', q', o', ins', hown'⟩ := hj.at_event
    obtain ⟨-, -, -, -, C, hok⟩ := warp_facts hd
    have hsame : (f.pos u j).pc = (f.pos t i).pc := by
      rw [h.sites hown', h.sites hown, (meet_sites hok (warp_block hd hc) hr hP hown hown').1]
    rcases Point.trichotomy (f.pos t i) (f.pos u j) with hl | he | hg
    · exact (no_lt hi hj hs hl).elim
    · exact he
    · exact (no_lt hj hi (hsame.symm ▸ hs) hg).elim

/-- Every lane has an arrival at the same point as the returned rendezvous wait,
and the wait reads that arrival or a coherence-successor. -/
theorem member (h : WarpPoints d f S) (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hr : (ℓ.prog d).Runs runs) (hP : Inputs ℓ d runs)
    (hx : (ℓ.prog d).ExecutesUpTo runs G) (hcov : Covered runs G) (ha : G.Admitted)
    {t u : Thread ℓ} {i k c w m : Nat} {b : E} {sem v}
    (hb : G.ev b = .own t (t,i) k (.acc ⟨[.meet c w m], .read sem (.wait (.reached 32)) v⟩))
    (hs : S (f.pos t i).pc) (hu : u.1 = t.1) (hw : u.2.val / 32 = t.2.val / 32) :
    ∃ j a k' s x, j < (runs u).length ∧ f.pos u j = f.pos t i ∧
      G.ev a = .own u (u,j) k' (.acc ⟨[.meet c w m], .rmw s .rendezvousArrive none x⟩) ∧
      ∃ z, G.Arrival (.meet c w m) z ∧ G.rf z (.meet c w m) b ∧ (a = z ∨ G.co a z) := by
  have hi := visit_wait hr hx hb
  obtain ⟨ht1, ht2⟩ := hi.location hr
  obtain ⟨z, hz, hrf, a, ⟨j, k', s, x, he, k0, o, ins, hm⟩, hco⟩ :=
    joined (full_warps hd hc) hr.later hx hcov ha hb (u := u) (by rw [hu, ht1]) (hw.trans ht2)
  have hj := visit hm
  exact ⟨j, a, k', s, x, hj.length, (h.same hd hc hr hP hi hj hs).symm, he, z, hz, hrf, hco⟩

/-- In a stall, the peer arrival is itself done. -/
theorem grant (h : WarpPoints d f S) (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hr : (ℓ.prog d).Runs runs) (hP : Inputs ℓ d runs)
    (hx : (ℓ.prog d).Executes runs G) (hh : G.HangAt D)
    {t u : Thread ℓ} {i k c w m : Nat} {b : E} {sem v}
    (hb : G.ev b = .own t (t,i) k (.acc ⟨[.meet c w m], .read sem (.wait (.reached 32)) v⟩))
    (hD : D b) (hs : S (f.pos t i).pc) (hu : u.1 = t.1) (hw : u.2.val / 32 = t.2.val / 32) :
    ∃ j a k' s x, j < (runs u).length ∧ f.pos u j = f.pos t i ∧ D a ∧
      G.ev a = .own u (u,j) k' (.acc ⟨[.meet c w m], .rmw s .rendezvousArrive none x⟩) := by
  classical
  obtain ⟨H, hp, ha, _⟩ := hh.2.2.2.2.2
  obtain ⟨j, a, k', s, x, hj, he, hev, _⟩ :=
    h.member hd hc hr hP (hx.performs (hx.before hh) hp) (covered_restrict hx (hx.before hh) hp) ha
      (b := ⟨b, hD⟩) (hp.own hb) hs hu hw
  exact ⟨j, a.val, k', s, x, hj, he, a.property, hp.own_iff.1 hev⟩

end WarpPoints

end Lachesis.FA4
