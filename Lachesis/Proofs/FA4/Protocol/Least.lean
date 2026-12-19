import Proofs.FA4.Protocol.Supply
import Proofs.FA4.Protocol.Prior

/-!
# The trace up to a least pending wait

If a thread has performed everything it emitted, it has reached exit.
Otherwise its first pending event cuts the trace. All obligatory sites
ranked before the least wait across threads have been reached and their
corresponding events performed.
-/

namespace Lachesis.FA4.Protocol

open Lachesis.Front

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t u : Thread ℓ} {p p' : Point} {s : Site} {k k' : Nat} {a q : E}
  {D : E → Prop} {rank : E → Nat}

def Ended (d : KDecoded) (runs : Thread ℓ → List (StepOut Loc))
    (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (D : E → Prop) : Prop :=
  ∀ t, (∀ e, G.thOf e = some t → D e) →
    ∃ σ, Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) σ ∧ Exited ((ℓ.prog d).env t) σ

structure Least (d : KDecoded) (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E)
    (D : E → Prop) (rank : E → Nat) (q : E) : Prop where
  trace : Trace d f
  executes : (ℓ.prog d).Executes runs G
  ended : Ended d runs G D
  hang : G.HangAt D
  ranked : Ranked f G rank
  waits : G.WaitsAt D q
  least : ∀ e, G.WaitsAt D e → rank q ≤ rank e

theorem At.of_thread (f : Profile ℓ runs) (hx : (ℓ.prog d).ExecutesUpTo runs G)
    (ht : G.IsThread a) : ∃ t p k, At f G t p k a := by
  obtain ⟨t,_,k,_,he⟩ := ht
  obtain ⟨_,_,_,rfl,hr,_⟩ := hx.own_at he
  exact ⟨t,_,k,_,_,(List.getElem?_eq_some_iff.mp hr).1,rfl,he⟩

theorem At.thread (ha : At f G t p k a) : G.thOf a = some t := by
  obtain ⟨_,_,_,_,he⟩ := ha
  simp [Exec.thOf,he]

theorem At.order (ha : At f G t p k a) (hx : (ℓ.prog d).ExecutesUpTo runs G)
    (hq : At f G u p' k' q) (hp : G.po a q) : t = u ∧ (p < p' ∨ p = p' ∧ k < k') := by
  obtain ⟨_,_,hi,rfl,he⟩ := ha
  obtain ⟨_,_,hi',rfl,he'⟩ := hq
  obtain ⟨rfl,h|⟨rfl,h⟩⟩ := hx.po_at hp he he'
  · exact ⟨rfl,.inl (f.mono hi' h)⟩
  · exact ⟨rfl,.inr ⟨rfl,h⟩⟩

theorem Least.done (h : Least d f G D rank q) (ha : At f G t p k a) (hlt : rank a < rank q) :
    D a := by
  by_contra hn
  have hh := ha
  obtain ⟨_,_,_,_,hev⟩ := hh
  obtain ⟨e,hw,he'⟩ := h.hang.2.2.2.1 a ⟨_,_,_,_,hev⟩ hn
  rcases he' with rfl|hpo
  · exact hlt.not_ge (h.least _ hw)
  obtain ⟨u,p',k',he⟩ := At.of_thread f h.executes.upTo hw.thread
  obtain ⟨rfl,hle⟩ := he.order h.executes.upTo ha hpo
  exact (h.least _ hw).not_gt (lt_trans (Ranked.before h.ranked he ha rfl rfl hle) hlt)

theorem Least.delta (h : Least d f G D rank q) (t : Thread ℓ) :
    (∃ σ, Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) σ ∧ Exited ((ℓ.prog d).env t) σ) ∨
    ∃ p k a, At f G t p k a ∧ G.WaitsAt D a := by
  by_cases he : ∀ e, G.thOf e = some t → D e
  · exact .inl (h.ended t he)
  push Not at he
  obtain ⟨e,ht,hn⟩ := he
  have thread : ∃ u, G.IsThread u ∧ G.thOf u = some t ∧ ¬D u := by
    cases h' : G.ev e with
    | init => simp [Exec.thOf,h'] at ht
    | own => exact ⟨e,⟨_,_,_,_,h'⟩,ht,hn⟩
    | unit i _ =>
      cases hi : G.ev i <;> simp [Exec.thOf,h',hi] at ht
      exact ⟨i,⟨_,_,_,_,hi⟩,by simp [Exec.thOf,hi,ht],
        fun hd => hn (h.hang.2.2.1 e i hd (by simp [Exec.issueOf,h']))⟩
  obtain ⟨e,ht',ht,hn⟩ := thread
  obtain ⟨u,p,k,ha⟩ := At.of_thread f h.executes.upTo ht'
  have htu := Option.some.inj (ht.symm.trans ha.thread)
  subst u
  obtain ⟨b,hw,hb⟩ := h.hang.2.2.2.1 e ht' hn
  rcases hb with rfl | hp
  · exact .inr ⟨_,_,_,ha,hw⟩
  obtain ⟨_,_,_,hb⟩ := At.of_thread f h.executes.upTo hw.thread
  cases (hb.order h.executes.upTo ha hp).1
  exact .inr ⟨_,_,_,hb,hw⟩

theorem Least.reached (h : Least d f G D rank q) (hq : At f G t p k q)
    (hc : u.1 = t.1) (hl : Label f u p' s)
    (hr : Earlier (passes ℓ u.1.val) (keys ℓ) (u.2.val/32) p' k' (t.2.val/32) p k) :
    f.reached u p' := by
  have prior := h.trace.prior hl.role
  rcases h.delta u with ⟨_,hrun,hex⟩ | ⟨r,j,a,ha,hw⟩
  · exact prior.exit hrun hex
  rcases Point.trichotomy p' r with hlt | rfl | hlt
  · exact prior_reached prior ha.reached hlt
  · exact ha.reached
  exact ((h.least a hw).not_gt (h.ranked ha hq hc ((Earlier.local_lt _ _ _ (.inl hlt)).trans hr))).elim

theorem Slot.exists_lane (f : Profile ℓ runs) (c : Fin ℓ.nctas)
    (ht : ℓ.nthreads = 512) {x : Slot} (hv : x.Valid) :
    ∃ u : Thread ℓ, ∃ p, u.1 = c ∧ x.Fits u.2.val (f.wins u) p := by
  cases x with
  | lane t p =>
    exact ⟨(c,⟨t,by rw [ht]; exact hv⟩),p,rfl,rfl,rfl⟩
  | elect warp p =>
    change warp < 16 at hv
    obtain ⟨u,⟨hc,hu,hw⟩,_⟩ := f.unique (c,⟨32*warp,by omega⟩)
    change u.2.val/32 = 32*warp/32 at hu
    exact ⟨u,p,hc,by omega,hw,rfl⟩

end Lachesis.FA4.Protocol
