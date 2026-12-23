import Proofs.FA4.Matrix.Classify
import Proofs.FA4.Protocol.Points
import Proofs.Kit.Matrix.Handoff

/-!
# Reading the matrix trace at a synchronization point
-/

namespace Lachesis.FA4.Matrix

open Lachesis.Front
open Protocol (At Label)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t u : Thread ℓ} {p q : Point} {e i e' i' : E} {c k : Nat}

/-- The projections used in the cell proof. -/
structure Execution (d : KDecoded) (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) : Prop where
  threads : ℓ.nthreads = 512
  events : (ℓ.prog d).Executes runs G
  admitted : G.Admitted
  matrix : Trace d f
  labels : Protocol.Trace d f
  flow : Protocol.Flow f G
  sync : ∀ {t u : Thread ℓ} {p : Point}, f.reached t p → marker p.pc = some .sync →
    u.1 = t.1 → u.2.val/32 = t.2.val/32 →
    ∃ a q, At f G u p 0 a ∧ At f G t p 1 q ∧ G.BasePath a q ∧ G.tcgen05 a = false ∧
      G.tcgen05 q = false

theorem transferAt.not_multiply {w : Bool} (h : transferAt ℓ t p) : ¬multiplyAt ℓ t w p := by
  obtain ⟨_,_,⟨op,g,j⟩,_,hv,-⟩ := h.site
  rintro ⟨-,hw,-⟩
  cases op <;> simp [Lane.valid] at hv <;> omega

namespace Execution

variable (H : Execution d f G)

include H

theorem of_cta (t : Thread ℓ) (m : Nat) (hm : m < 512) : ∃ u : Thread ℓ, u.1 = t.1 ∧ u.2.val = m :=
  ⟨(t.1,⟨m,by rwa [H.threads]⟩),rfl,rfl⟩

theorem engine (ht : t.1.val = c) : ∃ u, Engine f c u := by
  obtain ⟨t',h1,h2⟩ := H.of_cta t 384 (by decide)
  obtain ⟨u,⟨h1',h2',hw⟩,-⟩ := f.unique t'
  exact ⟨u,by rw [h1',h1,ht],by rw [h2',h2],hw⟩

theorem serial (hx : Touch f G t p i e) (hy : Touch f G t q i' e') :
    i = i' ∨ G.po i i' ∨ G.po i' i := by
  rcases Point.trichotomy p q with h | rfl | h
  · exact .inr (.inl (At.po hx.1 H.events.upTo hy.1 h))
  · left
    obtain ⟨n,x,hn,rfl,he⟩ := hx.1
    obtain ⟨m,y,hm,hp,he'⟩ := hy.1
    obtain rfl := f.inj hm hn hp
    have hr := List.getElem?_eq_getElem hm
    have h0 : ∃ a, ((runs t)[m].own[0]?) = some [a] := by
      rcases H.matrix.record hr hx.active with ⟨-,h⟩ | ⟨-,⟨_,_,_,h⟩,-⟩
      · rw [h.1]; exact ⟨_,rfl⟩
      · rw [h]; exact ⟨_,rfl⟩
    obtain ⟨a,ha⟩ := h0
    obtain ⟨name,hinj,_,hnm,-⟩ := H.events
    have hname {z : E} {v : Ev Loc} (hz : G.ev z = .own t (t,m) 0 v) :
        name z = .own t m 0 0 := by
      obtain ⟨m',j,he,hj,ho⟩ := Prog.own_name hnm hz
      obtain ⟨-,rfl⟩ := Prod.mk.inj he
      rw [ownAt,hr,Option.bind_some,ha,Option.bind_some] at ho
      cases j with
      | zero => exact hj
      | succ _ => simp at ho
    exact hinj ((hname he).trans (hname he').symm)
  · exact .inr (.inr (At.po hy.1 H.events.upTo hx.1 h))

theorem marked {m : Marker} (hr : f.reached t p) (hm : marker p.pc = some m) :
    ∃ n r, (runs t)[n]? = some r ∧ f.pos t n = p ∧ m.record ℓ d t p r := by
  obtain ⟨n,hn,rfl⟩ := hr
  have he := List.getElem?_eq_getElem hn
  exact ⟨_,_,he,rfl,H.matrix.mark he hm⟩

theorem fence {m : Marker} {z : Fence} (hf : m = .after ∧ z = .tcAfter ∨ m = .before ∧ z = .tcBefore)
    (hr : f.reached t p) (hm : marker p.pc = some m) :
    ∃ a n, At f G t p 0 a ∧ G.ev a = .own t (t,n) 0 (.fence z) := by
  obtain ⟨n,r,h,he,her⟩ := H.marked hr hm
  have h' : r = ⟨[[.fence z]],[]⟩ := by rcases hf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact her
  subst r
  obtain ⟨a,ha⟩ := H.events.own_of (k := 0) (j := 0) (x := .fence z) h rfl
  exact ⟨a,n,⟨n,_,(List.getElem?_eq_some_iff.mp h).1,he,ha⟩,ha⟩

theorem tcWait {w : Bool} (hr : f.reached t p) (hm : marker p.pc = some (.wait w)) :
    ∃ a n, At f G t p 2 a ∧ G.ev a = .own t (t,n) 2 (.asyncWait (.tc w)) := by
  obtain ⟨n,r,h,he,s,mt,rfl⟩ := H.marked hr hm
  obtain ⟨a,ha⟩ := H.events.own_of (k := 2) (j := 0) (x := .asyncWait (.tc w)) h rfl
  exact ⟨a,n,⟨n,_,(List.getElem?_eq_some_iff.mp h).1,he,ha⟩,ha⟩

theorem commit {a m : Nat} (hl : Label f t p (.commit a m)) (hp : At f G t p 0 e) :
    G.asyncOp e = some .commit := by
  obtain ⟨n,x,_,rfl,he⟩ := hp
  obtain ⟨n',j,r,hn,hr,hx⟩ := H.events.upTo.own_at he
  obtain ⟨-,rfl⟩ := Prod.mk.inj hn
  have h := H.labels.records hr
  rw [hl.role] at h
  obtain ⟨v,rfl⟩ := h
  obtain ⟨-,-,rfl⟩ := (StepOut.own_one _ _ _ _).mp hx
  simp [Exec.asyncOp,he]

end Execution

end Lachesis.FA4.Matrix
