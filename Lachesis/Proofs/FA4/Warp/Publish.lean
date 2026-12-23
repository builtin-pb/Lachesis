import Proofs.FA4.Warp.Alignment
import Proofs.FA4.Protocol.Trace

/-! Ordered warp rendezvous publishes every lane’s preceding hand-off to the elected lane. -/

namespace Lachesis.FA4

open Lachesis.Front Lachesis.Warp

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {S : Nat → Prop}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}

namespace WarpPoints

theorem publish (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hr : (ℓ.prog d).Runs runs) (hP : Inputs ℓ d runs)
    (hx : (ℓ.prog d).Executes runs G) (ha : G.Admitted)
    (sites : ∀ {t i k j l o ins}, ownAt runs t i k j = some (.meet l o ins) → (f.pos t i).pc = o.site)
    (records : ∀ {t i r}, (runs t)[i]? = some r → S (f.pos t i).pc →
      ∃ s mt, s.pc = (f.pos t i).pc ∧ r = ⟨syncEvs (ℓ.env d t.1 t.2) s 0 true mt, []⟩)
    (prior : ∀ {t u : Thread ℓ} {p}, f.reached t p → S p.pc →
      u.1 = t.1 → u.2.val / 32 = t.2.val / 32 → f.Prior d u p)
    {t u : Thread ℓ} {p : Point} (hp : f.reached t p) (hs : S p.pc)
    (hu : u.1 = t.1) (hw : u.2.val / 32 = t.2.val / 32) :
    ∃ a q, Protocol.At f G u p 0 a ∧ Protocol.At f G t p 1 q ∧
      G.BasePath a q ∧ G.tcgen05 a = false ∧ G.tcgen05 q = false := by
  have h : WarpPoints d f S := by
    refine ⟨sites, ?_, prior⟩
    intro t i hi hs
    have hri := List.getElem?_eq_getElem hi
    obtain ⟨s, mt, _, he⟩ := records hri hs
    exact ⟨_, _, hri, ⟨s.pc, 0⟩, mt.1, 0, 0, by rw [he]; rfl⟩
  obtain ⟨i, hi, rfl⟩ := hp
  have hri := List.getElem?_eq_getElem hi
  obtain ⟨s, mt, _, he⟩ := records hri hs
  have hpeers : (ℓ.env d t.1 t.2).peers = 32 := peers (d := d) (full_warps hd hc) t
  have hwait : ownAt runs t i 1 0 = some (.acc ⟨[.meet t.1 (t.2.val / 32) s.meets],
      .read (.strong .acquire .cta) (.wait (.reached 32)) mt.2.2⟩) := by
    simp only [ownAt, hri, Option.bind_some, he, syncEvs, hpeers]
    rfl
  obtain ⟨q, hq⟩ := hx.own_event hwait
  obtain ⟨j, a, k, sem, v, hj, hpos, hA, z, hz, hrf, hco⟩ :=
    h.member hd hc hr hP hx.upTo (covered hx) ha hq hs hu hw
  obtain ⟨j', b, r, hj', hrj, hstage⟩ := hx.upTo.own_at hA
  obtain rfl : j = j' := (Prod.mk.inj hj').2
  obtain ⟨s', mt', _, hrec⟩ := records hrj (by rw [hpos]; exact hs)
  have hk : k = 0 ∧ sem = .strong (.relaxed, .release) .cta := by
    rcases k with _ | _ | k <;> rcases b with _ | _ | b <;> simp [hrec, syncEvs, meetEv] at hstage
    exact ⟨rfl, hstage.2.1.symm⟩
  obtain ⟨rfl, rfl⟩ := hk
  exact ⟨a, q, ⟨j, _, hj, hpos, hA⟩, ⟨i, _, hi, rfl, hq⟩,
    ordered hr hx.upTo ha hA hq hu hz hrf hco, by simp [Exec.tcgen05, hA], by simp [Exec.tcgen05, hq]⟩

end WarpPoints

end Lachesis.FA4
