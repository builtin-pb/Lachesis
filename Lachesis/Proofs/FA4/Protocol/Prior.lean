import Proofs.FA4.Protocol.Seed

/-! # Predecessors of a present action on a word -/

namespace Lachesis.FA4.Protocol

open Lachesis.Front Lachesis.Exec.Protocol

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {p p' : Point} {s : Site} {w : Word} {m j k : Nat} {a q : E}

/-- Every returning record contains its own blocking acquire. -/
theorem Trace.acquire (ht : Trace d f) (he : f.reached t p) (hl : Label f t p s) (hs : s.returns = some (w,m)) :
    ∃ i fp cond v, i < (runs t).length ∧ f.pos t i = p ∧
      ownAt runs t i (match s with | .bar .. => 3 | _ => 1) 0 =
        some (.acc ⟨fp,.read (.strong .acquire .cta) (.wait cond) v⟩) := by
  obtain ⟨i,r,hr,hp,hrec⟩ := ht.record he hl
  have hi := (List.getElem?_eq_some_iff.mp hr).1
  cases s <;> simp only [Site.returns,Option.some.injEq,Prod.mk.injEq] at hs <;> try contradiction
  case wait =>
    obtain ⟨v,v',rfl⟩ := hrec
    exact ⟨i,_,_,v',hi,hp,by rw [ownAt,hr]; rfl⟩
  case bar id n wait j seat =>
    cases wait <;> try contradiction
    obtain ⟨_,_,_,_,v,_,rfl,_⟩ := hrec
    exact ⟨i,_,_,v,hi,hp,by rw [ownAt,hr]; rfl⟩

theorem Trace.waitAt (ht : Trace d f) (he : f.reached t p) (hl : Label f t p s) (hs : s.returns = some (w,m))
    (hx : (ℓ.prog d).Executes runs G) : ∃ q, WaitAt f G t p s q := by
  obtain ⟨i,_,_,_,hi,hp,hm⟩ := ht.acquire he hl hs
  obtain ⟨q,hq⟩ := hx.own_event hm
  exact ⟨q,i,_,hi,hp,hq⟩

theorem At.wait_before (ha : At f G t p k a) (ht : Trace d f) (hx : (ℓ.prog d).ExecutesUpTo runs G)
    (hl : Label f t p' s) (hs : s.returns = some (w,m)) (hp : p' < p) :
    ∃ q, WaitAt f G t p' s q ∧ G.Before q a := by
  obtain ⟨i,_,_,_,hi,he,hm⟩ := ht.acquire (prior_reached (ht.prior hl.role) ha.reached hp) hl hs
  obtain ⟨j,x,hj,hp',hev⟩ := ha
  have hlt : i < j := (f.lt hi hj).mp (by rw [he,hp']; exact hp)
  obtain ⟨q,hq⟩ := hx.acquire_before hev (.inl hlt) hm rfl rfl
  refine ⟨q,⟨i,_,hi,he,hq⟩,.single (.inl (.inl ⟨.inl ?_,hx.order hq hev (.inl hlt),.inl ?_⟩))⟩
  · simp [Exec.blocks,Exec.acc?,hq,Op.blocks]
  · simp [Exec.acq,Exec.acc?,hq,Op.acq]

theorem AtRecord.wait_before (ha : AtRecord f G t p a) (ht : Trace d f)
    (hx : (ℓ.prog d).ExecutesUpTo runs G) (hl : Label f t p' s) (hs : s.returns = some (w,m)) (hp : p' < p) :
    ∃ q, WaitAt f G t p' s q ∧ G.Before q a := by
  obtain ⟨x,k,he,hu⟩ := ha
  obtain ⟨q,hq,hbef⟩ := he.wait_before ht hx hl hs hp
  rcases hu with rfl | hu
  · exact ⟨q,hq,hbef⟩
  exact ⟨q,hq,hbef.tail (.inl (.inr (.inl hu)))⟩

theorem WaitAt.ordinary (ha : WaitAt f G t p s q) (hl : Label f t p s)
    (hs : s.returns = some (w,m)) (h : Context d f G) :
    G.tcgen05 q = false ∧ ¬G.IsInit q ∧ G.proxy q = .generic := by
  obtain ⟨_,ht⟩ := wait_info (keep := fun _ => True) (m := m) (w := w) (c := t.1)
    (q := q) h.trace h.cut h.admitted ⟨trivial,t,p,s,rfl,hl,hs,ha⟩
  rcases ht with ⟨_,⟨_,_,_,_,_,_,hq⟩⟩ | ⟨_,_,_,_,_,_,_,⟨_,_,_,_,_,_,hq⟩⟩
  all_goals exact ⟨by simp [Exec.tcgen05,hq],Exec.not_init_own hq,Exec.proxy_own hq⟩

theorem WaitAt.path (ha : WaitAt f G t p s q) (hl : Label f t p s) (hs : s.returns = some (w,m))
    {s' : Site} {w' m'} (ha' : WaitAt f G t p' s' a) (hl' : Label f t p' s')
    (hs' : s'.returns = some (w',m')) (h : Context d f G) (hp : p < p') :
    G.BasePath q a :=
  (Exec.CausalPo.ordinary (At.po ha h.cut.events ha' hp) (ha.ordinary hl hs h).1
    (ha'.ordinary hl' hs' h).1).base

end Lachesis.FA4.Protocol
