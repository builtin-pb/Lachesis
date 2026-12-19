import Proofs.FA4.Protocol.Chain
import Proofs.Kit.Protocol.Last

/-! # A stalled parity waiter rules out one seat of the next phase -/

namespace Lachesis.FA4.Protocol

open Lachesis.Front Lachesis.Exec.Protocol

private theorem arrive_word {n k t b m j : Nat} {wins : Bool} {p : Point}
    (hl : siteAt n k t wins p = some (.arrive b m j)) :
    b = 96 ∨ b = 104 ∨ b = 112 ∨ b = 120 ∨ 192 ≤ b ∧ b < 240 := by
  simp only [siteAt,Site.tile] at hl
  split_ifs at hl <;> first
    | simp only [Site.entry] at hl
    | simp only [Site.loader] at hl
    | simp only [Site.mma] at hl
    | simp only [Site.softmax] at hl
    | simp only [Site.correction] at hl
    | simp only [Site.epilogue] at hl
    | simp only [Site.drain] at hl
  all_goals split at hl <;> first | (split at hl <;> cases hl) | cases hl
  all_goals omega

theorem elected {n k t m j warp : Nat} {wins : Bool} {p q : Point} {s : Site} {w : Word}
    (hl : siteAt n k t wins p = some s) (hs : s.sends = some (w,m,j))
    (hx : slot n k w m j = .elect warp q) : s.elected := by
  cases s <;> simp [Site.sends] at hs <;> obtain ⟨rfl,rfl,rfl⟩ := hs
  case arrive b m j =>
    rcases arrive_word hl with rfl | rfl | rfl | rfl | hb
    · simp [slot,sumSlot] at hx; split at hx <;> contradiction
    · simp [slot,sumSlot] at hx; split at hx <;> contradiction
    · rfl
    · rfl
    · simp [slot,show b ≠ 0 by omega,show b ≠ 8 by omega,show ¬b < 32 by omega,
        show ¬b < 56 by omega,show ¬b < 80 by omega,show ¬b < 128 by omega,
        show ¬b < 160 by omega,corrSlot] at hx
      split_ifs at hx
  case bar =>
    simp only [slot,namedSlot] at hx
    split_ifs at hx
  all_goals rfl

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {D : E → Prop} {H : Exec (ids (Thread ℓ) Nat Nat Loc) {e // D e}}
  {t : Thread ℓ} {p : Point} {s : Site} {m b k : Nat} {q : E} {a : {e // D e}} {x : Slot}

theorem At.lift (ha : At f H t p k a) (hp : G.RestrictsTo D H) : At f G t p k a.val := by
  obtain ⟨i,y,hi,he,h⟩ := ha
  exact ⟨_,_,hi,he,hp.own_iff.mp h⟩

theorem SendAt.lift (ha : SendAt f H t p s a) (hp : G.RestrictsTo D H) :
    SendAt f G t p s a.val := by
  cases s <;> try exact At.lift ha hp
  all_goals
    obtain ⟨e,he,hi,ho,hm⟩ := ha
    obtain ⟨y,hy⟩ := Exec.unitOf_some hi
    have hg := hp.1 a
    rw [hy] at hg
    simp only [Event.mapE] at hg
    obtain ⟨fp,op⟩ := y
    cases op <;> simp [Exec.mbUpdate,Exec.upd?,Exec.acc?,hy] at hm
    exact ⟨e.val,he.lift hp,by simp [Exec.issueOf,← hg],
      by simpa [Exec.obj,Exec.acc?,Op.obj,hy,← hg] using ho,
      by simpa [Exec.mbUpdate,Exec.upd?,Exec.acc?,← hg] using hm⟩

theorem WaitAt.unique (hq : WaitAt f G t p s q) {r : E} (hr : WaitAt f G t p s r)
    (ht : Trace d f) (hx : (ℓ.prog d).ExecutesUpTo runs G) (hl : Label f t p s)
    {w} (hs : s.returns = some (w,m)) : q = r := by
  obtain ⟨i,_,hi,hp,hrec⟩ := ht.record hq.reached hl
  cases s <;> simp only [Site.returns] at hs <;> try contradiction
  case wait =>
    obtain ⟨_,_,rfl⟩ := hrec
    exact At.same_event hq hr hx hi hp rfl
  case bar id n wait m seat =>
    cases wait <;> try contradiction
    obtain ⟨_,_,_,_,_,_,rfl,_⟩ := hrec
    exact At.same_event hq hr hx hi hp rfl

theorem Present.guarded (ha : Present f H t.1 x a) (hg : Guards t.2.val p x)
    (h : Context d f H) (hx : (ℓ.prog d).ExecutesUpTo runs G) (hp : G.RestrictsTo D H)
    (he : ElectedPrior f G D) (hl : Label f t p (.wait b m)) (hq : WaitAt f G t p (.wait b m) q) : D q := by
  obtain ⟨u,r,s,w,j,k,hc,hl',hs,hsend,heq⟩ := ha
  have hx' := (fits (keys_range ℓ).1 hl').get hs
  rw [hc,← heq] at hx'
  cases x with
  | lane t' r' =>
    obtain ⟨rfl,hpr⟩ := hg
    obtain ⟨ht,rfl⟩ := hx'
    have htu : u = t := Prod.ext hc (Fin.ext ht)
    subst u
    obtain ⟨q',hq',_⟩ := hsend.atRecord.wait_before h.trace h.cut.events hl rfl hpr
    have eq := hq.unique (At.lift hq' hp) h.trace hx hl rfl
    exact eq.symm ▸ q'.property
  | elect warp r' =>
    obtain ⟨hw,hpr⟩ := hg
    obtain ⟨ht,_,rfl⟩ := hx'
    have helect := elected hl' hs (by rw [hc]; exact heq.symm)
    obtain ⟨q',hq',hD⟩ := he hl' helect (hsend.lift hp) a.property hc.symm
      (ht.trans hw).symm hpr hl
    exact (hq.unique hq' h.trace hx hl rfl).symm ▸ hD

theorem Context.missing (h : Context d f H) (hx : (ℓ.prog d).ExecutesUpTo runs G)
    (hp : G.RestrictsTo D H) (he : ElectedPrior f G D) (hr : (All f H).Rules H)
    (hl : Label f t p (.wait b m)) (hq : WaitAt f G t p (.wait b m) q) (hn : ¬D q)
    (hg : Protected (passes ℓ t.1.val) (keys ℓ) t.2.val p (.mb b) m) :
    ¬(All f H).Filled (t.1,.mb b) m := by
  obtain ⟨j,hj,hg⟩ := hg
  intro hfilled
  obtain ⟨a,ha⟩ := hfilled j hj
  have path : Chain (passes ℓ t.1.val) (keys ℓ) (Guards t.2.val p)
      (slot (passes ℓ t.1.val) (keys ℓ) (.mb b) m j) := by
    obtain ⟨_,u,r,s,hc,hl',hs,_⟩ := ha
    unfold Label at hl'
    rw [hc] at hl'
    exact hg _ _ _ _ hl' hs
  obtain ⟨x,r,hg',ht,_⟩ := path.follow h (present ha) (hr.earlier h.admitted a)
  exact hn (ht.guarded hg' h hx hp he hl hq)

end Lachesis.FA4.Protocol
