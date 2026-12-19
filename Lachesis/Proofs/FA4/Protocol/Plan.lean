import Proofs.FA4.Protocol.Access

/-!
# Instantiating the labels on an execution

The first application may select just the entry barrier. Its returns put
the selected lanes' initializations before the other words' accesses.
The second application includes every word in every CTA.
-/

namespace Lachesis.FA4.Protocol

open Lachesis.Front Lachesis.Exec.Protocol

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {p : Point} {s : Site} {i k b m j : Nat} {a a' q : E}
  {c : Fin ℓ.nctas} {w : Word} {keep : Word → Prop}

def plan (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (keep : Word → Prop) :
    Plan (Fin ℓ.nctas × Word) E where
  mode x := x.2.mode
  arr x m j a := keep x.2 ∧ ∃ t : Thread ℓ, ∃ p s, t.1 = x.1 ∧ Label f t p s ∧
    s.sends = some (x.2,m,j) ∧ SendAt f G t p s a
  wait x m q := keep x.2 ∧ ∃ t : Thread ℓ, ∃ p s, t.1 = x.1 ∧ Label f t p s ∧
    s.returns = some (x.2,m) ∧ WaitAt f G t p s q

theorem send_bounds {x} (ha : (plan f G keep).arr x m j a) : j < ((plan f G keep).mode x).slots := by
  obtain ⟨_,_,_,_,_,hl,hs,_⟩ := ha
  exact (Site.send_shape hl.shape hs).2

theorem send_info (ht : Trace d f) (hx : (ℓ.prog d).ExecutesUpTo runs G)
    (ha : (plan f G keep).arr (c,w) m j a) :
    OnWord G c.val w a ∧ Update G a (w.mode.upd j) := by
  obtain ⟨_,t,p,s,hc,hl,hs,ha⟩ := ha
  have h := ha.update ht hx hl hs
  exact (show t.1 = c from hc) ▸ h

theorem send_seat {x m' j'} (ha : (plan f G keep).arr x m j a) (ha' : (plan f G keep).arr x m' j' a) :
    m = m' ∧ j = j' := by
  obtain ⟨_,_,_,_,_,hl,hs,ha⟩ := ha
  obtain ⟨_,_,_,_,_,hl',hs',ha'⟩ := ha'
  obtain ⟨rfl,rfl⟩ := ha.atRecord.unique ha'.atRecord
  cases hl.unique hl'
  exact (Prod.mk.inj (Option.some.inj (hs.symm.trans hs'))).2 |> Prod.mk.inj

theorem parity_odd (m : Nat) : ((m+1)%2 == 1) = (m%2 == 0) := by
  apply Bool.eq_iff_iff.mpr
  simp; omega

theorem wait_info (ht : Trace d f) (hx : Prefix (ℓ.prog d) runs G) (h : G.Admitted)
    (hq : (plan f G keep).wait (c,w) m q) :
    OnWord G c.val w q ∧ (plan f G keep).Test G (c,w) m q := by
  obtain ⟨hk,t,p,s,hc,hl,hs,hq⟩ := hq
  change t.1 = c at hc
  subst c
  obtain ⟨i,r,hr,hp,hrec⟩ := ht.record hq.reached hl
  change s.returns = some (w,m) at hs
  cases s <;> simp only [Site.returns,Option.some.injEq,Prod.mk.injEq] at hs <;> try contradiction
  case wait b m' =>
    obtain ⟨rfl,rfl⟩ := hs
    obtain ⟨v,v',rfl⟩ := hrec
    have hev := At.single hq hx.events hr hp (by rfl)
    exact ⟨.own hx.events hev rfl, .inl ⟨Word.named b, t, (t,i), 1, mbFp t.1.val b, .cta, v',
      by simpa only [Site.act,parity_odd] using hev⟩⟩
  case bar id n wait m' seat =>
    cases wait <;> simp only [Option.some.injEq,Prod.mk.injEq] at hs <;> try contradiction
    obtain ⟨rfl,rfl⟩ := hs
    obtain ⟨id',s₀,s₁,u,v,hid,rfl,_⟩ := hrec
    subst id
    have hev := At.single hq hx.events hr hp (by rfl)
    have hfp : (Word.bar id'.val).fp t.1.val = [.bar t.1.val id'] := by simp [Word.fp,id'.isLt]
    have hword : OnWord G t.1.val (.bar id'.val) q := by
      rw [← hfp] at hev
      exact .own hx.events hev rfl
    refine ⟨hword,.inr ⟨Word.bar_named id'.val, m', seat, ?_⟩⟩
    have hget : ownAt runs t i 2 0 = some (.acc ⟨[.bar t.1.val id'],
        .rmw (.strong (.relaxed,.release) .cta) (.bar (n, none) 0 (if n = 0 then 512 else n) 1) none u⟩) := by
      rw [ownAt,hr]; rfl
    obtain ⟨a,ha⟩ := hx.earlier hev (by simp [Exec.obj,Exec.acc?,hev,Op.obj,Cond.obj])
      (by simp [Exec.Reads,Exec.acc?,hev,Op.reads]) (.inr ⟨rfl,by change 2 < 3; decide⟩) hget
    refine ⟨a,rfl,⟨hk,t,p,_,rfl,hl,rfl,⟨i,_,(List.getElem?_eq_some_iff.mp hr).1,hp,ha⟩⟩,?_,
      t,(t,i),3,[.bar t.1.val id'],.cta,v,?_⟩
    · exact h.base_cause (hx.events.access_order ha hev (.inr ⟨rfl,by change 2 < 3; decide⟩)).base (Exec.proxy_own ha) (Exec.proxy_own hev)
    · simpa [Exec.rv,Exec.acc?,ha,Op.rv?] using hev

end Lachesis.FA4.Protocol
