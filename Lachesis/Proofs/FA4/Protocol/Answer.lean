import Proofs.FA4.Protocol.Filled

/-! # Answer the least wait from the restricted word -/

namespace Lachesis.FA4.Protocol

open Lachesis.Front Lachesis.Exec.Protocol

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {D : E → Prop} {H : Exec (ids (Thread ℓ) Nat Nat Loc) {e // D e}}
  {t : Thread ℓ} {p : Point} {s : Site} {m b k j n : Nat} {q a : E}
  {w : Word} {rank : E → Nat}

theorem Least.prior (h : Least d f G D rank q) (hp : G.RestrictsTo D H)
    {i k k' : Nat} {x y : Ev Loc} (he : G.ev q = .own t (t,i) k x)
    (hlt : k' < k) (hm : ownAt runs t i k' 0 = some y) :
    ∃ a, H.ev a = .own t (t,i) k' y := by
  obtain ⟨a,ha⟩ := h.executes.own_event hm
  have hd := h.waits.2.2 a (h.executes.upTo.order ha he (.inr ⟨rfl,hlt⟩))
  exact ⟨⟨a,hd⟩,hp.own_iff.mpr ha⟩

theorem Least.parity (h : Least d f G D rank q) (hp : G.RestrictsTo D H)
    (hc : Context d f H) (hm : Matrix.Trace d f) (hr : (All f H).Rules H)
    (he : ElectedPrior f G D) (hl : Label f t p (.wait b m)) (hq : WaitAt f G t p (.wait b m) q)
    (hg : Protected (passes ℓ t.1.val) (keys ℓ) t.2.val p (.mb b) m) :
    G.AnswersLast H q := by
  obtain ⟨i,_,hi,hpos,hrec⟩ := h.trace.record hq.reached hl
  obtain ⟨v,r,rfl⟩ := hrec
  have hqev := At.single hq h.executes.upTo hi hpos (by rfl)
  have htest : ownAt runs t i 0 0 = some (.acc ⟨mbFp t.1.val b,.read (.strong .relaxed .cta)
      (.test (.parity ((m+1)%2 == 1))) v⟩) := by rw [ownAt,hi]; rfl
  obtain ⟨a,ha⟩ := h.prior hp hqev (by change 0 < 1; decide) htest
  have ht : At f H t p 0 a := ⟨i,_,(List.getElem?_eq_some_iff.mp hi).1,hpos,ha⟩
  obtain ⟨z,hw,hz⟩ := hc.mb_word hm (.test rfl hl rfl ht)
  refine hr.parity_answer hc.admitted hw (Word.named b) ?_
    ⟨t,(t,i),1,mbFp t.1.val b,.cta,r,?_⟩ ?_
    (hc.missing h.executes.upTo hp he hr hl hq h.waits.1 hg)
  · intro l
    rw [Exec.In,Exec.In,hz.fp hc]
    simp [Exec.fp,hqev,Ev.fp,Word.fp]
  · simpa only [Site.act,parity_odd] using hqev
  · rintro j rfl
    exact h.filled hp hc.block hl rfl hq

theorem Least.bar (h : Least d f G D rank q) (hp : G.RestrictsTo D H)
    (hc : Context d f H) (hr : (All f H).Rules H)
    (hl : Label f t p (.bar b n true m j)) (hq : WaitAt f G t p (.bar b n true m j) q) :
    G.AnswersLast H q := by
  obtain ⟨i,_,hi,hpos,hrec⟩ := h.trace.record hq.reached hl
  obtain ⟨id,_,_,u,v,heq,rfl,_⟩ := hrec
  subst b
  have hqev := At.single hq h.executes.upTo hi hpos (by rfl)
  have harr : ownAt runs t i 2 0 = some (.acc ⟨[.bar t.1.val id],
      .rmw (.strong (.relaxed,.release) .cta) (.bar (n, none) 0 (if n = 0 then 512 else n) 1) none u⟩) := by
    rw [ownAt,hi]; rfl
  obtain ⟨a,ha⟩ := h.prior hp hqev (by change 2 < 3; decide) harr
  have ht : At f H t p 2 a := ⟨i,_,(List.getElem?_eq_some_iff.mp hi).1,hpos,ha⟩
  have har := send hl rfl ht
  obtain ⟨z,hw⟩ := hc.bar_word t.1 id.isLt (keep := fun _ => True) trivial
  refine hr.bar_answer hc.admitted hw (Word.bar_named _) ?_ har
    ⟨t,(t,i),3,[.bar t.1.val id],.cta,v,?_⟩ (h.filled hp hc.block hl rfl hq)
  · intro l
    rw [← hw.arr a ⟨_,_,har⟩ l]
    simp [Exec.In,Exec.fp,hqev,ha,Ev.fp]
  · simpa [Exec.rv,Exec.acc?,ha,Op.rv?] using hqev

theorem Least.answers (h : Least d f G D rank q) (hp : G.RestrictsTo D H)
    (hc : Context d f H) (hm : Matrix.Trace d f) (hr : (All f H).Rules H)
    (he : ElectedPrior f G D) (hl : Label f t p s) (hs : s.returns = some (w,m)) (hq : WaitAt f G t p s q)
    (hg : ∀ {b m}, s = .wait b m → Protected (passes ℓ t.1.val) (keys ℓ) t.2.val p (.mb b) m) :
    G.AnswersLast H q := by
  cases s <;> try contradiction
  case wait => exact h.parity hp hc hm hr he hl hq (hg rfl)
  case bar id n wait m seat =>
    cases wait <;> try contradiction
    exact h.bar hp hc hr hl hq

end Lachesis.FA4.Protocol
