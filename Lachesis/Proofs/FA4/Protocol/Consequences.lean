import Proofs.FA4.Protocol.Orders
import Proofs.FA4.Protocol.Inverse

/-! # Consequences of the labelled protocol for an admitted prefix -/

namespace Lachesis.FA4.Protocol

open Lachesis.Front Lachesis.Exec.Protocol

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t u : Thread ℓ} {p p' : Point} {s s' : Site} {w : Word} {m j k b n : Nat} {a q z : E}
  {c : Fin ℓ.nctas} {l : Loc}

def All (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) :=
  plan f G (fun _ => True)

theorem send (hl : Label f t p s) (hs : s.sends = some (w,m,j)) (ha : SendAt f G t p s a) :
    (All f G).arr (t.1,w) m j a := ⟨trivial,t,p,s,rfl,hl,hs,ha⟩

theorem wait (hl : Label f t p s) (hs : s.returns = some (w,m)) (hq : WaitAt f G t p s q) :
    (All f G).wait (t.1,w) m q := ⟨trivial,t,p,s,rfl,hl,hs,hq⟩

theorem receive (ha : (All f G).arr (c,w) m j a)
    (hc : t.1 = c) (hl : Label f t p s) (hs : s.sends = some (w,m,j)) : SendAt f G t p s a := by
  obtain ⟨_,u,r,s',hu,hl',hs',ha⟩ := ha
  obtain ⟨rfl,rfl⟩ := unique f trivial (hc.trans hu.symm) hl hs hl' hs'
  cases hl.unique hl'
  exact ha

theorem Context.flow_of (h : Context d f G) (hx : (ℓ.prog d).Executes runs G)
    (hr : (All f G).Rules G) : Flow f G := by
  refine ⟨fun hl hs ha => ((hr.good h.admitted _).arr (send hl hs ha)).phase,?_⟩
  intro t u p p' s s' w j m seat hl hs he hc hl' hs' hj
  obtain ⟨q,hq⟩ := h.trace.waitAt he hl hs hx
  have hw := (hr.good h.admitted _).wait (wait hl hs hq)
  obtain ⟨a,ha,ho⟩ := hw.reached j hj seat (Site.send_shape hl'.shape hs').2
  have hem := receive ha hc hl' hs'
  exact ⟨hem.reached,a,q,hem,hq,ho.1,ho.2.1,ho.2.2,hr.arr_plain ha,hr.wait_plain h.admitted ⟨_,wait hl hs hq⟩⟩

theorem Context.phases_of (h : Context d f G) (hr : (All f G).Rules G) : ¬G.UnwaitedPhase := by
  apply hr.no_window h.admitted
  intro a hm
  cases h.trace.project h.cut.events a with
  | initial hi =>
    obtain ⟨_,_,he⟩ := hi
    simp [Exec.mbUpdate,Exec.upd?,Exec.acc?,he] at hm
  | outside _ hn => exact (hn hm).elim
  | fresh hl ha =>
    have hz : Fresh f G _ _ a := ⟨_,_,_,rfl,hl,ha⟩
    obtain ⟨_,_,_,_,he⟩ := hz.event h
    simp [Exec.mbUpdate,Exec.upd?,Exec.acc?,he] at hm
  | update hl hs ha => exact ⟨_,_,_,send hl hs ha⟩
  | test hl ha =>
    obtain ⟨_,_,he⟩ := test_event hl ha h
    simp [Exec.mbUpdate,Exec.upd?,Exec.acc?,he] at hm
  | wait hl hs hq =>
    rcases hr.test (wait hl hs hq) with ⟨_,⟨_,_,_,_,_,_,he⟩⟩ | ⟨_,_,_,_,_,_,_,⟨_,_,_,_,_,_,he⟩⟩
    all_goals simp [Exec.mbUpdate,Exec.upd?,Exec.acc?,he] at hm

theorem Context.defined_of (h : Context d f G) (hm : Matrix.Trace d f)
    (hr : (All f G).Rules G) (ha : G.In a l) (hl : ¬OffWord l) : ∀ x ∈ G.acc? a, x.2.defined := by
  by_cases hi : G.IsInit a
  · obtain ⟨_,_,he⟩ := hi
    simp [Exec.acc?,he]
  obtain ⟨c,w,_,ht⟩ := h.locate hi ha hl
  rcases ht with ht | ⟨_,_,hz⟩
  · cases ht with
    | update _ hl hs ha => exact ((hr.good h.admitted _).arr (send hl hs ha)).defined
    | wait _ hl hs hq =>
      obtain ⟨_,hw⟩ := hr.returns h.admitted ⟨_,wait hl hs hq⟩
      exact hw.defined
    | test hc hl hw ha =>
      subst c w
      obtain ⟨z,hw,hz⟩ := h.mb_word hm (.test rfl hl rfl ha)
      obtain ⟨_,_,he⟩ := test_event hl ha h
      apply hr.test_defined h.admitted hw (Word.named _) _ he
      intro l; rw [Exec.In,Exec.In,hz.fp h]
      simp [Exec.fp,he,Ev.fp,Word.fp]
  · obtain ⟨_,_,_,_,he⟩ := hz.event h
    simp [Exec.acc?,he,Op.defined]

end Lachesis.FA4.Protocol
