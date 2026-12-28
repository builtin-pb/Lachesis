import Kernels.FA4Backward.Main.PortProtect
import Proofs.Kit.Warp.Protect

/-! # Named barrier safety from the same phase protocol -/

namespace Lachesis.Backward.Main.Named
open Front Setup Exec

variable {S : Launches} {D : Setup S} {H : History S} {pos : S.Thread → Nat → Nat}

theorem protect {done : Prop}
    (emb : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (prot : (plan D H pos).Protocol Word.mode H.X) (c : Nat) (b : BarId) :
    H.X.Protected (loc c b) done := by
  have hs : H.X.space (loc c b) = .res := by
    have one : 1 < S.launches.length := by simp [D.ls]
    rw [H.graph.space]
    simp only [Launches.prog,loc,Option.bind_some,List.getElem?_eq_getElem one]
    rfl
  have facts {e} (ni : ¬H.X.IsInit e) (hit : H.X.In e (loc c b)) :
      H.X.Reads e ∧ H.X.obj e ∧ H.X.fp e = [loc c b] := by
    rcases cover (fun ⦃t⦄ h => emb t h) hit ni with ⟨_,_,a⟩ | ⟨_,q⟩
    · exact ⟨a.facts.1,a.facts.2.1,a.bytes⟩
    exact ⟨q.facts.1,q.facts.2.1,q.bytes⟩
  refine .resource hs (fun _ ni hit => (facts ni hit).imp_right And.left) ?_ ?_ ?_
  · intro a x _ _ ia ib ha hb
    exact .inr ⟨(facts ia ha).2.1,(facts ib hb).2.1,
      fun l => by rw [In,In,(facts ia ha).2.2,(facts ib hb).2.2]⟩
  · intro e ni hit
    rcases cover (fun ⦃t⦄ h => emb t h) hit ni with ⟨i,k,a⟩ | ⟨i,q⟩
    · exact ((prot.good H.ok e).arr (w:=.bar c b) (m:=i) (p:=k) (.inr (.inr a))).defined
    exact (prot.returns H.ok (show (plan D H pos).Wait (.bar c b) e from
      ⟨i,.inr (.inr q)⟩)).choose_spec.defined
  intro _ e wr ni hit _
  rcases cover (fun ⦃t⦄ h => emb t h) hit ni with ⟨i,k,a⟩ | ⟨i,q⟩
  · exact Port.settled prot (show (plan D H pos).Arr (.bar c b) e from ⟨i,k,.inr (.inr a)⟩)
  exact (q.facts.2.2.2 wr).elim

end Lachesis.Backward.Main.Named
#print axioms Lachesis.Backward.Main.Named.protect
