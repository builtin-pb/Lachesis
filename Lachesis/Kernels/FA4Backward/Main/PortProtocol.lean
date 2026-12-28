import Kernels.FA4Backward.Main.PortWord

/-! # Phase accounting in an arbitrary prefix of the paired kernel -/

namespace Lachesis.Backward.Main.plan
open Front Setup Exec

variable {S : Launches} {D : Setup S} {H : History S} {pos : S.Thread → Nat → Nat}

theorem protocol
    (emb : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (rounds : ∀ t, Active D t → ∀ k, Cluster.Events H (Cluster.sites D pos) t k)
    (ok : H.Sound) : (plan D H pos).Protocol Word.mode H.X where
  finite := H.graph.finite_noninitial
  down _ _ := trivial
  domArr _ := trivial
  domWait _ := trivial
  valid := Word.valid
  empty := Word.empty
  word := word emb rounds
  bounds := bounds
  unique := unique
  seat := seat (fun ⦃t⦄ ht => emb t ht)
  update := update
  test := test
  reuse := reuse (fun ⦃t⦄ ht => emb t ht) ok
  floor := floor (fun ⦃t⦄ ht => emb t ht)

theorem phases (D : Setup S) (ok : H.Sound) :
    ∃ (P : Ring.Plan Word H.E) (shape : Word → Nat → Ring.Mode),
      (∀ e, P.dom e) ∧ P.Protocol shape H.X ∧
      ∀ a, (H.X.ctaOf a).1 = 1 → H.X.mbUpdate a → ∃ w, P.Arr w a := by
  obtain ⟨pos,emb,rounds⟩ := Cluster.rounds D ok
  exact ⟨plan D H pos,Word.mode,fun _ => trivial,protocol emb rounds ok,Port.updates emb⟩

end Lachesis.Backward.Main.plan
#print axioms Lachesis.Backward.Main.plan.phases
