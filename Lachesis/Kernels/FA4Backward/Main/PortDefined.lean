import Kernels.FA4Backward.Main.PortProtocol
import Kernels.FA4Backward.Ring.Window

/-! # All barrier operations, including a lone test, are defined -/

namespace Lachesis.Backward.Main.Port
open Front Setup Exec
open FA4Causal (sm sm_eq)

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {pos : S.Thread → Nat → Nat} {c d p q j : Nat} {e z : H.E} {l : Place}
local notation "I" => ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

private theorem probe {R a} (op : Op R a)
    (h : tag op = some true) (nw : ¬op.writes) (nb : ¬op.blocks) :
    ∃ sem odd v, (a = .thread ∧ HEq op (Op.read sem (.test (.parity odd)) v : Op R .thread)) := by
  cases op with
  | read s u v => cases u with
    | test cd =>
      cases cd <;> cases h
      exact ⟨_,_,_,rfl,HEq.rfl⟩
    | wait => exact (nb rfl).elim
    | _ => cases h
  | rmw => exact (nw rfl).elim
  | _ => cases h

theorem test (h : key H e = some true) (nw : ¬H.X.Writes e) (nb : ¬H.X.blocks e) :
    ∃ t r k fp sem odd v, H.X.ev e =
      .own t r k (.acc ⟨fp, .read sem (.test (.parity odd)) v⟩) := by
  cases he : H.X.ev e with
  | init => simp [key,acc?,he] at h
  | own t r k x =>
    cases x <;> simp [key,acc?,he] at h
    next b =>
      obtain ⟨fp,op⟩ := b
      simp only [blocks,Writes,acc?,he,Option.any_some] at nb nw
      obtain ⟨_,_,_,_,eq⟩ := probe (op.mapR (Empty.elim : Empty → H.E)) (by simpa [rename] using h) nw nb
      have effect := eq_of_heq eq
      cases op <;> simp [Op.mapR] at effect
      rcases effect with ⟨rfl,rfl,rfl⟩
      exact ⟨_,_,_,_,_,_,_,rfl⟩
  | unit o b =>
    simp only [key,blocks,Writes,acc?,he,Option.any_some,Option.bind_some] at h nb nw
    obtain ⟨_,_,_,eq,_⟩ := probe b.op h nw nb
    cases eq

theorem defined
    (emb : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (rounds : ∀ t, Active D t → ∀ k, Cluster.Events H (Cluster.sites D pos) t k)
    (prot : (plan D H pos).Protocol Word.mode H.X)
    (hp : p ∈ Init.offsets) (hl : l ∈ sharedBytes c p 8) (ni : ¬H.X.IsInit e) (hi : H.X.In e l) :
    ∀ op ∈ H.X.acc? e, op.2.defined := by
  rcases touch emb hp hl ni hi with fresh|⟨t,j,r⟩
  · obtain ⟨_,_,_,_,_,_,_,ev⟩ := fresh
    intro op hop
    simp [acc?,ev] at hop
    subst op
    rfl
  by_cases wr : H.X.Writes e
  · obtain ⟨_,_,ar⟩ := r.update wr
    exact ((prot.good H.ok e).arr ar).defined
  by_cases wait : H.X.blocks e
  · exact (prot.returns H.ok (show (plan D H pos).Wait (.mb c p) e from r.blocking wait)).choose_spec.defined
  have flag : key H e = some true := by
    have main : (H.X.ctaOf e).1 = 1 := r.placed.elim
      (fun eq => congrArg Prod.fst eq) (fun eq => congrArg Prod.fst eq)
    cases classify emb ni main with
    | ordinary _ al => exact (reserved hp hl (al _ hi)).elim
    | init _ _ seed => exact (wr (initial_facts seed).2.1).elim
    | use _ tag _ => exact tag
  obtain ⟨_,_,_,_,_,_,_,ev⟩ := test flag wr wait
  obtain ⟨z,word,hf⟩ := plan.from_event emb rounds hp ni r.reads r.fp
  exact prot.test_defined (fun _ => trivial) H.ok word plan.unnamed hf ev

end Lachesis.Backward.Main.Port
#print axioms Lachesis.Backward.Main.Port.defined
