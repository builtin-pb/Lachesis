import Kernels.SpeculativeTree.ChunkTransfers
import Kernels.SpeculativeTree.ChunkPermit

/-! # Parameter, metadata and distribution reads before the first meeting -/
namespace Lachesis.SpeculativeTree.Chunk
open Front
variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  {H : History S programs n calls} {r : Record} {i : Nat}

abbrev Permit (calls : Nat → Batch) (t : S.Thread) :=
  Allow (S:=S) (calls (t.1.val/3)) t

abbrev Lane (H : History S programs n calls) (t : S.Thread) := H.Prefix t (Permit calls t)

def Covered (H : History S programs n calls) (t : S.Thread) (i : Nat) : Prop :=
  ∀ ⦃k j x⦄, ownAt H.runs t i k j = some x → ∃ e, H.X.ev e = .own t (t,i) k x

theorem Transfers.reads (G : Transfers H) (ht : t.1.val%3 = 1)
    (hr : (H.runs t)[i]? = some r) (seen : Covered H t i)
    (available : ∀ l o a, (r.own[0]?).bind (·[0]?) = some (.meet l o a) → r.fails = false) :
    Follows (S:=S) t.1 (Permit calls t) r := by
  let x := calls (t.1.val/3)
  let b := batch x t
  let c := chunk x t
  let u := t.2.2.val
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro j p o m v hp _ he
    obtain ⟨_,h⟩ := seen (k:=0) (j:=0)
      (x:=.acc ⟨paramBytes (S:=S) t.1 p o m,.read .weak .ret v⟩)
      (by rw [ownAt,hr,he]; rfl)
    exact H.param_load hp h
  · intro l o a he
    have h := available l o a (by rw [he]; rfl)
    rw [he] at h
    cases h
  · intro l o a _ _ he
    exact available l o a (by rw [he]; rfl)
  · intro _ _ j hj v he
    obtain ⟨_,h⟩ := seen (k:=0) (j:=0)
      (x:=.acc ⟨arrayBytes (S:=S) S.launches[t.1].ℓ x t .metadata (8*(3*b+j)) 4,
      .read .weak .ret v⟩) (by rw [ownAt,hr,he]; rfl)
    exact G.metadata (t:=t) ht h hj
  intro _ _ _ active a ha f he j hj
  obtain ⟨_,hc,hu⟩ := bounds (t:=t) H ht
  have lt : base c u+j < x.vocab := by
    have h : base c u+3 < x.vocab := ((H.inputs t.1).vector_lt hc hu).2 active
    omega
  obtain ⟨_,h⟩ := seen (k:=0) (j:=j)
    (x:=.acc ⟨arrayBytes (S:=S) S.launches[t.1].ℓ x t a (4*(row x b*x.vocab+(base c u+j))) 4,
      .read .weak .ret (f j)⟩)
    (by rw [ownAt,hr,he,← Nat.add_assoc]; interval_cases j <;> rfl)
  exact G.token (t:=t) ht h lt ha

theorem Transfers.fail (G : Transfers H) (ht : t.1.val%3 = 1) (P : Lane H t)
    (seen : Covered H t P.cut) (lt : P.cut < (H.runs t).length) :
    ∃ r l o ins, (H.runs t)[P.cut]? = some r ∧
    (r.own[0]?).bind (·[0]?) = some (.meet l o ins) ∧ r.fails = true := by
  have hr := List.getElem?_eq_getElem lt
  by_contra! deny
  apply P.short _ hr
  apply G.reads ht hr seen
  intro l o a e
  exact Bool.eq_false_iff.mpr (deny _ _ _ _ hr e)

end Lachesis.SpeculativeTree.Chunk
#print axioms Lachesis.SpeculativeTree.Chunk.Transfers.fail
