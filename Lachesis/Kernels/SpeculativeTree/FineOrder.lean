import Kernels.SpeculativeTree.FineMin
import Kernels.SpeculativeTree.FineResult
import Kernels.SpeculativeTree.Grid
import Kernels.MegaMoeEightGpus.FarewellCount

/-! # The shared atomic minimum in a prefix of the execution

The publication is the first, ordinary component of a vector store.
Every later write to this word is an atomic proposal. A later load
waits for all proposals, including one at the first hit when it exists. -/

namespace Lachesis.SpeculativeTree.History
open Front Exec
open FinalShared (dynName)
open Fine (index)

variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  (H : History S programs n calls) (t : S.Thread)

def MinAction (e : H.E) (i : Nat) : Prop :=
  ∃ u q k v, H.X.ev e = .own u q k (.acc ⟨FinalShared.bytes t dynName 2048,
    .rmw (.strong (.relaxed,.relaxed) .gpu) (.atom (.alu (.min 32 true)) [i] 4) (some .ret) v⟩)

structure Minimum (x : Batch) (z r : H.E) : Prop where
  reset : ∃ u q k, H.X.ev z = .own u q k (.acc ⟨FinalShared.bytes t dynName 2048,.write .weak x.vocab⟩)
  load : H.X.Reads r ∧ ¬H.X.Writes r ∧ H.X.fp r = FinalShared.bytes t dynName 2048
  ready : H.X.Cause z r
  writes : ∀ w l, H.X.Writes w → ¬H.X.IsInit w → l ∈ FinalShared.bytes t dynName 2048 → H.X.In w l →
    w = z ∨ ∃ i, H.MinAction t w i ∧ index x t.2.1.val ≤ i ∧ i < 2^31 ∧
      H.X.Cause z w ∧ H.X.Cause w r
  winner : index x t.2.1.val ≠ x.vocab → ∃ a, H.MinAction t a (index x t.2.1.val)

variable {H t} {x : Batch} {z r a b : H.E} {i j : Nat}

theorem MinAction.atomic (ha : H.MinAction t a i) (hb : H.MinAction t b j) :
    H.X.AtomicWith a b := by
  obtain ⟨_,_,_,_,ha⟩ := ha
  obtain ⟨_,_,_,_,hb⟩ := hb
  have dev := (H.own_device ha).trans (H.own_device hb).symm
  refine .inl ⟨.inr ⟨?_,?_⟩,?_,fun _ _ => ⟨?_,.inl ?_⟩⟩
  · simpa [ScopeIncludes,scope?,acc?,ha,Op.scope?] using dev
  · simpa [ScopeIncludes,scope?,acc?,hb,Op.scope?] using dev.symm
  · rw [proxy,proxy,ha,hb]
  · rw [SameFp]
    intro l
    rw [In,In,fp_own ha,fp_own hb]
    rfl
  · rw [address,address,ha,hb];rfl

theorem MinAction.facts (h : H.MinAction t a i) :
    H.X.Reads a ∧ H.X.Writes a ∧ H.X.fp a = FinalShared.bytes t dynName 2048 ∧ ¬H.X.IsInit a := by
  obtain ⟨_,_,_,_,ha⟩ := h
  refine ⟨by rw [Reads,acc?,ha];rfl,by rw [Exec.Writes,acc?,ha];rfl,?_,?_⟩
  · rw [fp_own ha]
    rfl
  · rintro ⟨_,_,e⟩;rw [ha] at e;contradiction

theorem MinAction.unique (h : H.MinAction t a i) (g : H.MinAction t a j) : i = j := by
  obtain ⟨_,_,_,_,ha⟩ := h
  obtain ⟨_,_,_,_,hb⟩ := g
  rw [ha] at hb
  cases hb
  rfl

theorem MinAction.step (h : H.MinAction t a i) (hi : i < 2^31) {v : Nat}
    (hv : v < 2^31) (he : H.X.rv a = .num v) : H.X.wv a = .num (min v i) := by
  obtain ⟨_,_,_,q,ha⟩ := h
  have heq : H.X.rv a = q := by simp [rv,acc?,ha]
  obtain rfl := heq.symm.trans he
  rw [wv,acc?,ha]
  change Val.num (AluOp.apply (.min 32 true) [v%2^32,i] % 2^32) = _
  rw [Nat.mod_eq_of_lt (show v < 2^32 by omega)]
  change Val.num ((if decide (toInt 32 i < toInt 32 v) then i%2^32 else v%2^32) % 2^32) = _
  have h1 : i < 2^32 := by omega
  have h2 : v < 2^32 := by omega
  simp only [toInt,min_def,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,
    show (32:Nat)-1 = 31 by rfl,ite_eq_left hi,ite_eq_left hv]
  by_cases he : i < v
  · have hn : (i : ℤ) < v := by omega
    simp [he.not_ge,hn];exact h1
  · have hn : ¬(i : ℤ) < v := by omega
    simp [not_lt.mp he,hn];exact h2

theorem MinAction.finite (H : History S programs n calls) (t : S.Thread) :
    {e | ∃ i, H.MinAction t e i}.Finite := by
  refine H.graph.finite_own ?_
  rintro a ⟨i,u,q,k,v,he⟩
  exact ⟨u,q,k,_,he⟩

theorem min_bits (H : History S programs n calls) (ht : t.1.val%3 = 2)
    (l) (hl : l ∈ FinalShared.bytes t dynName 2048) : (H.X.space l).bits = 8 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
  let a := Loc.byte dynName (some (t.2.1.val,none)) (2048+i)
  have e := Launches.space_byte t.1 a
  rw [Launches.byte_word t.1 (l:=a) (by intros; simp [a])] at e
  rw [H.graph.space]
  change (S.prog.flat.space (some t.1.val,a)).bits = 8
  rw [e]
  change (S.launches[t.1].d.V.spaceOf a).bits = 8
  rw [H.final_program ht]
  rfl

end Lachesis.SpeculativeTree.History
