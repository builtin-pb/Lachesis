import Kernels.FA4SplitContext.CorrQuietLoop
import Kernels.FA4SplitContext.CorrRedistribute

/-! # Stripe stores in the script, in both directions -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile
variable {c : FA4SplitContext.Call} {B : Block c} {k : KLaunch} {t x u j v : Nat}
  {a : Entry (Option Nat × Loc)} {z : Packed}

def packetAt (B : Block c) (k : KLaunch) (tid u j v : Nat) (z : Packed) :=
  B.stripe k (resume u j-4+v) tid u j v z

private theorem emit_iff :
    a ∈ B.emit k t u j z ↔ ∃ v<4, a = B.packetAt k t u j v z := by
  simp only [emit,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨1,by decide,rfl⟩
    · exact ⟨2,by decide,rfl⟩
    exact ⟨3,by decide,rfl⟩
  rintro ⟨v,lt,rfl⟩
  interval_cases v
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  exact .inr (.inr (.inr rfl))

private theorem later_iff :
    a ∈ B.later k t u j z ↔ B.has t u j ∧ ∃ v<4, a = B.packetAt k t u j v z := by
  unfold later
  split <;> simp_all [emit_iff]

theorem issued (B : Block c) (k : KLaunch) (x : Nat) (z : Packed)
    (hj : j<8) (hv : v<4) (ok : B.has t u j) :
    B.packetAt k t u j v z ∈ B.distribution k x t u z := by
  have pos := (emit_iff (B:=B) (k:=k) (t:=t) (u:=u) (z:=z) (a:=B.packetAt k t u j v z) (j:=j)).mpr ⟨v,hv,rfl⟩
  have later := (later_iff (B:=B) (k:=k) (t:=t) (u:=u) (z:=z) (a:=B.packetAt k t u j v z) (j:=j)).mpr ⟨ok,v,hv,rfl⟩
  simp only [distribution,List.append_assoc,List.mem_append]
  interval_cases j
  · exact .inr (.inl (by rw [firstRow,if_pos ok,List.mem_append]; exact .inr pos))
  · exact .inr (.inr (.inl later))
  · exact .inr (.inr (.inr (.inl later)))
  · exact .inr (.inr (.inr (.inr (.inl later))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl later)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl later))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl later)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (later))))))))

theorem distribution_shape (h : a ∈ B.distribution k x t u z) :
    Passive a ∨ ∃ j<8, B.has t u j ∧ ∃ v<4, a = B.packetAt k t u j v z := by
  simp only [distribution,List.append_assoc,List.mem_append] at h
  rcases h with h|h|h|h|h|h|h|h|h
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    exact .inl .twin
  · unfold firstRow at h
    split at h
    next ok =>
      rcases List.mem_append.mp h with load|out
      · simp only [deferred,List.mem_cons,List.not_mem_nil,or_false] at load
        rcases load with rfl|rfl|rfl|rfl <;> exact .inl .twin
      exact .inr ⟨0,by decide,ok,emit_iff.mp out⟩
    cases h
  · exact .inr ⟨1,by decide,later_iff.mp h⟩
  · exact .inr ⟨2,by decide,later_iff.mp h⟩
  · exact .inr ⟨3,by decide,later_iff.mp h⟩
  · exact .inr ⟨4,by decide,later_iff.mp h⟩
  · exact .inr ⟨5,by decide,later_iff.mp h⟩
  · exact .inr ⟨6,by decide,later_iff.mp h⟩
  · exact .inr ⟨7,by decide,later_iff.mp h⟩

end Lachesis.FA4SplitContext.Corr.Fix.Block

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.distribution_shape
