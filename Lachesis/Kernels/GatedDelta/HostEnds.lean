import Kernels.GatedDelta.Spec
import Kernels.GatedDelta.Setup
import Proofs.Kit.Cut
import Proofs.Kit.Facts
import Proofs.Kit.Value.Observe

/-! # Coherence-last writes

A result word may be just one part of a much larger write. Each
byte needs a writer, and all writers of that byte must agree. A
finite nonempty set of writes has a coherence-last member. The
initial value cannot be that last write once a store has occurred.
-/

namespace Lachesis.GatedDelta
open Front

variable {k : KLaunch} {d : KDecoded} {E : Type}
  {runs : Thread k → List Rec} {X : Exec (ids (Thread k) Nat Nat Loc) E}
  (he : (k.prog d).Executes runs X) (ha : X.Admitted)
include he ha

private theorem latest {l : Loc} {w : E} (hw : X.Writes w) (hi : ¬X.IsInit w) (hl : X.In w l) :
    ∃ u, X.Writes u ∧ ¬X.IsInit u ∧ X.In u l ∧ ∀ e, X.Writes e → X.In e l → ¬X.co u e := by
  classical
  let S := {a : E // ¬X.IsInit a ∧ X.Writes a ∧ X.In a l}
  have hfin : Set.Finite {a | ¬X.IsInit a ∧ X.Writes a ∧ X.In a l} :=
    he.upTo.finite_noninitial.subset fun a h => h.1
  have : Finite S := hfin.to_subtype
  let R : S → S → Prop := fun a b => X.co b.1 a.1
  have : IsTrans S R := ⟨fun a b c h1 h2 => ha.wf.co_trans _ _ _ h2 h1 ⟨l,c.2.2.2,a.2.2.2⟩⟩
  have : Std.Irrefl R := ⟨fun a h => ha.wf.co_irrefl _ h⟩
  obtain ⟨m,-,hm⟩ := (Finite.wellFounded_of_trans_of_irrefl R).has_min Set.univ ⟨⟨w,hi,hw,hl⟩, trivial⟩
  refine ⟨m.1, m.2.2.1, m.2.1, m.2.2.2, fun e hw' hl' hc => ?_⟩
  by_cases hi' : X.IsInit e
  · have hne : e ≠ m.1 := by rintro rfl; exact ha.wf.co_irrefl _ hc
    exact ha.co_cycle hc (ha.wf.co_init _ _ hi' m.2.2.1 ⟨l, hl', m.2.2.2⟩ hne)
  · exact hm ⟨e,hi',hw',hl'⟩ trivial hc

omit he ha in
theorem byte_not_obj {v : Val} {j x : Nat} (h : v.part 8 j = some x) : v.obj = false := by
  cases v <;> first | rfl | cases h

theorem word_final {a n v : Nat} {ls : List Loc}
    (hl : bytesAt k a n = some ls) (hv : v < 256 ^ n)
    (cover : ∀ l ∈ ls, ∃ w, X.Writes w ∧ ¬X.IsInit w ∧ X.In w l)
    (parts : ∀ (i j : Nat) l w, ls[i]? = some l → X.Writes w → ¬X.IsInit w →
      (X.fp w)[j]? = some l → X.space l = .global → (X.wv w).part 8 j = some (v / 256^i % 256)) :
    Final k X a n v := by
  have hsize : ls.length = n := (mapM_getElem? hl).1.trans List.length_range
  have space (l) (hm : l ∈ ls) : X.space l = .global := by
    obtain ⟨_,_,rfl⟩ := bytesAt.heap hl hm
    rw [he.space]; rfl
  have bytes (l) (hm : l ∈ ls) : (X.space l).bits = 8 := by rw [space l hm]; rfl
  have hw : 2 ^ (ls.map fun l => (X.space l).bits).sum = 256 ^ n := by
    rw [width_sum bytes, hsize, Nat.pow_mul]
  refine ⟨ls, hl, fun x => ?_⟩
  constructor
  · rintro (⟨ho,-⟩ | ⟨⟨y,hy,hbound⟩,hparts⟩)
    · cases ho
    cases hy
    rw [hw] at hbound
    have hx := mod_of_bytes x v n fun i hi => by
      have hi' : i < ls.length := hsize.symm ▸ hi
      have hit := List.getElem?_eq_getElem hi'
      have hm := List.getElem_mem hi'
      obtain ⟨w,h1,h2,h3⟩ := cover _ hm
      obtain ⟨u,h4,h5,h6,h7⟩ := latest he ha h1 h2 h3
      obtain ⟨j,hj⟩ := List.mem_iff_getElem?.1 h6
      have e := (hparts u _ ⟨hm,h4,h6,h7⟩).2 i j (v / 256^i % 256) hit hj
        (by rw [bytes _ hm]; exact parts i j _ u hit h4 h5 hj (space _ hm))
      rw [bytes _ hm, part_eight] at e
      exact Option.some.inj e
    rwa [Nat.mod_eq_of_lt hbound, Nat.mod_eq_of_lt hv] at hx
  · rintro rfl
    refine .inr ⟨⟨x,rfl,by rwa [hw]⟩, fun w l ⟨hm,h1,h2,h3⟩ => ?_⟩
    have hni : ¬X.IsInit w := by
      intro h
      obtain ⟨u,h4,h5,h6⟩ := cover _ hm
      exact h3 u h4 h6 (ha.wf.co_init _ _ h h4 ⟨l,h2,h6⟩ (by rintro rfl; exact h5 h))
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.1 hm
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.1 h2
    refine ⟨byte_not_obj (parts i j l w hi h1 hni hj (space _ hm)), fun i j val hi hj h => ?_⟩
    rw [bytes _ hm, parts i j l w hi h1 hni hj (space _ hm)] at h
    rw [bytes _ hm, part_eight]; exact h

end Lachesis.GatedDelta
