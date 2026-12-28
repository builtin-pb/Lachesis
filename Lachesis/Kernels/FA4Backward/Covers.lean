import Kernels.FA4Backward.Ownership
import Kernels.FA4Backward.Pre.Cleared

/-! # Exactly once, with the first zeros

Count every performed write at each physical accumulator byte. All
four bytes see one and the same list of updates. Only Q has a further
store, even when there are no contributing blocks. This proof uses
neither a numerical precondition nor a fixed coherence order. -/

namespace Lachesis.Backward
open Front Exec Setup

variable {S : Launches} {D : Setup S} {H : History S}
  {ls : List Loc} {y : Cell} {e : H.E} {l : Loc}

theorem Written.accumulator_byte (D : Setup S) (ok : H.Sound)
    (hy : y.Valid D.c) (bytes : bytesAt D.A.ℓ (accumulator D.c y) 4 = some ls)
    (hl : l ∈ ls) (wr : H.X.Writes e) (ni : ¬H.X.IsInit e) (hi : H.X.In e (none,l)) :
    (H.X.ctaOf e).1 = 1 ∧ Main.Reduction.Issued D H e ∨
      y.x = .q ∧ (H.X.ctaOf e).1 = 0 := by
  obtain ⟨i,a,loc⟩ := mapM_mem bytes _ hl
  have bound := List.mem_range.mp a
  obtain ⟨lo,up⟩ := Layout.accumulator_range D.inv.sizes (Layout.stored hy)
  rw [← Nat.add_sub_of_le (lo.trans (Nat.le_add_right _ i))] at loc
  have actual := Written.origin D ok (x:=.accum y.x)
    (o:=accumulator D.c y+i-D.c.base (.accum y.x)) (by omega) loc wr ni hi
  rcases actual with ⟨kind,z⟩|⟨_,_,m,h⟩|⟨_,eq,_⟩
  · rcases kind with h|h|h
    · cases h
    · cases h
    exact .inr ⟨Buffer.accum.inj h,z⟩
  · exact .inl ⟨m,h⟩
  cases eq

theorem History.covers {ev : Nat → H.E} (D : Setup S) (ex : S.prog.Executes H.runs H.X)
    (hc : S.prog.Complete H.runs) (hy : y.Valid D.c)
    (bytes : bytesAt D.A.ℓ (accumulator D.c y) 4 = some ls)
    (selected : ∀ l ∈ ls, ∀ e, Main.Reduction.Issued D H e →
      H.X.Writes e → H.X.In e (none,l) → e ∈ (labels D.c y).map ev) :
    H.Covers D.c y ls ev := by
  intro l hl
  by_cases hx : y.x = .q
  · obtain ⟨ls',z,hb,_,_,own,clear⟩ := Pre.clear_word D ex hc hy hx
    obtain rfl := Option.some.inj (hb.symm.trans bytes)
    have hz := (clear _ hl).1
    refine ⟨z,fun _ => ⟨hz,own⟩,?_⟩
    intro w wr ni hi
    rcases Written.accumulator_byte D (.inl ex) hy bytes hl wr ni hi with ⟨_,issued⟩|⟨_,hp⟩
    · exact .inl (selected l hl w issued wr hi)
    obtain ⟨t,who,eq⟩ := H.issuer ni
    obtain ⟨u,hu,pre⟩ := hz.2.2.2.2
    have ht : Pre.Active D t := ⟨eq.symm.trans hp⟩
    exact .inr ⟨hx,ht.unique ⟨pre⟩ (.inl ex) who hu wr hz.1 hi hz.2.2.1⟩
  have all := ex
  obtain ⟨_,_,cover,_⟩ := all
  obtain ⟨z,_⟩ := cover (.init (none,l)) (by simp [Prog.evAt])
  refine ⟨z,fun eq => (hx eq).elim,?_⟩
  intro w wr ni hi
  rcases Written.accumulator_byte D (.inl ex) hy bytes hl wr ni hi with ⟨_,issued⟩|⟨q,_⟩
  · exact .inl (selected l hl w issued wr hi)
  exact (hx q).elim

theorem History.exactly_once (D : Setup S) (ex : S.prog.Executes H.runs H.X)
    (hc : S.prog.Complete H.runs) (hy : y.Valid D.c)
    (bytes : bytesAt D.A.ℓ (accumulator D.c y) 4 = some ls) :
    ∃ ev : Nat → H.E, H.Covers D.c y ls ev ∧
      ((labels D.c y).map ev).Nodup ∧
      ∀ q ∈ labels D.c y, H.X.Writes (ev q) ∧ H.X.ctaOf (ev q) = (1,writer D.c y q) ∧
        H.X.fp (ev q) = ls.map (none,·) := by
  obtain ⟨ev,prod,nd,exactly⟩ := Main.Reduction.exact_once D ex hc
    (Main.Reduction.unique D (.inl ex)) hy bytes
  refine ⟨ev,History.covers D ex hc hy bytes (fun l hl e b wr hit =>
    (exactly l hl e).mp ⟨b,wr,hit⟩),nd,?_⟩
  intro q hq
  have len := (mapM_getElem? bytes).1.trans List.length_range
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil ls (by intro h; rw [h] at len; cases len)
  have mem := (exactly l hl (ev q)).mpr (List.mem_map.mpr ⟨q,hq,rfl⟩)
  exact ⟨mem.2.1,prod q hq⟩

end Lachesis.Backward
#print axioms Lachesis.Backward.History.exactly_once
