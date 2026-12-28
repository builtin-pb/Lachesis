import Kernels.FA4SplitContext.Stream

/-! # No read can receive a future launch's write

The time order through the inserted start holds all writes, including
effects of an asynchronous issue. This allows scheduler input reads to
be resolved before decoding the addresses written by forward and combine.
-/

namespace Lachesis.FA4SplitContext.History
open Front Exec

variable {c : Call} {S : Launches} {p f a : Launched} (H : History c S p f a)

/-- Recover an issuer from the naming part of ExecutesUpTo. The unit and
the issue need only be in the admitted prefix. -/
theorem issuer {e i : H.E} {b} (he : H.X.ev e = .unit i b) :
    ∃ t n r x, (H.runs t)[n]? = some r ∧ r.unit ≠ [] ∧ H.X.ev i = .own t (t,n) 0 x := by
  obtain ⟨_,_,_,hn,_⟩ := H.graph
  obtain ⟨t,n,u,_,r,_,_,hr,hb,hi,_⟩ := Prog.unit_name hn he
  have hu : r.unit ≠ [] := by rintro h; simp [h] at hb
  have present : (ownAt H.runs t n 0 u).isSome := by
    have h := hn i
    rw [hi] at h
    simp only [Prog.evAt,Option.map_eq_some_iff] at h
    obtain ⟨x,hx,_⟩ := h
    simp [hx]
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp present
  exact ⟨t,n,r,x,hr,hu,Prog.ev_own hn hi hx⟩

theorem source {w r : H.E} {l} {t : S.Thread} (rf : H.X.rf w l r)
    (reader : H.X.thOf r = some t) (ni : ¬H.X.IsInit w) :
    ∃ u : S.Thread, H.X.thOf w = some u ∧ u.1.val ≤ t.1.val := by
  have wr := (H.ok.wf.rf_wf _ _ _ rf).1
  have notLater (u : S.Thread) (early : 0 < u.1.val →
      ∃ e, H.X.IsStart e ∧ H.X.thOf e = some u ∧ H.X.Later e w) : u.1.val ≤ t.1.val := by
    by_contra! lt
    obtain ⟨e,start,et,later⟩ := early ((Nat.zero_le _).trans_lt lt)
    have grid : H.X.AfterGrid r e := ⟨t,reader,u,et,.inl ⟨start,H.prereq lt⟩⟩
    exact H.ok.time.2 w l r rf ((Come.of grid start).before grid later (.inl (.inl wr)))
  cases ev : H.X.ev w with
  | init => exact (ni (by simp [IsInit,ev])).elim
  | own u q k v =>
    refine ⟨u,by simp [thOf,ev],notLater u fun ht => ?_⟩
    have ne : v ≠ .asyncWait .start := by rintro rfl; simp [Writes,acc?,ev] at wr
    obtain ⟨e,h,po⟩ := H.started ht ev ne
    exact ⟨e,⟨_,_,_,h⟩,by simp [thOf,h],.inl po⟩
  | unit j b =>
    obtain ⟨u,n,_,_,hr,hu,issue⟩ := H.issuer ev
    refine ⟨u,by simp [thOf,ev,issue],notLater u fun ht => ?_⟩
    obtain ⟨e,h,po⟩ := H.after_entry ht issue (.inr ⟨_,_,rfl,hr,hu⟩)
    exact ⟨e,⟨_,_,_,h⟩,by simp [thOf,h],.inr ⟨j,by simp [issueOf,ev],po⟩⟩

#print axioms source
end Lachesis.FA4SplitContext.History
