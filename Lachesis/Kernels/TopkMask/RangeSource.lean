import Kernels.TopkMask.RangeWrote
import Proofs.Kit.LemLast

/-! # The key at a scalar read

For the same turn an overlapping key store must be the unique
writer of that vector component. Earlier turns are before the
store and later turns after the read by the inter-row order. -/

namespace Lachesis.TopkMask
open Front Exec VectorPass Stage
variable {S : Launches} {t u : S.Thread} {H : History S} {E F : H.E}
    {i j e n b : Nat} {T : ∀ t, H.Trace t}

theorem Stage.Wrote.fp (h : Wrote T i E t j e) : H.X.fp E = word t j e := by
  rw [fp_own h.event]
  simp only [Ev.fp,word,Lane.sharedWord,List.map_map]
  exact List.map_congr_left fun _ _ => rfl

namespace History

theorem key_unique (H : History S) {E F : H.E} {T : ∀ t, H.Trace t}
    (ha : Wrote T i E t j e) (hb : Wrote T i F u n b) (hl : H.X.Overlap E F) :
    t = u ∧ j = n ∧ e = b ∧ E = F := by
  obtain ⟨l,he,hf⟩ := hl
  rw [In,ha.fp] at he
  rw [In,hb.fp] at hf
  obtain ⟨rfl,rfl,rfl⟩ := Stage.overlap H ha.lane hb.lane he hf
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  exact ⟨rfl,rfl,rfl,inj ((ha.name name hn).trans (hb.name name hn).symm)⟩

theorem key_source (H : History S) {E F : H.E} {T : ∀ t, H.Trace t}
    {q : S.Thread × Nat} {s : Nat} {v : Val}
    (read : H.X.ev E = .own t q s (.acc ⟨Lane.keyWord t j,.read .weak .ret v⟩))
    (wrote : Wrote T i F u n b) (same : word u n b = Lane.keyWord t j)
    (cause : H.X.Cause F E)
    (writers : ∀ w, H.X.Writes w → H.X.Overlap w E → ¬H.X.IsInit w →
      ∃ i' u' n' b', Wrote T i' w u' n' b')
    (order : ∀ {w i' u' n' b'}, Wrote T i' w u' n' b' → H.X.Overlap w E →
      (i' < i → H.X.Cause w F) ∧ (i < i' → H.X.Cause E w)) :
    v = .num (key (logit S.launches[u.1].ℓ (assigned u i) (col u n b))) := by
  have rd : H.X.Reads E := by simp [Reads,acc?,read,Op.reads]
  have wr : H.X.Writes F := by simp [Writes,acc?,wrote.event,Op.writes]
  have ne : F ≠ E := by
    rintro rfl
    simp [Writes,acc?,read,Op.writes] at wr
  have fp : H.X.fp F = H.X.fp E := by
    rw [wrote.fp,same,fp_own read]
    simp only [Ev.fp,Lane.keyWord,List.map_map]
    exact List.map_congr_left fun _ _ => rfl
  have last : ∀ w, H.X.Writes w → H.X.Overlap w E → ¬H.X.IsInit w → w ≠ F → w ≠ E →
      H.X.Cause w F ∨ H.X.Cause E w := by
    intro w hw hl hi hn _
    obtain ⟨i',u',n',b',hw'⟩ := writers w hw hl hi
    rcases lt_trichotomy i' i with lt|eq|gt
    · exact .inl ((order hw' hl).1 lt)
    · subst i'
      have overlap : H.X.Overlap w F := by
        obtain ⟨l,h1,h2⟩ := hl
        exact ⟨l,h1,by rw [In,fp]; exact h2⟩
      exact (hn (H.key_unique hw' wrote overlap).2.2.2).elim
    · exact .inr ((order hw' hl).2 gt)
  have hv : H.X.rv E = H.X.wv F := by
    refine LemLast.rv_last H.ok rd rd.not_init wr fp (not_init_own wrote.event) ne cause last
      (.inr ⟨key (logit S.launches[u.1].ℓ (assigned u i) (col u n b)),8,
        by rw [wv,acc?,wrote.event]; rfl,?_,?_⟩)
    · rw [← fp,wrote.fp]
      intro l hl
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
      rw [H.shared_space]
      rfl
    · rw [← fp,wrote.fp,word,Lane.sharedWord,List.length_map,List.length_range]
      exact Radix.key_lt _
  simpa [rv,wv,acc?,read,wrote.event,Op.rv?] using hv

end History
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.History.key_unique
#print axioms Lachesis.TopkMask.History.key_source
