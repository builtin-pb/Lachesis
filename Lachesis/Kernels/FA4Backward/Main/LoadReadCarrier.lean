import Kernels.FA4Backward.Main.LoadReadOperand

/-! # Which even acquire hears each odd payload

Q and G use their own votes. A middle Qᵗ is resident before the next Q
vote. Kᵗ is resident before the first such vote, or the final Qᵗ vote
when there is just one iteration. -/

namespace Lachesis.Backward.Main.Issuer
open Front Setup Load

set_option maxHeartbeats 510000
set_option maxRecDepth 13000

variable {S : Launches} {D : Setup S} {t : S.Thread} {i j k : Nat} {z : Feed}

private theorem before_second (h : Active D t) (kind : z.localWord = false)
    (second : z.sectionNo (work D t) i = 1) :
    Feed.kt.pollAt false D t 0 ≤ z.pollAt false D t i := by
  have valid : Feed.kt.Valid false (work D t) 0 := ⟨h.tiles.1,by simp⟩
  have lt := (List.getElem?_eq_some_iff.mp (Feed.poll_index h valid)).1
  have sep : Feed.kt.sectionNo (work D t) 0 < 1 := by change 0 < 1; decide
  have mid := Book.apart _ sep lt
  have same : z.book false D t = Feed.kt.book false D t := by
    simp only [Feed.book,kind,show Feed.kt.localWord = false from rfl]
  unfold Feed.pollAt Feed.pageStart
  rw [second,same]
  exact le_trans mid.le (Nat.le_add_right _ _)

theorem Selected.carrier (who : Selected D t) (group : z.localWord = false)
    (ok : z.Valid false (work D t) i)
    (seen : z.pollAt false D t i < j) (afterKt : z = .kt → site D t 55 < j) :
    ∃ (y : Feed) (k : Nat), y.localWord = false ∧ y.Valid false (work D t) k ∧ y.releases (work D t) k ∧
      y.pollAt false D t k < j ∧
      ∀ u, Active D u → block u%2 ≠ 0 → work D u = work D t →
        z.pollAt false D u i ≤ y.pollAt false D u k := by
  have turn : i < work D t := ok.1
  by_cases release : z.releases (work D t) i = true
  · exact ⟨z,i,group,ok,release,seen,fun _ _ _ _ => le_rfl⟩
  by_cases kt : z = .kt
  · subst z
    obtain rfl := (ok.2 rfl).2
    have bound := afterKt rfl
    by_cases one : 1 = work D t
    · refine ⟨.qt,0,rfl,⟨turn,nofun⟩,by simp [Feed.releases,← one],?_,?_⟩
      · rw [last_word who.elect who.even (i:=0) one]
        exact bound
      intro u hu _ width
      apply before_second hu rfl
      simp [Feed.sectionNo,width,← one]
    have next : 0+1 < work D t := by omega
    refine ⟨.q,1,rfl,⟨next,nofun⟩,rfl,?_,?_⟩
    · rw [(next_words who.elect who.even next).1]
      unfold site at bound ⊢
      omega
    intro u hu _ _
    exact before_second hu rfl rfl
  have facts : z = .qt ∧ i ≠ work D t-1 := by
    simp [Feed.releases,kt] at release
    exact release
  obtain ⟨rfl,ne⟩ := facts
  have next : i+1 < work D t := by omega
  refine ⟨.q,i+1,rfl,⟨next,nofun⟩,rfl,?_,?_⟩
  · obtain ⟨q,_,qt,_⟩ := next_words who.elect who.even next
    rw [q]
    rw [qt] at seen
    unfold site at seen ⊢
    omega
  intro u _ odd width
  simp only [Feed.pollAt,Feed.pageStart,Feed.book,Feed.sectionNo,Feed.localWord,
    Feed.slot,Feed.oddSlot,odd,Bool.false_eq_true,or_false,reduceCtorEq,↓reduceIte,
    width,min_eq_left next.le,Nat.add_one_ne_zero]
  omega

end Lachesis.Backward.Main.Issuer
#print axioms Lachesis.Backward.Main.Issuer.Selected.carrier
