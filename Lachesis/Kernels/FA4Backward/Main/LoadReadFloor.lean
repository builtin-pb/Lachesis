import Kernels.FA4Backward.Main.LoadReadProbe
import Kernels.FA4Backward.Main.ReductionSource
import Kernels.FA4Backward.Main.LoadReadUsePoll

/-! # Phase labels for the acquiring events

Poll ordinals are derived from the script and strictly increase in
phase. The sole shared interval in this calculation is the last one
for +312, which contains both the last fill test and the drain test. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 1400000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {q : H.E} {w : Word} {i j n m : Nat} {z : Feed} {b : Bool}

namespace Feed

theorem poll_index (h : Active D t) (ok : z.Valid b (work D t) i) :
    ((z.book b D t).turn (z.sectionNo (work D t) i))[z.slot b D t i]? =
      some (z.poll b t i) := by
  cases b
  · exact use_poll D t ok
  exact load_poll h ok

theorem poll_get (h : Active D t) (who : z.roleOf b t) (ok : z.Valid b (work D t) i) :
    (Main.actions D t)[z.pollAt b D t i]? = some (z.poll b t i) :=
  (book_exact D who).get ok.bound (poll_index h ok)

theorem poll_order (h : Active D t) (ok : z.Valid b (work D t) j) (lt : i < j) :
    z.pollAt b D t i < z.pollAt b D t j := by
  have hi := (List.getElem?_eq_some_iff.mp (poll_index h (phase_before ok lt))).1
  by_cases step : z.sectionNo (work D t) i < z.sectionNo (work D t) j
  · exact lt_of_lt_of_le (Book.apart _ step hi) (Nat.le_add_right _ _)
  have eq : z = .qt := by
    by_contra ne
    simp only [sectionNo,ite_eq_right ne] at step
    exact step lt
  subst z
  have s := ok.1
  cases b
  · exact (step (advancing .qt lt s)).elim
  have bound : j ≤ work D t := s
  simp only [sectionNo,↓reduceIte] at step
  have last : j = work D t := by omega
  have same : Feed.qt.sectionNo (work D t) i = Feed.qt.sectionNo (work D t) j := by
    simp only [sectionNo,↓reduceIte]
    omega
  unfold pollAt pageStart
  rw [same]
  apply Nat.add_lt_add_left
  have diff : i ≠ work D t := by omega
  simp only [slot,loading,↓reduceIte,ite_eq_right diff,ite_eq_left last]
  split <;> omega

end Feed

def Wait (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (w : Word) (m : Nat) (q : H.E) : Prop :=
  (∃ (t : S.Thread) (z : Feed) (b : Bool) (i : Nat) (v : Val),
    Active D t ∧ z.roleOf b t ∧ z.Valid b (work D t) i ∧
    w = .mb (block t) (z.offset (!b)) ∧ m = Feed.phase b i ∧
    H.X.ev q = .own t (t,pos t (z.pollAt b D t i)) 1
      (.acc ⟨sharedBytes (block t) (z.offset (!b)) 8,
        .read (.strong .acquire (z.testScope b t)) (.wait (.parity (m%2 == 0))) v⟩)) ∨
  ∃ (t : S.Thread) (z : Feed) (v : Val), Active D t ∧ warp t = 13 ∧
    z.Probe (work D t) m ∧ w = .mb (block t) z.ready ∧
    H.X.ev q = .own t (t,pos t (z.probeAt D t m)) 1
      (.acc ⟨sharedBytes (block t) z.ready 8,
        .read (.strong .acquire .cluster) (.wait (.parity (m%2 == 0))) v⟩)

theorem Wait.words (hq : Wait D H pos w m q) :
    ∃ c p, w = .mb c p ∧ p ∈ [0,8,16,24,32,40,48,56,304,312,320] := by
  rcases hq with ⟨t,z,b,i,_,_,_,ok,ew,_⟩|⟨t,z,_,_,_,_,ew,_⟩
  · exact ⟨_,_,ew,z.full_or_empty _ (fun h => by rw [(ok.2 h).1]; rfl)⟩
  exact ⟨_,_,ew,z.full_or_empty true fun _ => rfl⟩

theorem Wait.acquire (hq : Wait D H pos w m q) :
    Ring.Acquire H.X q (.parity (m%2 == 0)) := by
  rcases hq with ⟨_,_,_,_,_,_,_,_,_,_,e⟩|⟨_,_,_,_,_,_,_,e⟩ <;>
    exact ⟨_,_,_,_,_,_,e⟩

theorem Wait.bytes (hq : Wait D H pos w m q) : H.X.fp q = w.bytes := by
  rcases hq with ⟨_,_,_,_,_,_,_,_,rfl,_,e⟩|⟨_,_,_,_,_,_,rfl,e⟩ <;>
    exact (fp_own e).trans (Reduction.shared_map S _ _ 8)

theorem poll_prior (h : Active D t) (who : z.roleOf b t) (ok : z.Valid b (work D t) i)
    (emb : (schedule (Main.actions D) (finish D) t).Embedding H t (Main.actions D t) (pos t))
    {k x} (present : H.X.ev q = .own t (t,n) k x)
    (lt : pos t (z.pollAt b D t i) < n) :
    ∃ r, Wait D H pos (.mb (block t) (z.offset (!b))) (Feed.phase b i) r ∧ H.X.po r q := by
  obtain ⟨r,m,hr,form,_⟩ :=
    emb.prior (i:=n) ⟨q,k,x,present⟩ lt (Feed.poll_get h who ok)
  obtain ⟨u,rfl⟩ := form.1.1
  obtain ⟨a,ev⟩ := H.earlier present (n:=1) (j:=0)
    (z:=.acc ⟨sharedBytes (block t) (z.offset (!b)) 8,
       .read (.strong .acquire (z.testScope b t)) (.wait (.parity (Feed.phase b i%2 == 0))) (u.own 1)⟩)
    (.inl lt) (by rw [ownAt,hr]; rfl)
  exact ⟨a,.inl ⟨t,z,b,i,u.own 1,h,who,ok,rfl,rfl,ev⟩,H.po ev present (.inl lt)⟩

theorem probe_prior (h : Active D t) (who : warp t = 13) (ok : z.Probe (work D t) i)
    (emb : (schedule (Main.actions D) (finish D) t).Embedding H t (Main.actions D t) (pos t))
    {k x} (present : H.X.ev q = .own t (t,n) k x)
    (lt : pos t (z.probeAt D t i) < n) :
    ∃ r, Wait D H pos (.mb (block t) z.ready) i r ∧ H.X.po r q := by
  obtain ⟨r,m,hr,form,_⟩ :=
    emb.prior (i:=n) ⟨q,k,x,present⟩ lt (Feed.probe_get h who ok)
  obtain ⟨u,rfl⟩ := form.1.1
  obtain ⟨a,ev⟩ := H.earlier present (n:=1) (j:=0)
    (z:=.acc ⟨sharedBytes (block t) z.ready 8,
       .read (.strong .acquire .cluster) (.wait (.parity (i%2 == 0))) (u.own 1)⟩)
    (.inl lt) (by rw [ownAt,hr]; rfl)
  exact ⟨a,.inr ⟨t,z,u.own 1,h,who,ok,rfl,ev⟩,H.po ev present (.inl lt)⟩

theorem Wait.floor (hq : Wait D H pos w (j+2) q)
    (emb : ∀ ⦃t⦄, Active D t →
      (schedule (Main.actions D) (finish D) t).Embedding H t (Main.actions D t) (pos t)) :
    ∃ r, Wait D H pos w (j+1) r ∧ H.X.po r q := by
  rcases hq with hq|⟨t,z,_,h,who,ok,rfl,ev⟩
  case inr =>
    have past := ok.prev (Nat.succ_pos _)
    exact probe_prior h who past (emb h) ev
      ((emb h).mono (Feed.probe_order h past ok (Nat.lt_succ_self _)))
  obtain ⟨t,z,b,i,_,h,who,ok,rfl,phase,ev⟩ := hq
  have lt : i-1 < i := by unfold Feed.phase at phase; split at phase <;> omega
  have eq : j+1 = Feed.phase b (i-1) := by
    unfold Feed.phase at phase ⊢
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at phase ⊢ <;> omega
  rw [eq]
  exact poll_prior h who (Feed.phase_before ok lt) (emb h) ev ((emb h).mono (Feed.poll_order h ok lt))

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Wait.floor
