import Kernels.TopkMask.RadixSource
import Kernels.TopkMask.RadixSync
import Kernels.TopkMask.RadixTiming
import Kernels.TopkMask.Spin

/-! # From successful leader operations to the histogram schedule

Each poll sees a later or equal increment in coherence than every mark
it has covered. Thus it synchronizes directly with *all* earlier
releases, even across a copy row with no digit operations. -/

namespace Lachesis.TopkMask.History
open Front Exec Radix

variable {S : Launches} (H : History S) {word : List (Option Nat × Loc)}
  {A : Finset H.E} {phase cta : H.E → Nat}

/-- A mark's issuer and its raw counter address. The execution maps
this footprint to the cached word shared by all the calls. -/
def Mark (raw : List (Option Nat × Loc)) (a : H.E) (t : S.Thread) (ret : Option (Use .thread)) :=
  ∃ p j v, H.X.ev a = .own t p j (.acc ⟨raw, .rmw (.strong (.relaxed, .relaxed) .gpu)
    (.atom (.alu (.add 32)) [1] 4) ret v⟩)

/-- The fence announcing an increment. -/
def Announces (κ : Fin S.launches.length) (raw : List (Option Nat × Loc))
    (A : Finset H.E) (phase : H.E → Nat) (m : Nat) (x : H.E) : Prop :=
  ∃ a ∈ A, phase a = m ∧ ∃ t : S.Thread, t.1 = κ ∧
    ∃ q i ret, H.X.ev x = .own t q i (.fence (.thread .acqRel .gpu)) ∧
      H.Mark raw a t ret ∧ H.X.po x a

/-- Only the second event of a spin contributes the acquire. -/
def Polls (κ : Fin S.launches.length) (raw word : List (Option Nat × Loc))
    (m : Nat) (r : H.E) : Prop :=
  3 * (m+1) ≤ 318 ∧ H.X.fp r = word ∧ ∃ t : S.Thread, t.1 = κ ∧
    ∃ q i v, H.X.ev r = .own t q i (.acc ⟨raw, .read (.strong .acquire .gpu)
      (.wait (.cmp .lt 32 true (3 * (m+1)) true)) v⟩)

/-- K923 in the winning block. -/
def WinsReset (κ : Fin S.launches.length) (raw : List (Option Nat × Loc)) (A : Finset H.E)
    (m : Nat) (y : H.E) : Prop :=
  ∃ b ∈ A, H.X.rv b = .num (3*(m+1) - 1) ∧ ∃ t : S.Thread, t.1 = κ ∧
    H.Mark raw b t (some .ret) ∧
    ∃ q i, H.X.ev y = .own t q i (.fence (.thread .acquire .gpu)) ∧ H.X.po b y

/-- The two raw word names here have different roles. The counter
events use raw, while the mapped counter footprint is word. The
address in the result is that of the histogram bin being ordered. -/
def counterSchedule (M : Meetings H.X word A phase cta) (κ : Fin S.launches.length)
    (raw : List (Option Nat × Loc)) (ordinary : Nat → Bool) (address : Option Nat)
    (bytes : ∀ l ∈ word, (H.X.space l).bits = 8)
    (marks : ∀ b ∈ A, ∃ t : S.Thread, t.1 = κ ∧ ∃ ret, H.Mark raw b t ret)
    (outside : ∀ m r, H.Polls κ raw word m r → ∀ w l, H.X.rf w l r → w ∉ A →
      (H.X.IsInit w ∨ H.X.AtomicWith w r ∨ ∀ b ∈ A, H.X.co w b) ∧
      ∀ i, (H.X.fp w)[i]? = some l → (H.X.wv w).part 8 i = some 0) :
    Schedule H.X where
  address := address
  release i := H.Announces κ raw A phase (meeting ordinary i)
  acquire j y := H.Polls κ raw word (meeting ordinary j) y ∨
    H.WinsReset κ raw A (meeting ordinary j) y
  chain i j x y le hx hy := by
    obtain ⟨a, ha, hm, t, ht, q, k, ret, ex, ⟨p, l, v, ea⟩, px⟩ := hx
    have order {b} (hb : b ∈ A) (covered : 3 * (meeting ordinary j + 1) ≤ H.X.rank A b + 1) :
        a = b ∨ H.X.co a b := by
      have upper := (M.marks H.ok).upper ha
      rw [hm] at upper
      have := meeting_mono ordinary le
      have hle : H.X.rank A a ≤ H.X.rank A b := by omega
      exact hle.eq_or_lt.imp (M.unique H.ok ha hb) (M.co_iff H.ok ha hb).2
    rcases hy with poll | exit
    · have other := outside _ _ poll
      obtain ⟨bound, fp, u, hu, q', k', value, er⟩ := poll
      have atomic (b : H.E) (hb : b ∈ A) : H.X.AtomicWith b y := by
        obtain ⟨w, hw, _, _, _, _, eb⟩ := marks b hb
        exact (H.gpu_strong eb er (hw.trans hu.symm)).atomic
      have reads : H.X.Reads y := by rw [Reads, acc?, er]; rfl
      have source := M.toCounter.poll_source H.ok reads fp bytes atomic other
      have answer : (Cond.cmp .lt 32 true (3 * (meeting ordinary j + 1)) true).eval (H.X.rv y)
          = some true := by
        rw [show H.X.rv y = value by rw [rv, acc?, er]; rfl]
        exact beq_iff_eq.mp (H.ok.blocks_answers er rfl)
      obtain ⟨b, hb, src, covered, _⟩ := M.answered H.ok bound source answer
      obtain ⟨w, hw, _, _, _, _, eb⟩ := marks b hb
      exact .inr ⟨H.counter_poll_sync M.toCounter ha hb (order hb covered) src ex ea px eb er
        (ht.trans hu.symm) (hw.trans hu.symm), by simp [IsRestrictedFence, ex],
        by simp [IsRestrictedFence, er]⟩
    · obtain ⟨b, hb, value, u, hu, ⟨_, _, _, eb⟩, _, _, ey, py⟩ := exit
      rw [M.reads H.ok hb] at value
      have := Val.num.inj value
      rcases order hb (by omega) with rfl | co
      · exact .inl (CausalPo.ordinary (H.graph.po_trans px py)
          (by simp [tcgen05, ex]) (by simp [tcgen05, ey]))
      · exact .inr ⟨H.counter_exit_sync M.toCounter ha hb co ex ea px eb ey py (ht.trans hu.symm),
          by simp [IsRestrictedFence, ex], by simp [IsRestrictedFence, ey]⟩

end Lachesis.TopkMask.History

#print axioms Lachesis.TopkMask.History.counterSchedule
