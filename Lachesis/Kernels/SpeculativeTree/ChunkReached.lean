import Kernels.SpeculativeTree.ChunkPhases
import Kernels.SpeculativeTree.ChunkStorage
import Kernels.SpeculativeTree.ChunkPath
import Kernels.SpeculativeTree.ChunkRaw

/-! # The leaders reached by an observed load or output

Every actual access beyond a barrier implies an actual arrival at
that barrier by each participant. Earlier warp offers and stores are
then available even for an incomplete grid. -/
namespace Lachesis.SpeculativeTree.Chunk
open Front Exec
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t u : S.Thread} {i j k m : Nat}

def Relevant (H : History S programs n calls) (t : S.Thread) (i : Nat) (y : Ev Location) : Prop :=
  H.barAt t i ∨ y = .exit ∨ ∃ a : Access Location Empty .thread, y = .acc a ∧
    (LocalByte a ∨ a.op.writes ∧ ∃ l ∈ a.fp, ¬Raw.internal t l)

def Through (H : History S programs n calls) (κ : Nat) : Prop :=
  ∀ {u : S.Thread}, u.1.val = κ → ∀ Q : Plan H u,
    ∀ ⦃e : H.E⦄ ⦃i k y⦄, H.X.ev e = .own u (u,i) k y → Relevant H u i y → i < Q.lane.cut

theorem through {κ : Nat} (G : Transfers H)
    (present : ∀ u : S.Thread, u.1.val = κ → H.Present u) : Through H κ :=
  fun hu Q _ _ _ _ he _ => (Q.aligned G (fun v hv => present v (hv.trans hu))).seen he

noncomputable def view (H : History S programs n calls) (t : S.Thread)
    (ht : t.1.val%3 = 1) : Plan H t :=
  Classical.choose (plan H ht (Classical.choice (H.of_issued t (Permit calls t))))

/-- A fixed block, using its own thread outside the domain. -/
def member (t : S.Thread) (u : Nat) : S.Thread :=
  ⟨t.1,t.2.1,if h : u < S.launches[t.1].ℓ.nthreads then ⟨u,h⟩ else t.2.2⟩

theorem member_val (H : History S programs n calls) (ht : t.1.val%3 = 1) (hu : i < 1024) :
    (member t i).2.2.val = i := by
  have lt : i < S.launches[t.1].ℓ.nthreads := by
    rw [KLaunch.nthreads,(H.chunk_shape ht).2.1]
    exact hu
  dsimp only [member]
  rw [dite_eq_left lt]

noncomputable def blockTrace (H : History S programs n calls) (t : S.Thread)
    (ht : t.1.val%3 = 1) (u : Nat) := (view H (member t u) ht).d

theorem block_zero (H : History S programs n calls) (ht : t.1.val%3 = 1)
    (hz : t.2.2.val = 0) : blockTrace H t ht 0 = (view H t ht).d := by
  have he : member t 0 = t :=
    AllReduce.thread_ext rfl rfl ((member_val H ht (by decide : 0 < 1024)).trans hz.symm)
  have congr {a b : S.Thread} (h : a = b) (ha : a.1.val%3 = 1) (hb : b.1.val%3 = 1) :
      (view H a ha).d = (view H b hb).d := by cases h; rfl
  exact congr he ht ht

namespace Plan
variable (Q : Plan H t)
include Q

theorem event {e : H.E} {y}
    (he : H.X.ev e = .own t (t,i) k y) (hi : i < Q.lane.cut) :
    let x := calls (t.1.val/3)
    ∃ r, ∃ j : Nat, (i,r) ∈ Q.d.events x t ∧ (r.own[k]?).bind (·[j]?) = some y := by
  obtain ⟨a,b,eq,h⟩ := H.own he
  obtain rfl : i = a := (Prod.mk.inj eq).2
  rw [ownAt,Q.lane.agree i hi] at h
  rcases (Q.walk.path.at_step (Nat.zero_le i) (hi.trans_le (Meet.upper Q.walk))).2 with eq|hm
  · simp [eq] at h
  · exact ⟨_,b,hm,h⟩

theorem reached (ok : Through H t.1.val) (hk : t.1 = u.1) (hc : t.2.1.val = u.2.1.val)
    {e : H.E} {y} (he : H.X.ev e = .own u (u,j) k y)
    (lt : m < H.barIndex u j) (tb : H.X.tcgen05 e = false := by simp [tcgen05, *]) :
    ∃ i < Q.lane.cut, H.barAt t i ∧ phaseAt (calls (t.1.val/3)) t i = m ∧
      (∀ b < i, Covered H t b) := by
  obtain ⟨a,arr,ord,_⟩ := H.prior_arrival he hk hc lt tb
  obtain ⟨i,_,hi,tag,v,ha⟩ := H.bar_arrival u arr
  have cut := ok rfl Q ha (.inl hi)
  refine ⟨i,cut,hi,(Q.phase cut.le).symm.trans (tag.symm.trans ord),?_⟩
  exact fun _ h _ _ _ ev => H.earlier ha (.inl h) ev

theorem prior (ok : Through H t.1.val) (hk : t.1 = u.1) (hc : t.2.1.val = u.2.1.val)
    {e : H.E} {y} (he : H.X.ev e = .own u (u,j) k y)
    (lt : m < H.barIndex u j) (tb : H.X.tcgen05 e = false)
    (hi : phaseAt (calls (t.1.val/3)) t i = m)
    (no : ¬barrierAt (calls (t.1.val/3)) t i) :
    i < Q.lane.cut ∧ Covered H t i := by
  obtain ⟨b,cut,hb,hp,all⟩ := Q.reached ok hk hc he lt tb
  have bar := (Q.barrier cut).mp hb
  have bef : i < b := by
    rcases lt_trichotomy i b with h|rfl|h
    · exact h
    · exact (no bar).elim
    have mono : Monotone (phaseAt (calls (t.1.val/3)) t) :=
      monotone_nat_of_le_succ (fun k => by rw [phase_step]; omega)
    have less := mono (show b+1 ≤ i from h)
    rw [phase_step,ite_eq_left bar,hp,hi] at less
    omega
  exact ⟨bef.trans cut,all i bef⟩

theorem last (ok : Through H t.1.val) (hk : t.1 = u.1) (hc : t.2.1.val = u.2.1.val)
    {e : H.E} {y} (he : H.X.ev e = .own u (u,j) k y)
    (lt : 4 < H.barIndex u j) (tb : H.X.tcgen05 e = false) :
    meetAt (calls (t.1.val/3)) t 15 < Q.lane.cut := by
  obtain ⟨i,cut,hb,hp,_⟩ := Q.reached ok hk hc he lt tb
  exact (after_phase hp ((Q.barrier cut).mp hb)) ▸ cut

end Plan
end Lachesis.SpeculativeTree.Chunk
