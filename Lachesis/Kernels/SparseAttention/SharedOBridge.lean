import Kernels.SparseAttention.GrantBegin

/-! # Crossing an arbitrary named turn before the receiving instruction -/

namespace Lachesis.SparseAttention.Memory.Panel
open Front Exec Named History

variable {k : KLaunch} {d : KDecoded} {H : History k d} {s t : Thread k}
    {i j n g l : Nat} {b : Bar} {a q x y : H.E} {u v : Val}

theorem bridge (same : s.1 = t.1) (mem : Member s b)
    (past : H.Past t j)
    (lt : turn (H.runs s) s.1 b i < turn (H.runs t) t.1 b j) :
    ∃ g a w l q u v, i ≤ g ∧ l < j ∧
      turn (H.runs s) s.1 b g+1 = turn (H.runs t) t.1 b j ∧
      H.X.ev a = .own s (s,g) 2 (arrival s.1 b w) ∧
      H.X.ev q = .own t (t,l) 3 (passage t.1 b u v) ∧ H.X.Sync a q := by
  cases eq : turn (H.runs t) t.1 b j with
  | zero => omega
  | succ n =>
    obtain ⟨l,lj,tl,r,u,v,hr,m⟩ := Named.previous eq
    obtain ⟨q,hq⟩ := past _ lj _ le_rfl (p := 3) (q := 0)
      (z := passage t.1 b u v) (by rw [own_at hr,m.2]; rfl)
    obtain ⟨a,g,w,tg,ha,_,sync⟩ := Named.prior hq same mem
    rw [tl,← same] at tg
    rw [← same] at ha
    refine ⟨g,a,w,l,q,u,v,?_,lj,by omega,ha,hq,sync⟩
    by_contra! le
    obtain ⟨_,_,hr,mk⟩ := Grant.found ha
    have up := turn_mono (rs := H.runs s) (c := s.1) (b := b) (show g+1 ≤ i from le)
    rw [turn_succ hr mk] at up
    omega

theorem beforeBell {R : Rec} (ha : H.X.ev a = .own s (s,g) 2 (arrival s.1 b u))
    (le : i ≤ g) (hr : (H.runs s)[i]? = some R) (short : ∃ y, R.own[0]? = some [y]) : i < g := by
  refine lt_of_le_of_ne le ?_
  rintro rfl
  obtain ⟨_,_,hr',mk⟩ := Grant.found ha
  cases hr.symm.trans hr'
  rcases Named.classify (H.past_of ha) hr with no|⟨_,_,_,_,_,rfl⟩
  · exact no.own _ (List.mem_of_getElem? mk.1) _ (List.mem_singleton_self _)
      s.1 b.id (by simp)
  · simp [Named.record,Tree.met] at short

end Lachesis.SparseAttention.Memory.Panel
#print axioms Lachesis.SparseAttention.Memory.Panel.bridge
