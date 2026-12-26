import Kernels.TopkMask.Posts
import Kernels.TopkMask.RangeState
import Kernels.TopkMask.LaneExits

/-! # Marks and polls recovered at known positions -/

namespace Lachesis.TopkMask.History
open Front Exec
set_option Elab.async false
variable {S : Launches} {H : History S} {t : S.Thread}
  {i j u k m pc : Nat} {e : H.E} {x y : Ev (Option Nat × Loc)} {r : Record}

namespace Trace
variable {T : H.Trace t}

theorem exact_at (T : H.Trace t) (he : H.X.ev e = .own t (t,T.path.pos j) k x)
    (hit : T.seq.full[j]? = some (pc,r)) (only : r.own[k]? = some [y]) :
    j < T.path.count ∧ x = y := by
  obtain ⟨b,seen,p,z,l,atB,hb,own⟩ := T.cover he
  obtain rfl : b = j := T.path.inc.injective hb
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj (atB.symm.trans hit))
  rw [only,Option.bind_some] at own
  exact ⟨seen,List.mem_singleton.mp (List.mem_of_getElem? own)⟩

theorem before_reset (T : H.Trace t) (he : H.X.ev e = .own t (t,T.path.pos (T.seq.endPos+j)) k x)
    (seen : T.seq.endPos+j < T.path.count) : T.Knows T.seq.count :=
  fun _ h => T.earlier_limit he seen h ((T.seq.k_lt h).trans_le (Nat.le_add_right _ _))

theorem reset_phase (h : T.Knows T.seq.count) :
    (T.seq.atRow T.seq.count).phase = Sites.phase S.launches[t.1].ℓ (t.2.1.val/3) T.seq.count :=
  (T.counters le_rfl h).1

namespace Post
variable (a : Post T i u)

def phase (_ : Post T i u) := Sites.phase S.launches[t.1].ℓ (t.2.1.val/3) i + u

def markEvent : Ev (Option Nat × Loc) :=
  .acc ⟨stateWord t 3080,.rmw (.strong (.relaxed,.relaxed) .gpu)
    (.atom (.alu (.add 32)) [1] 4) none a.old⟩

def pollEvent : Ev (Option Nat × Loc) :=
  .acc ⟨stateWord t 3080,.read (.strong .acquire .gpu)
    (.wait (.cmp .lt 32 true (3*(a.phase+1)) true)) a.read⟩

def Marked (e : H.E) : Prop :=
  H.X.ev e = .own t (t,T.path.pos (a.index+1)) 0 a.markEvent

def Polled (e : H.E) : Prop :=
  H.X.ev e = .own t (t,T.path.pos (a.index+2)) 1 a.pollEvent

theorem before_exit : a.phase < Sites.phase S.launches[t.1].ℓ (t.2.1.val/3) T.seq.count :=
  Sites.phase_across a.valid a.live

theorem mark_at (he : H.X.ev e = .own t (t,T.path.pos (a.index+1)) 0 x) :
    a.index+1 < T.path.count ∧ x = a.markEvent :=
  T.exact_at he a.second rfl

theorem poll_at (he : H.X.ev e = .own t (t,T.path.pos (a.index+2)) 1 x) :
    a.index+2 < T.path.count ∧ x = a.pollEvent :=
  T.exact_at he a.third rfl

theorem test_at (he : H.X.ev e = .own t (t,T.path.pos (a.index+2)) 0 x) :
    a.index+2 < T.path.count ∧ x = .acc ⟨stateWord t 3080,.read (.strong .acquire .gpu)
      (.test (.cmp .lt 32 true (3*(a.phase+1)) true)) a.test⟩ :=
  T.exact_at he a.third rfl

theorem poll_before (he : H.X.ev e = .own t (t,T.path.pos j) k x)
    (seen : j < T.path.count) (lt : a.index+2 < j) :
    ∃ f, a.Polled f ∧ H.X.po f e :=
  T.prior seen he (.inl lt) a.third (l := 0) rfl

theorem mark_before (he : H.X.ev e = .own t (t,T.path.pos j) k x)
    (seen : j < T.path.count) (lt : a.index+1 < j) :
    ∃ f, a.Marked f ∧ H.X.po f e :=
  T.prior seen he (.inl lt) a.second (l := 0) rfl

theorem marked_release (p : a.Marked e) :
    ∃ f, H.X.ev f = .own t (t,T.path.pos a.index) 0 (.fence (.thread .acqRel .gpu)) ∧
      H.X.po f e :=
  T.prior (a.mark_at p).1 p (.inl (Nat.lt_succ_self _)) a.first (l := 0) rfl

theorem precedes (all : T.Knows T.seq.count) : a.index+3 < T.seq.endPos := by
  apply a.toSite.after
  have eq := T.exit_weight 0
  rw [List.take_zero,weight.nil,Nat.add_zero,Nat.add_zero,(T.counters le_rfl all).2] at eq
  rw [eq]
  exact (Sites.slot_lt a.valid).trans_le ((Sites.growing _ _).monotone a.live)

end Post
end Trace
end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.Trace.Post.precedes
