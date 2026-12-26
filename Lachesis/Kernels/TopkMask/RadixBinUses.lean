import Kernels.TopkMask.RadixRole
import Kernels.TopkMask.RadixGlobalBound

/-! # Touches of the currently visible bin

An issued copy into the scan array singles out a slot. The read and
each of the group's adds are in the same launch, the same lifetime
of that slot, and at either of two consecutive positions. -/

namespace Lachesis.TopkMask.Radix
open Front Exec Schedule
set_option Elab.async false

variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t}
  {F : ∀ t, (T t).Finish} {κ : Fin S.launches.length} {g u s N i d a n : Nat}
  {D : Schedule H.X} {e R : H.E} {x : Ev (Option Nat × Loc)}
  {A : Team T κ g i} {l : Option Nat × Loc}

theorem Team.lane (A : Team T κ g i) (a : Nat) (hu : u < 256) :
    BinLane κ g u ((A a).thread u) :=
  ⟨(A a).launch u (by omega),by rw [(A a).cta u (by omega)]; omega,(A a).lane u (by omega)⟩

theorem Clear.positive (h : Clear T κ g u s n e) : 0 < n := by
  cases h <;> omega

theorem Clear.word (h : Clear T κ g u s n e) :
    ∃ t : S.Thread, t.1 = κ ∧ H.Word e t 0 (3104*g+(4*u+1024*s)) ∧ H.X.wv e = .num 0 := by
  cases h with
  | digit lane _ _ step | copy lane _ _ step =>
    refine ⟨_,lane.launch,?_⟩
    rw [←lane.group]
    exact H.word_of_write step.event

theorem Clear.not_sent (h : Clear T κ g u s n e) (hu : u < 256) :
    e ∉ A.sent d u := by
  intro add
  obtain ⟨_,_,_,_,_,he⟩ := Team.increment hu add
  cases h with
  | digit _ _ _ step | copy _ _ _ step =>
    cases (Lachesis.Access.mk.inj (Ev.acc.inj (Event.own.inj
      (step.event.symm.trans he)).2.2.2)).2

structure Lifetime (A : Team T κ g i) (a d u : Nat) (R : H.E) (x : Ev (Option Nat × Loc))
    (F : ∀ t, (T t).Finish) (N : Nat) (D : Schedule H.X) where
  plan : Timeline T F κ g u ((4*i+d)%3) N D
  block : a < 3
  read : ((A a).body u).At d 5 466 R x

namespace Lifetime
variable (L : Lifetime A a d u R x F N D)
include L

theorem live : i < N :=
  L.plan.lane_limit (A.lane a L.plan.lane) ((A a).body u).live

theorem measured : Bin H.X (Team.fp g i d u) (A.sent d u) (A.count d u) R :=
  Team.bin L.block L.plan.lane L.read

theorem add (he : e ∈ A.sent d u) :
    Ranked D (Sites.ordinary S.launches[κ].ℓ g) ((4*i+d)%3) N e (3*(4*i+d)+1) := by
  obtain ⟨j,_,_,⟨step⟩⟩ := Team.mem_sent.mp he
  exact L.plan.add_rank (A.lane j L.plan.lane) rfl step

theorem load : Ranked D (Sites.ordinary S.launches[κ].ℓ g) ((4*i+d)%3) N R (3*(4*i+d)+2) :=
  L.plan.load_rank (A.lane a L.plan.lane) rfl L.read

theorem touch (he : e ∈ A.sent d u ∨ e = R) :
    H.X.fp e = Team.fp g i d u ∧ H.X.IsMemOp e ∧
    (∃ t : S.Thread, t.1 = κ ∧ H.X.thOf e = some t) ∧
    ∃ p, 3*(4*i+d) < p ∧ p ≤ 3*(4*i+d)+2 ∧
      Ranked D (Sites.ordinary S.launches[κ].ℓ g) ((4*i+d)%3) N e p := by
  rcases he with he|rfl
  · obtain ⟨t,ht,_,_,_,ev⟩ := Team.increment L.plan.lane he
    exact ⟨(L.measured.add _ he).1,.inr (add_word ev).2.1,
      ⟨t,ht,by simp [thOf,ev]⟩,_,Nat.lt_succ_self _,Nat.le_succ _,L.add he⟩
  · exact ⟨L.measured.load.2.2,.inl L.measured.load.1,
      ⟨_,(A.lane a L.plan.lane).launch,by simp [thOf,L.read.event]⟩,
      _,by omega,le_rfl,L.load⟩

theorem clear (pos : 0 < 4*i+d) :
    ∃ z, Clear T κ g u ((4*i+d)%3) (4*i+d) z := by
  have hd := L.read.hd
  have lane := A.lane a L.plan.lane
  have acq := (L.plan.load lane rfl L.read).1
  exact L.plan.cleared pos (by have := L.live; omega)
    (by rw [show (4*i+d)/4 = i by omega]; exact lane.active L.read) rfl
    (acq.reached le_rfl)

theorem loc (hl : l ∈ Team.fp g i d u) :
    ∃ b < 2^20, l = (none,.heap 0 b) := by
  have lane := A.lane a L.plan.lane
  have group : g < groups S.launches[κ].ℓ := by
    have group := H.cta ((A a).thread u)
    have g' : g < groups S.launches[((A a).thread u).1].ℓ := by
      have := lane.group
      omega
    exact (congrArg (fun k : Fin S.launches.length => g < groups S.launches[k].ℓ)
      lane.launch).mp g'
  obtain ⟨_,call⟩ := H.call κ
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hl
  have := List.mem_range.mp hb
  have := L.plan.lane
  refine ⟨_,?_,rfl⟩
  rw [Nat.add_assoc]
  exact call.state_bounds group (by omega)

end Lifetime
end Lachesis.TopkMask.Radix
#print axioms Lachesis.TopkMask.Radix.Lifetime.touch
