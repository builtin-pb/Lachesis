import Kernels.TopkMask.RadixRanking
import Kernels.TopkMask.RangeBin
import Kernels.TopkMask.RadixTeam

/-! # All uses of one aligned bin in one launch

Classify with a single lane and digit, independently of the choice
of record decomposition. This lets an arbitrary add at a given rank
be identified with the event in the three blocks' counting set. -/

namespace Lachesis.TopkMask.Radix
open Front Exec
set_option Elab.async false

variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t}
  {F : ∀ t, (T t).Finish} {κ : Fin S.launches.length} {g u s N i d n j k : Nat}
  {D : Schedule H.X} {e : H.E} {t : S.Thread} {op : Op Empty .thread}

inductive BinRole (T : ∀ t, H.Trace t) (F : ∀ t, (T t).Finish) (κ : Fin S.launches.length)
    (g u s N : Nat) (e : H.E) : Nat → Prop
  | clear {n : Nat} (event : Clear T κ g u s n e) : BinRole T F κ g u s N e (3*n)
  | add {t : S.Thread} {i d : Nat} {x : Ev (Option Nat × Loc)} (lane : BinLane κ g u t) (slot : s = (4*i+d)%3) (bound : i < N)
      (index : d < 4) (r : Row (T t) i) (event : ∀ r : Row (T t) i, Nonempty (r.At d 2 442 e x)) :
      BinRole T F κ g u s N e (3*(4*i+d)+1)
  | load {t : S.Thread} {i d : Nat} {x : Ev (Option Nat × Loc)} {r : Row (T t) i} (lane : BinLane κ g u t) (slot : s = (4*i+d)%3)
      (event : r.At d 5 466 e x) (quiet : ¬H.X.Writes e) : BinRole T F κ g u s N e (3*(4*i+d)+2)
  | reset {t : S.Thread} (event : H.Cleared κ g T F s u t e) : BinRole T F κ g u s N e (12*N+1)

theorem Timeline.classify (P : Timeline T F κ g u s N D)
    (hk : t.1 = κ) (hg : t.2.1.val/3 = g)
    (he : H.X.ev e = .own t (t,j) k (.acc ⟨stateWord t (4*u+1024*s),op⟩)) :
    ∃ n, BinRole T F κ g u s N e n := by
  obtain ⟨hu,h⟩ := (T t).bin_cases he P.lane P.slot
  have lane : BinLane κ g u t := ⟨hk,hg,hu⟩
  rcases h with ⟨i,d,hd,⟨r⟩,role⟩|⟨i,⟨r⟩,lead,slot,rfl,step⟩|⟨rfl,rfl,last⟩
  · rcases role with ⟨slot,issued⟩|⟨slot,lead,rfl,issued⟩|⟨slot,quiet,issued⟩
    · exact ⟨_,.add lane slot (P.lane_limit lane r.live) hd r issued⟩
    · obtain ⟨a⟩ := issued r
      exact ⟨_,.clear (.digit lane lead slot a)⟩
    · obtain ⟨a⟩ := issued r
      refine ⟨_,.load lane slot a ?_⟩
      intro writes
      rw [Writes,acc?,he] at writes
      have q : op.writes := by cases op <;> exact writes
      rw [quiet] at q
      cases q
  · obtain ⟨a⟩ := step r
    exact ⟨_,.clear (.copy lane lead slot a)⟩
  · obtain ⟨clear,pos,_⟩ := last (F t)
    refine ⟨_,.reset (t := t) ⟨hk,hg,hu,clear,?_⟩⟩
    rw [hu,←pos]
    exact he

theorem BinRole.rank (h : BinRole T F κ g u s N e n) (P : Timeline T F κ g u s N D) :
    Ranked D (Sites.ordinary S.launches[κ].ℓ g) s N e n := by
  cases h with
  | clear event => exact P.clear_rank event
  | add lane slot _ _ r event =>
    obtain ⟨a⟩ := event r
    exact P.add_rank lane slot a
  | load lane slot event => exact P.load_rank lane slot event
  | reset event => exact P.reset_rank event

theorem BinLane.member (ht : BinLane κ g u t) (A : Team T κ g i) :
    ∃ a < 3, (A a).thread u = t := by
  have lane : u < 1024 := ht.lane ▸ H.tid t
  have hg := ht.group
  refine ⟨t.2.1.val%3,by omega,?_⟩
  exact History.thread_inj _ (((A _).launch u lane).trans ht.launch.symm)
    (by rw [(A _).cta u lane]; omega) (((A _).lane u lane).trans ht.lane.symm)

theorem BinRole.middle (h : BinRole T F κ g u s N e n)
    (A : Team T κ g i) (hi : i < N) (hd : d < 4) (write : H.X.Writes e)
    (lo : 3*(4*i+d) ≤ n) (up : n ≤ 3*(4*i+d)+2) :
    Clear T κ g u s (4*i+d) e ∨ e ∈ A.sent d u := by
  cases h with
  | @clear k event =>
    obtain rfl : k = 4*i+d := by omega
    exact .inl event
  | @add t i' d' x lane _ _ index _ event =>
    obtain rfl : i' = i := by omega
    obtain rfl : d' = d := by omega
    obtain ⟨a,ha,rfl⟩ := lane.member A
    exact .inr (Team.mem_sent.mpr ⟨a,ha,x,event ((A a).body u)⟩)
  | load _ _ _ quiet => exact (quiet write).elim
  | reset => omega

end Lachesis.TopkMask.Radix
#print axioms Lachesis.TopkMask.Radix.BinRole.middle
