import Kernels.MoeDispatch.Exchange.Tick

/-! # Phase reads after a completed update -/

namespace Lachesis.Dispatch.Exchange.Clock
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} (K : Clock H)
  {r i j : Nat} {e w : H.E} {t : S.Thread} {q k sem v}

theorem subsequent (hr : r < 8) (hw : K.tick j r w)
    (he : H.X.ev e = .own t q k (.acc ⟨heapBytes t.1.val r 0 4,.read sem .ret v⟩))
    (rank : t.1.val%8 = r) (active : t.1.val/8%6 ≠ 3) (lt : t.1.val < updater j r) : H.X.Cause e w := by
  obtain ⟨u,_,_,_,_,_,_,_,idx,_,ev,_⟩ := K.update hw
  unfold updater launch at idx lt
  have a : t.1.val/8/6 = t.1.val/48 := Nat.div_div_eq_div_mul _ 8 6
  have b : u.1.val/8/6 = u.1.val/48 := Nat.div_div_eq_div_mul _ 8 6
  refine H.stream_cause (u := t) (t := u) (by simp [thOf,he]) (by simp [thOf,ev])
    (by omega) (by omega) ?_ (by simp [Plain,tcgen05,issueOf,ev]) (proxy_own ev)
  rcases Nat.mod_two_eq_zero_or_one j with h|h <;> omega

theorem following (hr : r < 8) (hw : K.tick i r w)
    (he : H.X.ev e = .own t q k (.acc ⟨heapBytes t.1.val r 0 4,.read sem .ret v⟩))
    (rank : t.1.val%8 = r) (active : t.1.val/8%6 ≠ 3) (lt : t.1.val < updater (i+1) r) (cause : H.X.Cause w e) :
    v = .num (tag C.before i) := by
  have read : H.X.Reads e := by simp [Reads,acc?,he,Op.reads]
  have nw : ¬H.X.Writes e := by simp [Writes,acc?,he,Op.writes]
  have fp := H.heap_own he (H.buffers_at t.1 hr).memory
  have after (j : Nat) (z : H.E) (gt : i < j) (hz : K.tick j r z) : H.X.Cause e z := by
    refine K.subsequent hr hz he rank active ?_
    rcases (show i+1 ≤ j from gt).eq_or_lt with eq|jl
    · rwa [←eq]
    exact lt.trans (earlier hr jl rfl rfl).1
  have value := K.received hr hw read fp
    (fun _ hit => K.full hr hw cause fp nw after hit read) (K.advance hr hw)
  rw [rv,acc?,he] at value
  exact value

include K in
/-- Dispatch, sanitize and combine read a phase between two updates. -/
theorem phase (hr : r < 8) (idx : t.1.val = grid i r ∨
    i%2 = 0 ∧ t.1.val = launch (i/2) 2 r)
    (he : H.X.ev e = .own t q k (.acc ⟨heapBytes t.1.val r 0 4,.read .weak .ret v⟩))
    (past : H.PastGrid e) : v = .num (tag C.before i) := by
  have bound := H.contract.bound t.1
  have et : H.X.thOf e = some t := by simp [thOf,he]
  unfold grid launch at idx
  have pos : updater i r < t.1.val ∧ t.1.val < updater (i+1) r ∧ t.1.val%8 = r := by
    unfold updater launch
    rcases Nat.mod_two_eq_zero_or_one i with h|h <;> omega
  obtain ⟨w,hw⟩ := K.finished (i := i) (by omega) hr (by
    intro u hu
    have rank : u.1.val%8 = r := by unfold updater launch at hu; omega
    exact H.grid_exit et past (hu.trans_lt pos.1) (rank.trans pos.2.2.symm))
  obtain ⟨u,_,_,_,_,_,_,_,hu,_,ev,_⟩ := K.update hw
  have rank : u.1.val%8 = r := by unfold updater launch at hu; omega
  have active : t.1.val/8%6 ≠ 3 := by
    rcases Nat.mod_two_eq_zero_or_one i with h|h <;> omega
  exact K.following hr hw he pos.2.2 active pos.2.1 (H.grid_cause (u := u) (by simp [thOf,ev]) et past
    (hu.trans_lt pos.1) (rank.trans pos.2.2.symm) (by simp [Plain,tcgen05,issueOf,he])
    (proxy_own he) (H.own_launch he))

/-- Prepare's second read follows the phase update at its CTA barrier. -/
theorem prepare (hr : r < 8) (idx : t.1.val = launch j 0 r)
    (he : H.X.ev e = .own t q k (.acc ⟨heapBytes t.1.val r 0 4,.read .weak .ret v⟩))
    (before : ∃ w, K.tick (2*j) r w ∧ H.X.BasePath w e) :
    v = .num (tag C.before (2*j)) := by
  obtain ⟨w,hw,path⟩ := before
  obtain ⟨u,_,_,_,_,_,_,_,hu,_,ev,_⟩ := K.update hw
  rw [prepare_at] at hu
  have same := hu.trans idx.symm
  refine K.following hr hw he (by unfold launch at idx; omega) (by unfold launch at idx; omega)
    (by rw [stage_at]; unfold launch at *; omega)
    (H.ok.base_cause path (proxy_own ev) (proxy_own he) ?_)
  rw [address_own ev,address_own he,same]
  rfl

end Lachesis.Dispatch.Exchange.Clock
#print axioms Lachesis.Dispatch.Exchange.Clock.phase
