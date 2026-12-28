import Kernels.DeepSeekRouter.Cluster.ScanEvents

/-! # Exact positions of the variable-length event lists -/

namespace Lachesis.Router.Cluster
open Front Lachesis.Flow

variable {S : Launches} {t : S.Thread} {k : KLaunch} {i j m n : Nat} {u : Nat → Word} {r : Record}

theorem move_bounds (k : KLaunch) (i n : Nat) :
    i + 3 ≤ movePast k i n ∧ movePast k i n ≤ i + 24 := by
  unfold movePast
  split <;> omega

theorem peer_mono (k : KLaunch) (i : Nat) {m n : Nat} (hm : m ≤ n) :
    peerAt k i m + 3*(n-m) ≤ peerAt k i n := by
  induction hm with
  | refl => simp
  | @step n _ ih =>
    rw [peerAt]
    have := move_bounds k (peerAt k i n) n
    omega

theorem peer_bounds (k : KLaunch) (i n : Nat) :
    i + 3*n ≤ peerAt k i n ∧ peerAt k i n ≤ i + 24*n := by
  induction n with
  | zero => simp [peerAt]
  | succ n ih =>
    rw [peerAt]
    have := move_bounds k (peerAt k i n) n
    omega

theorem read_before (hm : m < n) (live : 8*m < rows k) (i : Nat) :
    peerAt k i m + 22 + min m 1 < peerAt k i n := by
  have h := peer_mono k i hm
  rw [peerAt,movePast,ite_eq_right (show ¬rows k ≤ 8*m by omega)] at h
  omega

theorem mem_peers :
    (j,r) ∈ peersEvents k t i u n ↔
      ∃ m < n, 8*m < rows k ∧ j = peerAt k i m + 22 + min m 1 ∧
        r = Dispatch.oneRead (Region.hist.word m (tid t)) (u m).read := by
  induction n with
  | zero => simp [peersEvents]
  | succ n ih =>
    rw [peersEvents,List.mem_append,ih]
    simp only [remoteRead]
    constructor
    · rintro (⟨m,hm,l,a,b⟩|last)
      · exact ⟨m,by omega,l,a,b⟩
      split at last
      · contradiction
      obtain ⟨a,b⟩ := Prod.mk.inj (List.mem_singleton.mp last)
      exact ⟨n,by omega,by omega,a,b⟩
    · rintro ⟨m,hm,l,a,b⟩
      rcases (Nat.le_of_lt_succ hm).lt_or_eq with h|rfl
      · exact .inl ⟨m,h,l,a,b⟩
      right
      rw [ite_eq_right (by omega)]
      exact List.mem_singleton.mpr (Prod.ext a b)

theorem mem_sweep {x : Nat} {w : Nat → Shot} :
    (j,r) ∈ sweepEvents t i x w ↔
      ∃ n < 5, j = i+4*n ∧ r = (w n).record t n (swept x w n) := by
  simp only [sweepEvents,List.mem_map,List.mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨n,h,a,b⟩
    exact ⟨n,h,a.symm,b.symm⟩
  · rintro ⟨n,h,a,b⟩
    exact ⟨n,h,a.symm,b.symm⟩

theorem timeline (t : S.Thread) (k : KLaunch) (d : Contribution) :
    d.arrived t k+1 < readAt t k d ∧
    readAt t k d < releaseAt t k d ∧
    releaseAt t k d < shufflesAt t k d ∧
    shufflesAt t k d+16 < totalAt t k d ∧
    totalAt t k d < vectorAt t k d ∧
    (lastLane t → totalAt t k d + 7 < vectorAt t k d) ∧
    vectorAt t k d + 12 < tileAt t k d := by
  have := peer_bounds k (readAt t k d) 8
  have lt : d.arrived t k+1 < readAt t k d := by unfold readAt; omega
  unfold tileAt vectorAt warpGate totalAt shufflesAt releaseAt
  split <;> omega

end Lachesis.Router.Cluster
