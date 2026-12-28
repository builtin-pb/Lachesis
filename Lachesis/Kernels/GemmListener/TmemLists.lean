import Kernels.GemmListener.Place

/-! # Which entries concern Tensor Memory, and where they stand -/

namespace Lachesis.GemmListener
open Front

variable {k : KLaunch} {c w l W : Nat} {a : Nat → Nat} {V : Nat} {x : Entry}

/-- The acts on Tensor Memory, its address and its allocators, and the arrivals that order them. -/
def Act.tm : Act → Bool
  | .alloc | .relinquish | .dealloc | .ptr | .mma .. | .tcld _ => true
  | .barArr id _ | .barSync id _ => id == 6
  | .arrive _ o _ _ _ => (272 ≤ o && o < 304) || o == 336
  | .commit o _ => 240 ≤ o
  | _ => false

/-- Where each stands. -/
inductive TmAt (k : KLaunch) (c w l : Nat) (V : Nat) (x : Entry) : Prop
  | alloc (hw : w = 0) (hx : x = op 818 (m0 w) .alloc)
  | arr (hw : w = 0) (hx : x = op 822 (m0 w + 2) (.barArr 6 160))
  | ptr0 (hw : w = 0) (hx : x = op 823 (m0 w + 3) .ptr)
  | sync (hw : 4 ≤ w) (hx : x = op 1094 (m0 w) (.barSync 6 160))
  | ptr4 (hw : 4 ≤ w) (hx : x = op 1095 (m0 w + 1) .ptr)
  | mma (v j q : Nat) (hw : w = 0) (hc : rk k c % 2 = 0) (hv : v < V) (hj : j < steps k) (hq : q < 4) (hp : x.v = v + 1 ∧ x.j = j + 1 ∧ x.i = 938 + 19 * q) (hl : x.lead = true) (hx : x.act = .mma ((v * steps k + j) % 8) (v % 4) (decide (j ≠ 0 ∨ q ≠ 0)) q)
  | commit (v : Nat) (hw : w = 0) (hc : rk k c % 2 = 0) (hv : v < V) (hp : x.v = v + 1 ∧ x.j = steps k + 1 ∧ x.i = 1021) (hl : x.lead = true) (hx : x.act = .commit (tfullAt (v % 4)) [rk k c, rk k c + 1])
  | tcld (v q : Nat) (hw : 4 ≤ w) (hv : v < V) (hq : q < 4) (hp : x.v = v + 1 ∧ x.j = 0 ∧ 1425 ≤ x.i ∧ x.i ≤ 1757 ∧ (x.i = 1425 ∧ q = 0 ∨ x.i = 1535 ∧ q = 1 ∨ x.i = 1646 ∧ q = 2 ∨ x.i = 1757 ∧ q = 3)) (hl : x.lead = false) (hx : x.act = .tcld ((w - 4) * 2 ^ 21 + 128 * (v % 4) + 32 * q))
  | read (v : Nat) (hw : 4 ≤ w) (hv : v < V) (hp : x.v = v + 1 ∧ x.j = 0 ∧ x.i = 1762) (hx : x.act = .arrive (lead (rk k c)) (temptyAt (v % 4)) 0 .relaxed .cluster)
  | relinquish (hw : w = 0) (hp : x.v = V + 1 ∧ x.j = 0 ∧ x.i = 1034) (hx : x.act = .relinquish)
  | gone (wr : Wr) (hw : w = 0) (hp : x.v = V + 1 ∧ x.j = 0 ∧ x.i = if rk k c % 2 = 0 then 1086 else 1073) (hx : x.act = .arrive (mate (rk k c)) doneAt 0 wr .cluster)
  | dealloc (hw : w = 0) (hp : x.v = V + 1 ∧ x.j = 0 ∧ x.i = 1088) (hx : x.act = .dealloc)

attribute [local irreducible] field

theorem not_opening (hx : x ∈ opening k c w l W) : x.act.tm = false := by
  have key {i m : Nat} {xs : List (Nat × Nat × Nat)} (hs : ∀ p ∈ xs, Act.tm (.init p.2.1 p.2.2) = false) (h : x ∈ setUp i m xs) : x.act.tm = false := by
    simp only [setUp, op, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨p, -, rfl⟩ <;> rfl
  unfold opening at hx
  simp only [List.mem_append, or_assoc] at hx
  rcases hx with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals first
    | (split at h; · exact key (fun _ _ => rfl) h
       · cases h)
    | (simp only [op, initFence, List.mem_cons, List.not_mem_nil, or_false, List.mem_ite_nil_right] at h
       rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl)
    | (simp only [op, initFence, List.mem_cons, List.not_mem_nil, or_false, List.mem_ite_nil_right] at h
       rcases h with rfl | rfl | rfl | rfl <;> rfl)
    | (simp only [op, initFence, List.mem_cons, List.not_mem_nil, or_false, List.mem_ite_nil_right] at h
       rcases h with rfl | rfl | rfl <;> rfl)
    | (simp only [op, initFence, List.mem_cons, List.not_mem_nil, or_false, List.mem_ite_nil_right] at h
       rcases h with rfl | rfl <;> rfl)
    | (simp only [op, initFence, List.mem_cons, List.not_mem_nil, or_false, List.mem_ite_nil_right] at h
       obtain ⟨-, rfl⟩ := h; rfl)
    | (simp only [op, initFence, List.mem_cons, List.not_mem_nil, or_false, List.mem_ite_nil_right] at h; subst h; rfl)

theorem not_reading {v j m : Nat} {i : Fin 5 → Nat} (hx : x ∈ reading v j m i) : x.act.tm = false := by
  have : v % 2 = 0 ∨ v % 2 = 1 := by omega
  simp only [reading, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | rfl | (rcases this with h | h <;> simp [Act.tm, backAt, h])

theorem not_loading {v : Nat} (hx : x ∈ loading k c w l W a v) : x.act.tm = false := by
  have h2 : v % 2 = 0 ∨ v % 2 = 1 := by omega
  unfold loading at hx
  simp only [List.mem_append, mem_loop] at hx
  rcases hx with (((h | h) | ⟨j, -, -, h⟩) | h) | h
  · split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> first | rfl | (rcases h2 with h | h <;> simp [Act.tm, goAt, h])
    · cases h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; rfl
  · unfold load1 at h
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_ite_nil_right] at h
    have hs : fullAt ((v * steps k + j) % 8) < 64 := by unfold fullAt; omega
    rcases h with (((rfl | rfl) | ⟨-, rfl⟩) | rfl | rfl | rfl | rfl) | ⟨-, rfl⟩ <;> simp [Act.tm] <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; rfl
  · exact not_reading h

theorem not_listening {v : Nat} (hx : x ∈ listening k c w v) : x.act.tm = false := by
  unfold listening at hx
  simp only [List.mem_append, mem_loop] at hx
  rcases hx with ⟨j, -, -, h⟩ | h
  · unfold hear1 at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    have hs : fullAt ((v * steps k + j) % 8) < 64 ∧ emptyAt ((v * steps k + j) % 8) < 128 := by unfold fullAt emptyAt; omega
    rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [Act.tm] <;> omega
  · exact not_reading h

theorem not_asking {v : Nat} (hx : x ∈ asking w l v) : x.act.tm = false := by
  have h2 : v % 2 = 0 ∨ v % 2 = 1 := by omega
  unfold asking at hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_ite_nil_right] at hx
  rcases hx with ((((rfl | rfl | rfl | rfl) | ⟨-, rfl⟩) | rfl | rfl | rfl) | h) <;> first | exact not_reading h | rfl | (rcases h2 with h | h <;> simp [Act.tm, askedAt, ansAt, h])

/-- **Where the entries of Tensor Memory stand.** -/
theorem tm_at (hx : x ∈ acts k c w l W a V) (ht : x.act.tm = true) : TmAt k c w l V x := by
  have no {p : Prop} (h : x.act.tm = false) : p := by rw [h] at ht; cases ht
  unfold acts at hx
  simp only [List.mem_append, mem_loop] at hx
  rcases hx with ((h | h) | ⟨v, -, hv, h⟩) | h
  · exact no (not_opening h)
  · unfold before at h
    split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact .alloc ‹_› rfl
      · exact no rfl
      · exact .arr ‹_› rfl
      · exact .ptr0 ‹_› rfl
    split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact .sync ‹_› rfl
      · exact .ptr4 ‹_› rfl
    · cases h
  · replace hv : v < V := by omega
    unfold visit at h
    split at h
    · exact no (not_loading h)
    split at h
    · exact no (not_listening h)
    split at h
    · exact no (not_asking h)
    split at h
    · rename_i hw
      unfold multiplying at h
      dsimp only at h
      split at h
      · rename_i hc
        simp only [List.mem_append, mem_loop, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with ((h | rfl | rfl) | ⟨j, -, hj, h⟩) | rfl | rfl
        · exact no (not_reading h)
        · exact no rfl
        · exact no rfl
        · unfold mul1 at h
          simp only [List.mem_append, List.mem_ite_nil_right, List.mem_cons, List.not_mem_nil, or_false] at h
          replace hj : j < steps k := by omega
          rcases h with ((rfl | rfl | rfl | rfl | rfl) | ⟨-, rfl⟩) | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact no rfl | skip
          · exact .mma v j 0 hw hc hv hj (by omega) ⟨rfl, rfl, rfl⟩ rfl (by simp)
          · exact .mma v j 1 hw hc hv hj (by omega) ⟨rfl, rfl, rfl⟩ rfl (by simp)
          · exact .mma v j 2 hw hc hv hj (by omega) ⟨rfl, rfl, rfl⟩ rfl (by simp)
          · exact .mma v j 3 hw hc hv hj (by omega) ⟨rfl, rfl, rfl⟩ rfl (by simp)
          · exact no (decide_eq_false (by unfold emptyAt; omega))
        · exact no rfl
        · exact .commit v hw hc hv ⟨rfl, rfl, rfl⟩ rfl rfl
      · exact no (not_reading h)
    split at h
    · rename_i hw
      have sc {q m i i' i'' : Nat} (hq : q < 4) (hi : i = 1425 ∧ q = 0 ∨ i = 1535 ∧ q = 1 ∨ i = 1646 ∧ q = 2 ∨ i = 1757 ∧ q = 3) (h : x ∈ scaled k c w l a v q m i i' i'') : TmAt k c w l V x := by
        unfold scaled at h
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_ite_nil_right, List.mem_map] at h
        rcases h with (((⟨-, rfl | rfl⟩ | rfl) | ⟨-, rfl | rfl | rfl⟩) | ⟨j, -, rfl⟩) | rfl | rfl <;> first | exact no rfl | skip
        · exact .tcld v q hw hv hq ⟨rfl, rfl, by simp only; omega, by simp only; omega, hi⟩ rfl rfl
        · exact .read v hw hv ⟨rfl, rfl, rfl⟩ rfl
      have ss {q m i : Nat} (h : x ∈ scales k v q m i) : TmAt k c w l V x := by
        unfold scales at h
        split at h
        · obtain ⟨j, -, rfl⟩ := List.mem_map.1 h; exact no rfl
        · cases h
      have cp {q m i i' : Nat} (h : x ∈ copied k c w a v q m i i') : TmAt k c w l V x := by
        unfold copied at h
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_ite_nil_right] at h
        rcases h with ⟨-, rfl | rfl | rfl⟩ | rfl <;> exact no rfl
      unfold storing at h
      dsimp only at h
      simp only [List.mem_append] at h
      rcases h with ((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h <;> first | exact ss h | exact cp h | exact no (not_reading h) | exact sc (by omega) (by omega) h | (obtain rfl := List.mem_singleton.1 h; exact no rfl) | skip
      · unfold scaleRow at h
        repeat' split at h
        all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        all_goals subst h; exact no rfl
      · unfold scaleCol at h
        repeat' split at h
        all_goals simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
        · rcases h with (rfl | rfl) | rfl <;> exact no rfl
        · rcases h with rfl | rfl <;> exact no rfl
        · subst h; exact no rfl
    · cases h
  · unfold closing at h
    dsimp only at h
    split at h
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 h; exact no rfl
    split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> exact no rfl
    split at h
    · rename_i hw
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_ite_nil_right] at h
      rcases h with (((rfl | h) | rfl | rfl | rfl) | ⟨hc, rfl⟩) | rfl
      · exact .relinquish hw ⟨rfl, rfl, rfl⟩ rfl
      · split at h
        · obtain ⟨j, -, rfl⟩ := List.mem_map.1 h; exact no rfl
        · rename_i hc
          obtain rfl := List.mem_singleton.1 h
          exact .gone _ hw ⟨rfl, rfl, by simp [hc]⟩ rfl
      · exact no rfl
      · exact no rfl
      · exact no rfl
      · exact .gone _ hw ⟨rfl, rfl, by simp [hc]⟩ rfl
      · exact .dealloc hw ⟨rfl, rfl, rfl⟩ rfl
    · cases h

section
variable (hx : x ∈ acts k c w l W a V)
include hx

theorem at_alloc (h : x.act = .alloc) : w = 0 ∧ x = op 818 (m0 w) .alloc := by
  cases tm_at hx (by rw [h]; rfl) with
  | alloc hw hx => exact ⟨hw, hx⟩
  | arr _ hx | ptr0 _ hx | sync _ hx | ptr4 _ hx => rw [hx] at h; cases h
  | _ => rename_i hx; rw [hx] at h; cases h
theorem at_bar6 (h : x.act = .barArr 6 160 ∨ x.act = .barSync 6 160) : w = 0 ∧ x = op 822 (m0 w + 2) (.barArr 6 160) ∨ 4 ≤ w ∧ x = op 1094 (m0 w) (.barSync 6 160) := by
  cases tm_at hx (by rcases h with h | h <;> rw [h] <;> rfl) with
  | arr hw hx => exact .inl ⟨hw, hx⟩
  | sync hw hx => exact .inr ⟨hw, hx⟩
  | alloc _ hx | ptr0 _ hx | ptr4 _ hx => rw [hx] at h; rcases h with h | h <;> cases h
  | _ => rename_i hx; rw [hx] at h; rcases h with h | h <;> cases h
theorem at_ptr (h : x.act = .ptr) : w = 0 ∧ x = op 823 (m0 w + 3) .ptr ∨ 4 ≤ w ∧ x = op 1095 (m0 w + 1) .ptr := by
  cases tm_at hx (by rw [h]; rfl) with
  | ptr0 hw hx => exact .inl ⟨hw, hx⟩
  | ptr4 hw hx => exact .inr ⟨hw, hx⟩
  | alloc _ hx | arr _ hx | sync _ hx => rw [hx] at h; cases h
  | _ => rename_i hx; rw [hx] at h; cases h
theorem at_relinquish (h : x.act = .relinquish) : w = 0 ∧ x.v = V + 1 ∧ x.j = 0 ∧ x.i = 1034 := by
  cases tm_at hx (by rw [h]; rfl) with
  | relinquish hw hp => exact ⟨hw, hp⟩
  | alloc _ hx | arr _ hx | sync _ hx | ptr0 _ hx | ptr4 _ hx => rw [hx] at h; cases h
  | _ => rename_i hx; rw [hx] at h; cases h
theorem at_dealloc (h : x.act = .dealloc) : w = 0 ∧ x.v = V + 1 ∧ x.j = 0 ∧ x.i = 1088 := by
  cases tm_at hx (by rw [h]; rfl) with
  | dealloc hw hp => exact ⟨hw, hp⟩
  | alloc _ hx | arr _ hx | sync _ hx | ptr0 _ hx | ptr4 _ hx => rw [hx] at h; cases h
  | _ => rename_i hx; rw [hx] at h; cases h
theorem at_mma {s t q : Nat} {b : Bool} (h : x.act = .mma s t b q) : w = 0 ∧ rk k c % 2 = 0 ∧ x.lead = true ∧ ∃ v < V, ∃ j < steps k, q < 4 ∧ (x.v = v + 1 ∧ x.j = j + 1 ∧ x.i = 938 + 19 * q) ∧ t = v % 4 ∧ b = decide (j ≠ 0 ∨ q ≠ 0) := by
  cases tm_at hx (by rw [h]; rfl) with
  | mma v j q hw hc hv hj hq hp hl hx => rw [hx] at h; cases h; exact ⟨hw, hc, hl, v, hv, j, hj, hq, hp, rfl, rfl⟩
  | alloc _ hx | arr _ hx | sync _ hx | ptr0 _ hx | ptr4 _ hx => rw [hx] at h; cases h
  | _ => rename_i hx; rw [hx] at h; cases h
theorem at_tcld {n : Nat} (h : x.act = .tcld n) : 4 ≤ w ∧ ∃ v < V, ∃ q < 4, (x.v = v + 1 ∧ x.j = 0 ∧ 1425 ≤ x.i ∧ x.i ≤ 1757) ∧ n = (w - 4) * 2 ^ 21 + 128 * (v % 4) + 32 * q := by
  cases tm_at hx (by rw [h]; rfl) with
  | tcld v q hw hv hq hp hl hx => rw [hx] at h; cases h; exact ⟨hw, v, hv, q, hq, ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩, rfl⟩
  | alloc _ hx | arr _ hx | sync _ hx | ptr0 _ hx | ptr4 _ hx => rw [hx] at h; cases h
  | _ => rename_i hx; rw [hx] at h; cases h
theorem at_commit {s : Nat} {ds : List Nat} (h : x.act = .commit (tfullAt s) ds) : w = 0 ∧ x.lead = true ∧ ∃ v < V, x.v = v + 1 ∧ x.j = steps k + 1 ∧ x.i = 1021 := by
  cases tm_at hx (by rw [h]; exact decide_eq_true (by unfold tfullAt; omega)) with
  | commit v hw hc hv hp hl => exact ⟨hw, hl, v, hv, hp⟩
  | alloc _ hx | arr _ hx | sync _ hx | ptr0 _ hx | ptr4 _ hx => rw [hx] at h; cases h
  | _ => rename_i hx; rw [hx] at h; cases h
theorem at_read {r s tx : Nat} {wr : Wr} {sc : Scope} (hs : s < 4) (h : x.act = .arrive r (temptyAt s) tx wr sc) : 4 ≤ w ∧ wr = .relaxed ∧ sc = .cluster ∧ ∃ v < V, x.v = v + 1 ∧ x.j = 0 ∧ x.i = 1762 := by
  have h0 : 272 ≤ temptyAt s ∧ temptyAt s < 304 := by unfold temptyAt; omega
  cases tm_at hx (by rw [h]; simp [Act.tm, h0]) with
  | read v hw hv hp hx => rw [hx] at h; injection h with _ _ _ h1 h2; exact ⟨hw, h1.symm, h2.symm, v, hv, hp⟩
  | gone wr hw hp hx => rw [hx] at h; injection h with _ h; unfold doneAt temptyAt at h; omega
  | alloc _ hx | arr _ hx | sync _ hx | ptr0 _ hx | ptr4 _ hx => rw [hx] at h; cases h
  | _ => rename_i hx; rw [hx] at h; cases h
theorem at_gone {r tx : Nat} {wr : Wr} {sc : Scope} (h : x.act = .arrive r doneAt tx wr sc) : w = 0 ∧ sc = .cluster ∧ x.v = V + 1 ∧ x.j = 0 ∧ x.i = if rk k c % 2 = 0 then 1086 else 1073 := by
  cases tm_at hx (by rw [h]; rfl) with
  | gone wr hw hp hx => rw [hx] at h; injection h with _ _ _ _ h2; exact ⟨hw, h2.symm, hp⟩
  | read v hw hv hp hx => rw [hx] at h; injection h with _ h; unfold doneAt temptyAt at h; omega
  | alloc _ hx | arr _ hx | sync _ hx | ptr0 _ hx | ptr4 _ hx => rw [hx] at h; cases h
  | _ => rename_i hx; rw [hx] at h; cases h
end

/-! ## Entries that are there -/

/-- The warp that multiplies: behind its wait for the loads of its accumulator comes the fence of each step, then the step's products; behind the last step the commit. -/
theorem in_mult {v : Nat} (hw : w = 0) (hc : rk k c % 2 = 0) (hv : v < V) :
    (∃ m, (⟨v + 1, 0, 890, m, .wait (temptyAt (v % 4)) (odd (v / 4)) .relaxed .cluster, false⟩ : Entry) ∈ acts k c w l W a V) ∧ (∃ m, (⟨v + 1, steps k + 1, 1021, m, .commit (tfullAt (v % 4)) [rk k c, rk k c + 1], true⟩ : Entry) ∈ acts k c w l W a V) ∧
      ∀ j < steps k, (∃ m, (⟨v + 1, j + 1, 905, m, .fence .tcAfter, false⟩ : Entry) ∈ acts k c w l W a V) ∧ ∃ m, (⟨v + 1, j + 1, 938, m, .mma ((v * steps k + j) % 8) (v % 4) (decide (j ≠ 0)) 0, true⟩ : Entry) ∈ acts k c w l W a V := by
  have up {x : Entry} (h : x ∈ multiplying k c w v) : x ∈ acts k c w l W a V := of_visit hv (by unfold visit; simpa [hw] using hw ▸ h)
  have one {x : Entry} {j : Nat} (hj : j < steps k) (h : x ∈ mul1 k v j (v * steps k + j) (m0 w + 3 + v * (5 * steps k + 1) + 5 * j)) : x ∈ acts k c w l W a V := up (by
    unfold multiplying; simp only [hc, ↓reduceIte, List.mem_append, mem_loop]; exact .inl (.inr ⟨j, by omega, by omega, h⟩))
  unfold multiplying at up
  simp only [hc, ↓reduceIte, List.mem_append] at up
  exact ⟨⟨_, up (.inl (.inl (.inr (.tail _ (.head _)))))⟩, ⟨_, up (.inr (.tail _ (.head _)))⟩, fun j hj => ⟨⟨_, one hj (List.mem_append_left _ (List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))⟩, _, one hj (List.mem_append_right _ (.tail _ (.head _)))⟩⟩

/-- A warp that stores: its wait for the sums and the fence behind it, and what stands behind its last load. -/
theorem in_store {v : Nat} (hw : 4 ≤ w) (hv : v < V) :
    (∃ m, (⟨v + 1, 0, 1423, m, .wait (tfullAt (v % 4)) (odd (v / 4 + 1)) .acquire .cta, false⟩ : Entry) ∈ acts k c w l W a V) ∧ (∃ m, (⟨v + 1, 0, 1424, m, .fence .tcAfter, false⟩ : Entry) ∈ acts k c w l W a V) ∧
      (∃ m, (⟨v + 1, 0, 1758, m, .tcwait, false⟩ : Entry) ∈ acts k c w l W a V) ∧ (∃ m, (⟨v + 1, 0, 1759, m, .fence .tcBefore, false⟩ : Entry) ∈ acts k c w l W a V) ∧
      ∃ m, (⟨v + 1, 0, 1762, m, .arrive (lead (rk k c)) (temptyAt (v % 4)) 0 .relaxed .cluster, false⟩ : Entry) ∈ acts k c w l W a V := by
  have up {x : Entry} (h : x ∈ storing k c w l a v) : x ∈ acts k c w l W a V := of_visit hv (by
    unfold visit; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hw]; exact h)
  unfold storing at up
  simp only [List.mem_append] at up
  have s0 := fun x h => up (x := x) (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr h)))))))))))
  have s3 := fun x h => up (x := x) (.inl (.inr h))
  unfold scaled at s0 s3
  simp only [↓reduceIte, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_zero, List.nil_append, List.append_assoc, List.mem_append] at s0 s3
  exact ⟨⟨_, s0 _ (.inl (.head _))⟩, ⟨_, s0 _ (.inl (.tail _ (.head _)))⟩, ⟨_, s3 _ (.inr (.inl (.head _)))⟩, ⟨_, s3 _ (.inr (.inl (.tail _ (.head _))))⟩, _, s3 _ (.inr (.inl (.tail _ (.tail _ (.head _)))))⟩

/-- The end of the warp that multiplies. -/
theorem in_end (hw : w = 0) : (∃ m, (⟨V + 1, 0, 1034, m, .relinquish, false⟩ : Entry) ∈ acts k c w l W a V) ∧
    (if rk k c % 2 = 0 then (∀ i < 4, ∃ m, (⟨V + 1, 0, 1041 + 9 * i, m, .wait (temptyAt ((V + i) % 4)) (odd ((V + i) / 4)) .relaxed .cluster, false⟩ : Entry) ∈ acts k c w l W a V) ∧ ∃ m, (⟨V + 1, 0, 1086, m, .arrive (mate (rk k c)) doneAt 0 .relaxed .cluster, false⟩ : Entry) ∈ acts k c w l W a V
      else ∃ m, (⟨V + 1, 0, 1073, m, .arrive (mate (rk k c)) doneAt 0 .release .cluster, false⟩ : Entry) ∈ acts k c w l W a V) ∧
    (∃ m, (⟨V + 1, 0, 1078, m, .wait doneAt (odd 1) .acquire .cluster, false⟩ : Entry) ∈ acts k c w l W a V) ∧ (∃ m, (⟨V + 1, 0, 1079, m, .fence .tcAfter, false⟩ : Entry) ∈ acts k c w l W a V) ∧ (∃ m, (⟨V + 1, 0, 1080, m, .fence .tcBefore, false⟩ : Entry) ∈ acts k c w l W a V) ∧
    ∃ m, (⟨V + 1, 0, 1088, m, .dealloc, false⟩ : Entry) ∈ acts k c w l W a V := by
  subst hw
  have up {x : Entry} (h : x ∈ closing k c 0 V) : x ∈ acts k c 0 l W a V := in_closing h
  unfold closing at up
  simp only [OfNat.zero_ne_ofNat, ↓reduceIte, Nat.zero_ne_one, false_and, List.mem_append] at up
  refine ⟨⟨_, up (.inl (.inl (.inl (.inl (.head _)))))⟩, ?_, ⟨_, up (.inl (.inl (.inr (.head _))))⟩, ⟨_, up (.inl (.inl (.inr (.tail _ (.head _)))))⟩, ⟨_, up (.inl (.inl (.inr (.tail _ (.tail _ (.head _))))))⟩, ⟨_, up (.inr (.head _))⟩⟩
  split at up
  · rename_i hc
    rw [ite_eq_left hc]
    exact ⟨fun i hi => ⟨_, up (.inl (.inl (.inl (.inr (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)))))⟩, _, up (.inl (.inr (.head _)))⟩
  · rename_i hc
    rw [ite_eq_right hc]
    exact ⟨_, up (.inl (.inl (.inl (.inr (.head _)))))⟩

end Lachesis.GemmListener
