import Kernels.Gemm.GoesTime
import Kernels.Gemm.LawsSet
import Kernels.Gemm.Laws

/-! # The waits on the lists -/

namespace Lachesis.Gemm
open Front

variable {k : KLaunch}

/-- Where a step's lines begin: the first eight have a text of their own. -/
def base (j : Nat) : Nat := if j < 8 then 448 else 504

/-- Entry `x` of warp `w` in block `c` waits for `m` phases of a barrier; its cluster makes `V` squares. -/
inductive Stay (k : KLaunch) (c w V : Nat) (x : Entry) : Wd → Nat → Prop
  | asked {v} (hw : w = 2) (hr : rk k c = 0) (hv : v < V) (h : x.v = v + 1 ∧ x.j = 0 ∧ x.i = 426) : Stay k c w V x (.asked c (v % 2)) (v / 2)
  | empty {v j} (hw : w = 2) (hv : v < V) (hj : j < steps k) (h : x.v = v + 1 ∧ x.j = j + 1 ∧ x.i = base j + 5) (ha : x.act = .wait (emptyAt ((v * steps k + j) % 8)) (odd ((v * steps k + j) / 8)) .acquire .cluster) : Stay k c w V x (.empty c ((v * steps k + j) % 8)) ((v * steps k + j) / 8)
  | ans {v} (hv : v < V) (h : x.v = v + 1 ∧ (w = 2 ∧ x.j = steps k + 1 ∧ x.i = 558 ∨ w = 1 ∧ rk k c = 0 ∧ x.j = 0 ∧ x.i = 781 ∨ w = 0 ∧ x.j = 0 ∧ x.i = 868 ∨ 4 ≤ w ∧ x.j = 0 ∧ x.i = 1144)) : Stay k c w V x (.ans c (v % 2)) (v / 2 + 1)
  | go {v} (hw : w = 1) (hr : rk k c = 0) (hv : v < V) (h : x.v = v + 1 ∧ x.j = 0 ∧ x.i = 743) : Stay k c w V x (.go c (v % 2)) (v / 2 + 1)
  | back {v} (hw : w = 1) (hr : rk k c = 0) (h : v < V ∧ x.v = v + 1 ∧ x.j = 0 ∧ x.i = 752 ∨ x.v = V + 1 ∧ x.j = 0 ∧ (v = V ∧ x.i = 814 ∨ v = V + 1 ∧ x.i = 823)) : Stay k c w V x (.back c (v % 2)) (v / 2)
  | full {v j} (hw : w = 0) (hr : rk k c % 2 = 0) (hv : v < V) (hj : j < steps k) (h : x.v = v + 1 ∧ x.j = j + 1 ∧ x.i = 909) : Stay k c w V x (.full c ((v * steps k + j) % 8)) ((v * steps k + j) / 8 + 1)
  | tempty {v} (hw : w = 0) (hr : rk k c % 2 = 0) (h : v < V ∧ x.v = v + 1 ∧ x.j = 0 ∧ x.i = 896 ∨ x.v = V + 1 ∧ x.j = 0 ∧ ∃ i < 4, v = V + i ∧ x.i = 1042 + 9 * i) : Stay k c w V x (.tempty c (v % 4)) (v / 4)
  | tfull {v} (hw : 4 ≤ w) (hv : v < V) (h : x.v = v + 1 ∧ x.j = 0 ∧ x.i = 1422) : Stay k c w V x (.tfull c (v % 4)) (v / 4 + 1)
  | emptied {i} (hw : w = 2) (hi : i < 8) (h : x.v = V + 1 ∧ x.j = 0 ∧ x.i = 661 + 9 * i) : Stay k c w V x (.empty c ((V * steps k + i) % 8)) ((V * steps k + i) / 8)
  | gone (hw : w = 0) (h : x.v = V + 1 ∧ x.j = 0 ∧ x.i = 1080) : Stay k c w V x (.gone c) 1

/-- What stands where, of the entries at which somebody waits or for which somebody waits. -/
def Kind (k : KLaunch) (c w V : Nat) (x : Entry) : Prop :=
  (x.lead = true → x.act.isMeet = false) ∧ match x.act with
  | .clu b => x.v = 0 ∧ x.i = if b then 251 else 380
  | .alloc => w = 0 ∧ x = op 830 (m0 w) .alloc
  | .relinquish => w = 0 ∧ x.v = V + 1 ∧ x.j = 0 ∧ x.i = 1035 ∧ x.lead = false
  | .dealloc => w = 0 ∧ x.v = V + 1 ∧ x.j = 0 ∧ x.i = 1089 ∧ x.lead = false
  | .barArr id n => id = 6 ∧ n = 160 ∧ w = 0 ∧ x = op 834 (m0 w + 2) (.barArr 6 160)
  | .barSync id n => 4 ≤ w ∧ (id = 6 ∧ n = 160 ∧ x = op 1095 (m0 w) (.barSync 6 160) ∨ id = 1 ∧ n = 128 ∧ ∃ v < V, ∃ i ∈ laps k, ∃ m, x = ⟨v + 1, 0, i, m, .barSync 1 128, false⟩)
  | .commit o _ => w = 0 ∧ x.v ≤ V ∧ ((∃ s < 8, o = emptyAt s) ∧ x.j ≠ 0 ∧ x.j ≤ steps k ∧ x.i = 1006 ∨ (∃ s < 4, o = tfullAt s) ∧ x.j = steps k + 1 ∧ x.i = 1022)
  | .load .. => w = 2 ∧ x.v ≤ V ∧ ∃ j < steps k, x.j = j + 1 ∧ base j + 17 < x.i
  | .arrive _ o _ _ _ => (∃ s < 8, o = fullAt s) ∧ x.v ≤ V ∧ (∃ j < steps k, x.j = j + 1 ∧ base j + 5 < x.i) ∨ (∃ s < 2, o = goAt s) ∧ x.v ≤ V ∧ x.j = 0 ∧ x.i = 428 ∨ (∃ s < 2, o = askedAt s) ∧ x.v ≤ V ∧ x.j = 0 ∧ x.i = 747 ∨
      (∃ s < 2, o = ansAt s) ∧ x.v ≤ V ∧ x.j = 0 ∧ x.i = 758 ∨ (∃ s < 4, o = temptyAt s) ∧ x.v ≤ V ∧ x.j = 0 ∧ x.i = 1761 ∨ o = doneAt ∨
      (∃ s < 2, o = backAt s) ∧ x.v ≤ V ∧ (w = 2 ∧ x.j = steps k + 1 ∧ x.i = 575 ∨ w = 1 ∧ rk k c = 0 ∧ x.j = 0 ∧ x.i = 799 ∨ w = 0 ∧ x.j = 0 ∧ x.i = 885 ∨ 4 ≤ w ∧ x.j = 0 ∧ x.i = 1161)
  | .wait o q _ _ => ∃ wd m, Stay k c w V x wd m ∧ wd.place = mb c o ∧ q = odd m
  | _ => True

variable {c w l W V : Nat} {a : Nat → Nat} {x : Entry}

/-- An entry at which nobody waits. -/
local macro "none" : tactic => `(tactic| first | exact ⟨fun _ => rfl, trivial⟩ | exact ⟨nofun, trivial⟩)

theorem kind_inits {m i : Nat} {xs : List (Nat × Nat × Nat)} (h : x ∈ setUp i m xs) : Kind k c w V x := by
  unfold setUp at h
  rcases List.mem_cons.1 h with rfl | h
  · none
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 h; none

theorem kind_opening (h : x ∈ opening k c w l W) : Kind k c w V x := by
  unfold opening at h
  simp only [List.mem_append, mem_ite, List.not_mem_nil, and_false, or_false, List.mem_cons, initFence, op, or_assoc] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | ⟨-, h⟩ | rfl | rfl | rfl | rfl | ⟨-, h⟩ | rfl | rfl | ⟨-, h⟩ | rfl | rfl | ⟨-, h⟩ | rfl | rfl | ⟨-, h⟩ | rfl | rfl | ⟨-, h⟩ | rfl | ⟨-, rfl⟩ | rfl | rfl | rfl
  all_goals first | none | exact kind_inits h | exact ⟨nofun, rfl, rfl⟩

theorem kind_before (h : x ∈ before w) : Kind k c w V x := by
  unfold before at h
  simp only [mem_ite, List.not_mem_nil, and_false, or_false, List.mem_cons] at h
  rcases h with ⟨hw, rfl | rfl | rfl | rfl⟩ | ⟨-, hw, rfl | rfl⟩
  · exact ⟨nofun, hw, rfl⟩
  · none
  · exact ⟨nofun, rfl, rfl, hw, rfl⟩
  · none
  · exact ⟨nofun, hw, .inl ⟨rfl, rfl, rfl⟩⟩
  · none

theorem kind_reading {v j m : Nat} {i : Fin 5 → Nat} (hv : v < V) (h : w = 2 ∧ j = steps k + 1 ∧ i 0 = 558 ∨ w = 1 ∧ rk k c = 0 ∧ j = 0 ∧ i 0 = 781 ∨ w = 0 ∧ j = 0 ∧ i 0 = 868 ∨ 4 ≤ w ∧ j = 0 ∧ i 0 = 1144)
    (h' : w = 2 ∧ j = steps k + 1 ∧ i 4 = 575 ∨ w = 1 ∧ rk k c = 0 ∧ j = 0 ∧ i 4 = 799 ∨ w = 0 ∧ j = 0 ∧ i 4 = 885 ∨ 4 ≤ w ∧ j = 0 ∧ i 4 = 1161) (hx : x ∈ reading v j m i) : Kind k c w V x := by
  unfold reading at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨nofun, _, _, .ans hv ⟨rfl, h⟩, rfl, rfl⟩
  iterate 3 none
  · exact ⟨nofun, .inr (.inr (.inr (.inr (.inr (.inr ⟨⟨_, Nat.mod_lt _ (by decide), rfl⟩, hv, h'⟩)))))⟩

theorem kind_loading {v : Nat} (hw : w = 2) (hv : v < V) (h : x ∈ loading k c w l W a v) : Kind k c w V x := by
  unfold loading at h; dsimp only at h
  simp only [List.mem_append, mem_loop, mem_ite, load1, List.mem_cons, List.not_mem_nil, or_false, and_false] at h
  rcases h with ((⟨hr, rfl | rfl⟩ | ⟨j, -, hj, h⟩) | rfl) | h
  · exact ⟨nofun, _, _, .asked hw hr hv ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  · exact ⟨nofun, .inr (.inl ⟨⟨_, Nat.mod_lt _ (by decide), rfl⟩, hv, rfl, rfl⟩)⟩
  · have hj : j < steps k := by omega
    have hb : (if j < 8 then 448 else 504) = base j := rfl
    have hc : (if (if j < 8 then 448 else 504) = 448 then 1 else 0) ≤ 1 := by split <;> decide
    rcases h with (((rfl | ⟨-, rfl⟩) | rfl | rfl) | ⟨-, rfl⟩) | rfl
    · exact ⟨nofun, _, _, .empty hw hv hj ⟨rfl, rfl, rfl⟩ rfl, rfl, rfl⟩
    · exact ⟨nofun, .inl ⟨⟨_, Nat.mod_lt _ (by decide), rfl⟩, hv, j, hj, rfl, by dsimp only; rw [hb]; omega⟩⟩
    · none
    all_goals exact ⟨fun _ => rfl, hw, hv, j, hj, rfl, by dsimp only; rw [hb] at hc ⊢; omega⟩
  · none
  · exact kind_reading hv (.inl ⟨hw, rfl, rfl⟩) (.inl ⟨hw, rfl, rfl⟩) h

theorem kind_asking {v : Nat} (hw : w = 1) (hr : rk k c = 0) (hv : v < V) (h : x ∈ asking w l v) : Kind k c w V x := by
  unfold asking at h; dsimp only at h
  simp only [List.mem_append, mem_ite, List.mem_cons, List.not_mem_nil, or_false, and_false] at h
  rcases h with ((((rfl | rfl | rfl | rfl) | ⟨-, rfl⟩) | rfl | rfl | rfl) | h)
  · exact ⟨nofun, _, _, .go hw hr hv ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  · exact ⟨nofun, .inr (.inr (.inl ⟨⟨_, Nat.mod_lt _ (by decide), rfl⟩, hv, rfl, rfl⟩))⟩
  · exact ⟨nofun, _, _, .back hw hr (.inl ⟨hv, rfl, rfl, rfl⟩), rfl, rfl⟩
  · none
  · exact ⟨nofun, .inr (.inr (.inr (.inl ⟨⟨_, Nat.mod_lt _ (by decide), rfl⟩, hv, rfl, rfl⟩)))⟩
  iterate 3 none
  · exact kind_reading hv (.inr (.inl ⟨hw, hr, rfl, rfl⟩)) (.inr (.inl ⟨hw, hr, rfl, rfl⟩)) h

theorem kind_multiplying {v : Nat} (hw : w = 0) (hv : v < V) (h : x ∈ multiplying k c w v) : Kind k c w V x := by
  unfold multiplying at h; dsimp only at h
  split at h
  · rename_i hr
    simp only [List.mem_append, mem_loop, mul1, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with ((h | rfl) | ⟨j, -, hj, h⟩) | rfl | rfl
    · exact kind_reading hv (.inr (.inr (.inl ⟨hw, rfl, rfl⟩))) (.inr (.inr (.inl ⟨hw, rfl, rfl⟩))) h
    · exact ⟨nofun, _, _, .tempty hw hr (.inl ⟨hv, rfl, rfl, rfl⟩), rfl, rfl⟩
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨nofun, _, _, .full hw hr hv (by omega) ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
      iterate 12 none
      · exact ⟨fun _ => rfl, hw, hv, .inl ⟨⟨_, Nat.mod_lt _ (by decide), rfl⟩, Nat.succ_ne_zero _, by dsimp only; omega, rfl⟩⟩
    · none
    · exact ⟨fun _ => rfl, hw, hv, .inr ⟨⟨_, Nat.mod_lt _ (by decide), rfl⟩, rfl, rfl⟩⟩
  · exact kind_reading hv (.inr (.inr (.inl ⟨hw, rfl, rfl⟩))) (.inr (.inr (.inl ⟨hw, rfl, rfl⟩))) h

theorem kind_storing {v : Nat} (hw : 4 ≤ w) (hv : v < V) (h : x ∈ storing k c w l a v) : Kind k c w V x := by
  have sc {q m i : Nat} (h : x ∈ scales k v q m i) : Kind k c w V x := by
    unfold scales at h; split at h
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 h; none
    · cases h
  have sd {q m i i' i'' : Nat} (hi : i'' ∈ laps k) (h : x ∈ scaled k c w l a v q m i i' i'') : Kind k c w V x := by
    unfold scaled at h; dsimp only at h
    simp only [List.mem_append, mem_ite, List.mem_cons, List.mem_map, List.not_mem_nil, or_false, and_false, or_assoc] at h
    rcases h with ⟨-, rfl | rfl⟩ | rfl | ⟨-, rfl | rfl | rfl⟩ | ⟨_, -, rfl⟩ | rfl | rfl
    · exact ⟨nofun, _, _, .tfull hw hv ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
    iterate 4 none
    · exact ⟨nofun, .inr (.inr (.inr (.inr (.inl ⟨⟨_, Nat.mod_lt _ (by decide), rfl⟩, hv, rfl, rfl⟩))))⟩
    iterate 2 none
    · exact ⟨nofun, hw, .inr ⟨rfl, rfl, v, hv, _, hi, _, rfl⟩⟩
  have cp {q m i i' : Nat} (hi : i' ∈ laps k) (h : x ∈ copied k c w a v q m i i') : Kind k c w V x := by
    unfold copied at h; dsimp only at h
    simp only [List.mem_append, mem_ite, List.mem_cons, List.not_mem_nil, or_false, and_false, or_assoc] at h
    rcases h with ⟨-, rfl | rfl | rfl⟩ | rfl
    iterate 3 none
    · exact ⟨nofun, hw, .inr ⟨rfl, rfl, v, hv, _, hi, _, rfl⟩⟩
  unfold storing at h; dsimp only at h
  simp only [List.mem_append, or_assoc] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact kind_reading hv (.inr (.inr (.inr ⟨hw, rfl, rfl⟩))) (.inr (.inr (.inr ⟨hw, rfl, rfl⟩))) h
  · unfold scaleRow at h
    simp only [mem_ite, List.mem_cons, List.not_mem_nil, or_false, and_false] at h
    rcases h with ⟨-, -, rfl⟩ | ⟨-, rfl⟩ <;> none
  · unfold scaleCol at h
    simp only [mem_ite, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, and_false] at h
    rcases h with ⟨h1, (⟨-, rfl | rfl⟩ | ⟨-, rfl⟩) | rfl⟩ | ⟨-, rfl⟩
    iterate 3 none
    · exact ⟨nofun, hw, .inr ⟨rfl, rfl, v, hv, _, by unfold laps; simp [*], _, rfl⟩⟩
    · none
  all_goals first | exact sc h | exact sd (by unfold laps; simp) h | exact cp (by unfold laps; simp) h

theorem kind_closing (h : x ∈ closing k c w V) : Kind k c w V x := by
  unfold closing at h; dsimp only at h
  split at h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
    exact ⟨nofun, _, _, .emptied ‹_› (List.mem_range.1 hi) ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  split at h
  · rename_i hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨nofun, _, _, .back hw.1 hw.2 (.inr ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩), rfl, rfl⟩
    · exact ⟨nofun, _, _, .back hw.1 hw.2 (.inr ⟨rfl, rfl, .inr ⟨rfl, rfl⟩⟩), rfl, rfl⟩
  split at h
  · rename_i hw
    simp only [List.mem_append, mem_ite, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false, and_false, or_assoc] at h
    rcases h with rfl | ⟨hr, i, hi, rfl⟩ | ⟨-, rfl⟩ | rfl | rfl | rfl | ⟨-, rfl⟩ | rfl
    · exact ⟨nofun, hw, rfl, rfl, rfl, rfl⟩
    · exact ⟨nofun, _, _, .tempty hw hr (.inr ⟨rfl, rfl, i, hi, rfl, rfl⟩), rfl, rfl⟩
    · exact ⟨nofun, .inr (.inr (.inr (.inr (.inr (.inl rfl)))))⟩
    · exact ⟨nofun, _, _, .gone hw ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
    iterate 2 none
    · exact ⟨nofun, .inr (.inr (.inr (.inr (.inr (.inl rfl)))))⟩
    · exact ⟨nofun, hw, rfl, rfl, rfl, rfl⟩
  · cases h

theorem kind (h : x ∈ acts k c w l W a V) : Kind k c w V x := by
  rcases mem_acts.1 h with h | h | ⟨v, hv, h⟩ | h
  · exact kind_opening h
  · exact kind_before h
  · unfold visit at h
    split at h
    · exact kind_loading ‹_› hv h
    split at h
    · rename_i hw; exact kind_asking hw.1 hw.2 hv h
    split at h
    · exact kind_multiplying ‹_› hv h
    split at h
    · exact kind_storing ‹_› hv h
    · cases h
  · exact kind_closing h
end Lachesis.Gemm
