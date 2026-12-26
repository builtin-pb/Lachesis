import Kernels.FA4Causal.Back
import Kernels.FA4Causal.Evs

/-! # The barriers are set up before the tiles -/

namespace Lachesis.FA4Causal
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

/-- Where each barrier is set up, and what it counts. -/
def ini : List (Nat × Place × Nat) :=
  [(0, (0, 1, 1), 1), (8, (0, 1, 2), 1), (16, (0, 2, 1), 1), (24, (0, 2, 2), 1), (32, (0, 3, 1), 1), (40, (0, 3, 2), 1), (48, (0, 3, 3), 1), (56, (0, 4, 1), 1), (64, (0, 4, 2), 1), (72, (0, 4, 3), 1),
   (80, (0, 5, 1), 1), (88, (0, 5, 2), 1), (96, (0, 6, 1), 256), (104, (0, 6, 2), 256), (112, (0, 7, 1), 4), (120, (0, 7, 2), 4), (128, (0, 8, 1), 1), (136, (0, 8, 2), 1), (144, (0, 9, 1), 1), (152, (0, 9, 2), 1),
   (160, (0, 10, 1), 128), (168, (0, 10, 2), 128), (176, (0, 11, 1), 128), (184, (0, 11, 2), 128), (192, (0, 12, 1), 128), (200, (0, 12, 2), 128), (208, (0, 13, 1), 128), (216, (0, 13, 2), 128), (224, (0, 14, 1), 32), (232, (0, 14, 2), 32),
   (2336, (0, 21, 1), 1), (2344, (0, 21, 3), 512)]

theorem ini_off : ∀ a ∈ ini, a.1 % 8 = 0 ∧ (a.1 < 240 ∨ a.1 = 2336 ∨ a.1 = 2344) ∧ a.2.1.1 = 0 ∧ 1 ≤ a.2.1.2.1 ∧ a.2.1.2.1 ≤ 21 := by decide
theorem ini_one : ∀ a ∈ ini, ∀ b ∈ ini, (a.1 = b.1 → a = b) ∧ (a.2.1 = b.2.1 → a = b) := by decide +kernel

/-- What sets barriers up, and where data goes: beyond the barriers. -/
def Far (W : World) (w l : Nat) (x : Entry) : Prop := match x.act with
  | .init o n => w = 0 ∧ l = W.lead w ∧ (o, x.place, n) ∈ ini
  | .ld o | .st o => 284 ≤ o l ∧ o l + 4 ≤ 2336
  | .stv o => 3072 ≤ o l
  | .load o _ _ _ _ _ _ | .store o _ _ _ _ => 3072 ≤ o
  | _ => True

theorem pieceAt_ge (u r i : Nat) : 3072 ≤ pieceAt u r i := by unfold pieceAt outAt_; omega

set_option maxHeartbeats 1000000 in
theorem far {c w l : Nat} {W : World} (hw : w < 16) (hl : l < 32) : Each (Far W w l) (prog k q c W w l) := by
  have sc {u : Nat} (hu : u < 2) : 284 ≤ scaleAt u (rowOf w l) ∧ scaleAt u (rowOf w l) + 4 ≤ 2336 := by unfold scaleAt rowOf; omega
  have mx {u : Nat} (hu : u < 2) : 284 ≤ maxAt u (rowOf w l) ∧ maxAt u (rowOf w l) + 4 ≤ 2336 := by unfold maxAt rowOf; omega
  refine each_prog hw ?_ ?_ ?_ ?_ ?_ ?_
  · unfold start inits
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil]
    each
    all_goals first | trivial | exact ⟨‹_›, ‹_›, by decide⟩
  · intro h; unfold start0; each
    all_goals trivial
  · intro h h'; unfold start8; each
    all_goals trivial
  · intro h; unfold start12; each
    all_goals trivial
  · intro t _ m; unfold step
    split_ifs with h1 h2 h3 h4 h5
    · unfold step0 part0 soft answer; each
      all_goals first | trivial | exact sc (by omega) | exact mx (by omega)
    · unfold step8 part8 scale_ again layOut answer; each
      all_goals first | trivial | exact sc (by omega) | exact mx (by omega) | exact pieceAt_ge _ _ _
    · unfold step12 part12 weigh eight six done_ answer; each
      all_goals trivial
    · unfold step13 answer; each
      all_goals first | trivial | (simp only [Far, outAt_]; omega)
    · unfold step14 part14 bring bringQ answer; each
      all_goals first | trivial | (simp only [Far, kAt, qAt]; omega)
    · unfold step15 answer; each
      all_goals trivial
  · unfold fin; split_ifs
    · unfold fin0; each
      all_goals trivial
    · unfold fin8; each
      all_goals trivial
    · unfold fin12; each
      all_goals trivial
    · unfold fin14; each
      all_goals trivial
    · exact .nil

theorem ini_mem {c w l : Nat} {W : World} (hw : w = 0) (hl : l = W.lead 0) : ∀ a ∈ ini, (⟨a.2.1.1, a.2.1.2.1, a.2.1.2.2, .init a.1 a.2.2⟩ : Entry) ∈ prog k q c W w l := by
  subst hw
  suffices h : ∀ a ∈ ini, (⟨a.2.1.1, a.2.1.2.1, a.2.1.2.2, .init a.1 a.2.2⟩ : Entry) ∈ start W 0 l from fun a ha => in_before (List.mem_append_left _ (h a ha))
  unfold start inits ini
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil, ↓reduceIte]
  simp [only, hl, answered, noted]

/-- How many a barrier counts. -/
def Wd.count : Wd → Nat | .rd _ => 256 | .tl _ => 4 | .hd _ | .ly _ => 128 | .sn _ => 32 | .nt => 512 | .bar _ => 64 | _ => 1
theorem Wd.fresh {wd : Wd} (h : wd.isBar = false) : wd.mode.state 0 ∅ = .mbar (MbState.fresh wd.count) := by
  cases wd <;> first | (cases h; done) | (simp [Wd.mode, Mode.state, Mode.came, Mode.debt, Mode.brought, MbState.fresh, count])
theorem Wd.ini {wd : Wd} (h : wd.isBar = false) (ho : wd.Ok) : ∃ pl, (wd.off, pl, wd.count) ∈ ini := by
  have key (o n : Nat) (h : (FA4Causal.ini.any fun a => a.1 == o && a.2.2 == n) = true) : ∃ pl, (o, pl, n) ∈ FA4Causal.ini := by
    obtain ⟨⟨o', pl, n'⟩, h1, h2⟩ := List.any_eq_true.1 h
    simp at h2; obtain ⟨rfl, rfl⟩ := h2; exact ⟨pl, h1⟩
  cases wd <;> first | (cases h; done) | (simp only [Ok] at ho)
  case an | nt => exact key _ _ (by decide)
  all_goals (rename_i u; interval_cases u <;> exact key _ _ (by decide))
theorem Wd.valid (wd : Wd) : wd.mode.Valid := by cases wd <;> simp only [Wd.mode] <;> first | exact ⟨by decide, by decide, by decide⟩ | exact (by decide : 0 < 64)

/-- Two barriers do not overlap. -/
theorem Wd.apart {wd wd' : Wd} (h : wd.isBar = false) (h' : wd'.isBar = false) (ho : wd.Ok) (ho' : wd'.Ok) {p : Nat} (hp : wd.off ≤ p ∧ p < wd.off + 8) (hp' : wd'.off ≤ p ∧ p < wd'.off + 8) : wd = wd' := by
  cases wd <;> first | cases h | skip
  all_goals cases wd' <;> first | cases h' | skip
  all_goals simp only [Ok, off, qFull, qUsed, kFull, kUsed, scored, ready, tail_, summed, heeded, laid, sent, answered, noted] at ho ho' hp hp'
  all_goals first | rfl | (exfalso; omega) | (congr 1; omega)
end Lachesis.FA4Causal
