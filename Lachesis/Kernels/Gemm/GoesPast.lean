import Kernels.Gemm.GoesRing

/-! # Where the arrivals stand, and who has come before them -/

namespace Lachesis.Gemm
open Front Exec Ring

variable {k : KLaunch} {d : KDecoded}

section
variable {c w V : Nat} {x : Entry} (h : Kind k c w V x) {r tx s : Nat} {wr : Wr} {sc : Scope} {ds : List Nat}
include h

/-- Where the arrivals stand, by their barrier. -/
theorem at_full (ha : x.act = .arrive r (fullAt s) tx wr sc) (hs : s < 8) : x.v ≤ V ∧ ∃ j < steps k, x.j = j + 1 ∧ base j + 5 < x.i := by
  have := h.2; rw [ha] at this; dsimp only at this
  unfold fullAt goAt askedAt ansAt temptyAt doneAt backAt at this
  rcases this with ⟨-, h⟩ | ⟨⟨_, _, h⟩, -⟩ | ⟨⟨_, _, h⟩, -⟩ | ⟨⟨_, _, h⟩, -⟩ | ⟨⟨_, _, h⟩, -⟩ | h | ⟨⟨_, _, h⟩, -⟩ <;> first | exact h | omega
theorem at_go (ha : x.act = .arrive r (goAt s) tx wr sc) (hs : s < 2) : x.v ≤ V ∧ x.j = 0 ∧ x.i = 428 := by
  have := h.2; rw [ha] at this; dsimp only at this
  unfold fullAt goAt askedAt ansAt temptyAt doneAt backAt at this
  rcases this with ⟨⟨_, _, h⟩, -⟩ | ⟨-, h⟩ | ⟨⟨_, _, h⟩, -⟩ | ⟨⟨_, _, h⟩, -⟩ | ⟨⟨_, _, h⟩, -⟩ | h | ⟨⟨_, _, h⟩, -⟩ <;> first | exact h | omega
theorem at_asked (ha : x.act = .arrive r (askedAt s) tx wr sc) (hs : s < 2) : x.v ≤ V ∧ x.j = 0 ∧ x.i = 747 := by
  have := h.2; rw [ha] at this; dsimp only at this
  unfold fullAt goAt askedAt ansAt temptyAt doneAt backAt at this
  rcases this with ⟨⟨_, _, h⟩, -⟩ | ⟨⟨_, _, h⟩, -⟩ | ⟨-, h⟩ | ⟨⟨_, _, h⟩, -⟩ | ⟨⟨_, _, h⟩, -⟩ | h | ⟨⟨_, _, h⟩, -⟩ <;> first | exact h | omega
theorem at_ans (ha : x.act = .arrive r (ansAt s) tx wr sc) (hs : s < 2) : x.v ≤ V ∧ x.j = 0 ∧ x.i = 758 := by
  have := h.2; rw [ha] at this; dsimp only at this
  unfold fullAt goAt askedAt ansAt temptyAt doneAt backAt at this
  rcases this with ⟨⟨_, _, h⟩, -⟩ | ⟨⟨_, _, h⟩, -⟩ | ⟨⟨_, _, h⟩, -⟩ | ⟨-, h⟩ | ⟨⟨_, _, h⟩, -⟩ | h | ⟨⟨_, _, h⟩, -⟩ <;> first | exact h | omega
theorem at_tempty (ha : x.act = .arrive r (temptyAt s) tx wr sc) (hs : s < 4) : x.v ≤ V ∧ x.j = 0 ∧ x.i = 1761 := by
  have := h.2; rw [ha] at this; dsimp only at this
  unfold fullAt goAt askedAt ansAt temptyAt doneAt backAt at this
  rcases this with ⟨⟨_, _, h⟩, -⟩ | ⟨⟨_, _, h⟩, -⟩ | ⟨⟨_, _, h⟩, -⟩ | ⟨⟨_, _, h⟩, -⟩ | ⟨-, h⟩ | h | ⟨⟨_, _, h⟩, -⟩ <;> first | exact h | omega
theorem at_back (ha : x.act = .arrive r (backAt s) tx wr sc) (hs : s < 2) : x.v ≤ V ∧ (w = 2 ∧ x.j = steps k + 1 ∧ x.i = 575 ∨ w = 1 ∧ rk k c = 0 ∧ x.j = 0 ∧ x.i = 799 ∨ w = 0 ∧ x.j = 0 ∧ x.i = 885 ∨ 4 ≤ w ∧ x.j = 0 ∧ x.i = 1161) := by
  have := h.2; rw [ha] at this; dsimp only at this
  unfold fullAt goAt askedAt ansAt temptyAt doneAt backAt at this
  rcases this with ⟨⟨_, _, h⟩, -⟩ | ⟨⟨_, _, h⟩, -⟩ | ⟨⟨_, _, h⟩, -⟩ | ⟨⟨_, _, h⟩, -⟩ | ⟨⟨_, _, h⟩, -⟩ | h | ⟨-, h⟩ <;> first | exact h | omega
theorem at_empty (ha : x.act = .commit (emptyAt s) ds) (hs : s < 8) : x.v ≤ V ∧ x.j ≠ 0 ∧ x.j ≤ steps k ∧ x.i = 1006 := by
  have := h.2; rw [ha] at this; dsimp only at this
  unfold emptyAt tfullAt at this
  rcases this with ⟨-, h1, ⟨-, h⟩ | ⟨⟨_, _, h⟩, -⟩⟩ <;> first | exact ⟨h1, h⟩ | omega
theorem at_tfull (ha : x.act = .commit (tfullAt s) ds) (hs : s < 4) : x.v ≤ V ∧ x.j = steps k + 1 ∧ x.i = 1022 := by
  have := h.2; rw [ha] at this; dsimp only at this
  unfold emptyAt tfullAt at this
  rcases this with ⟨-, h1, ⟨⟨_, _, h⟩, -⟩ | ⟨-, h⟩⟩ <;> first | exact ⟨h1, h⟩ | omega
end

namespace World
variable {E : Type} {W : World k d E} (R : W.Right) {t u : Thread k}

theorem same_block (W : World k d E) (h : clu u = clu t) (hr : rk k u.1 = rk k t.1) : u.1 = t.1 := Fin.ext (block_ext W.set u.1.isLt t.1.isLt h hr)

theorem clu_fin (h : u.1 = t.1) : clu u = clu t := by unfold clu; rw [h]

include R

/-- An arrival is an entry's. -/
theorem arr_do {w : Wd} {m p : Nat} {a : E} (h : W.bars.arr w m p a) : ∃ (u : Thread k) (y : Entry) (i j : Nat) (y' : Ev Loc) (e : E), W.Do u i y j y' e ∧ w.Seat m p u y ∧ y ∈ W.prog u ∧ Kind k u.1 (wp u) (W.sq (clu u)) y := by
  obtain ⟨-, -, u, i, y, i0, hs, hh⟩ := h
  cases hh with
  | own D => exact ⟨u, y, i, _, _, _, D, hs, (R.mem D).1, kind (R.mem D).1⟩
  | unit D => exact ⟨u, y, i, _, _, _, D, hs, (R.mem D).1, kind (R.mem D).1⟩

/-- Who is past a wait for `m` phases has had all their arrivals. -/
theorem waited_for {i j o m : Nat} {q : Bool} {rd : Rd} {s : Scope} {y z : Entry} {y' : Ev Loc} {e : E} (D : W.Do u i y j y' e) (hz : z ∈ W.prog u) (hl : z.lead = false) (ha : z.act = .wait o q rd s) (hlt : z.lt y) {w : Wd} (hw : w.place = mb u.1 o)
    (hm : ∀ {i j s c v e}, W.Do u i z j (.acc ⟨w.place, .read s (.wait c) v⟩) e → W.bars.wait w m e) {n p : Nat} (hn : n < m) (hp : p < (w.mode k).slots) : ∃ a, W.bars.arr w n p a := by
  obtain ⟨i', r, -, O⟩ := R.past D hz (fun h => by rw [hl] at h; cases h) hlt
  obtain ⟨m', hd⟩ := O.did
  have h0 := O.ptr
  generalize W.told u i' = q0 at hd h0
  generalize W.told u (i' + 1) = q1 at hd
  rw [ha] at hd
  cases hd with
  | wait =>
    obtain ⟨e', he⟩ := O.all (j := 1) (n := 0) rfl
    rw [← hw] at he
    obtain ⟨a, h, -⟩ := (((W.rules R).good W.ha e').wait (hm ⟨O.tag, he⟩)).reached n hn p hp
    exact ⟨a, h⟩
  | loose hp => exact absurd h0 hp
  | bad hs => cases hs

/-- Who is past an election has seen all lanes there. -/
theorem elected {i j : Nat} {y z : Entry} {y' : Ev Loc} {e : E} (D : W.Do u i y j y' e) (hz : z ∈ W.prog u) (ha : z.act = .elect) (hlt : z.lt y) (hc : t.1 = u.1) (hw : wp t = wp u) : ∃ i' j' y' e', W.Do t i' z j' y' e' := by
  obtain ⟨i', r, -, O⟩ := R.past D hz (fun h => by have := (kind hz).1 h; rw [ha] at this; cases this) hlt
  obtain ⟨m', hd⟩ := O.did
  have h0 := O.ptr
  have hf := O.fine
  generalize W.told u i' = q0 at hd h0
  generalize W.told u (i' + 1) = q1 at hd
  rw [ha] at hd
  cases hd with
  | elect =>
    obtain ⟨e', he⟩ := O.all (j := 1) (n := 0) rfl
    obtain ⟨i2, j2, s', v', a, h, -⟩ := R.hear ⟨O.tag, he⟩ t hc hw
    exact ⟨i2, j2, _, _, h⟩
  | loose _ hl => rcases hl with hl | ⟨_, hl⟩ | ⟨_, _, _, _, hl⟩ <;> cases hl
  | bad => cases hf
end World
end Lachesis.Gemm
