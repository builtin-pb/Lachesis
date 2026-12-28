import Kernels.MegaMhc.Pulls
import Kernels.MegaMhc.Carries

/-! # How far an event is heard in a block

`W.Reaches P u x n` says that `P`, such as to come after some event, is so of all that a thread of the block of `u` does after it has waited for more than `n` phases of the word `x`. `Begun.across`, `Begun.copied` and `Begun.committed` begin it; `Reaches.next` goes on: what reaches the waits that a word's arrivals rest on reaches the word's own. So an order of two uses of a slot, however many phases lie between them, is a comparison of two counts. -/

namespace Lachesis.MegaMhc
open Front Flow Exec Exec.Ring

variable {S : Launches} {X : Run S}

/-- `P` is so of all that thread `u` does from its step `i` on. -/
def Run.Flow (X : Run S) (P : X.E → Prop) (u : Threads S) (i : Nat) : Prop := ∀ ⦃s : X.E⦄ ⦃i' k : Nat⦄ ⦃z : Ev Loc⦄, X.H.ev s = .own u (u, i') k z → i ≤ i' → X.H.Enters s → P s
/-- What is so of an event is so of what comes after it. -/
def Run.Lasts (X : Run S) (P : X.E → Prop) : Prop := ∀ ⦃a b : X.E⦄, P a → X.H.BasePath a b → P b
/-- To be, or to come after, one of `Q`. -/
def Run.Since (X : Run S) (Q : X.E → Prop) (s : X.E) : Prop := ∃ f, Q f ∧ (f = s ∨ X.H.BasePath f s)
theorem Run.since_lasts (Q : X.E → Prop) : X.Lasts (X.Since Q) := fun _ _ ⟨f, h, h'⟩ p => ⟨f, h, .inr (h'.elim (fun e => e ▸ p) (·.trans p))⟩
theorem Run.Flow.mono {P : X.E → Prop} {u : Threads S} {i i' : Nat} (h : X.Flow P u i) (hi : i ≤ i') : X.Flow P u i' := fun _ _ _ _ a b c => h a (hi.trans b) c
theorem Run.Flow.of {P : X.E → Prop} (L : X.Lasts P) {e : X.E} {u : Threads S} {i i0 k : Nat} {z : Ev Loc} (h : P e) (he : X.H.ev e = .own u (u, i0) k z) (hc : X.H.Leaves e) (hi : i0 < i) : X.Flow P u i := fun _ _ _ _ a b c => L h (Run.path he a (.inl (by omega)) hc c)

namespace Ways
variable (W : Ways X)

/-- `P` is so of all that a thread of the block of `u0` does once it has waited for more than `n` phases of `x`. -/
def Reaches (P : X.E → Prop) (u0 : Threads S) (x n : Nat) : Prop := ∀ u' : Threads S, u'.1 = u0.1 → u'.2.1.val = u0.2.1.val → ∀ i', n < W.hops u' x i' → X.Flow P u' i'

theorem no_commit {u : Threads S} {i o x y : Nat} (h : W.Marks u i ⟨o, x, .com⟩) (hy : (⟨o, x, .com⟩ : Mark).a = y) (hc : commits.contains y = false) : False := by
  obtain ⟨j, t, g1, g2, -⟩ := h
  have := List.all_eq_true.1 (List.all_eq_true.1 commits_all t.1 (Tag.mem_all _ (W.tag_ok u g1))) _ g2
  simp only at this hy
  rw [hy, hc] at this; cases this

variable {W}
theorem Reaches.mono {P : X.E → Prop} {u : Threads S} {x n n' : Nat} (h : W.Reaches P u x n) (hn : n ≤ n') : W.Reaches P u x n' := fun u' a b i' d => h u' a b i' (by omega)
theorem Reaches.into {P : X.E → Prop} {u u' : Threads S} {x n : Nat} (h : W.Reaches P u x n) (a : u'.1 = u.1) (b : u'.2.1.val = u.2.1.val) : W.Reaches P u' x n := fun v c d => h v (c.trans a) (d.trans b)

private theorem hop_ordinary {u : Threads S} {i : Nat} {m : Mark} {b : Bool} {q : X.E} (h : Does X u i m q) (hk : m.k = .hop b) : ∃ z, X.H.ev q = .own u (u, i) 1 z ∧ X.H.tcgen05 q = false := by
  obtain ⟨o, x, k⟩ := m
  cases hk
  obtain ⟨v, h⟩ := h
  exact ⟨_, h, by simp [Exec.tcgen05, h]⟩

/-- What an arriving thread did is heard by those who wait for its next phase, -/
theorem Begun.reaches (B : W.Begun) {P : X.E → Prop} (L : X.Lasts P) {f : X.E} (hf : P f) {u : Threads S} {i k x : Nat} {z : Ev Loc} (h : X.H.ev f = .own u (u, i) k z) (c : X.H.Leaves f) (hx : x ∈ words) (hcom : commits.contains x = false) (hu : holds x (W.who u).w (W.who u).el = true) : W.Reaches P u x (W.arrs u x (i + 1)) :=
  fun _ a b _ lt _ _ _ _ hs hi c' => L hf (B.across a b hx hcom hu h hs (lt.trans_le (W.cnt_mono _ _ hi).2) c c')
/-- and so is all that has reached it by then; -/
theorem _root_.Lachesis.MegaMhc.Run.Flow.reaches (B : W.Begun) {P : X.E → Prop} (L : X.Lasts P) {u : Threads S} {i x : Nat} (F : X.Flow P u i) (hx : x ∈ words) (hcom : commits.contains x = false) (hu : holds x (W.who u).w (W.who u).el = true) : W.Reaches P u x (W.arrs u x i) := by
  intro u' hκ hc i' lt s i'' k z hs hle ent
  obtain ⟨r, -, hr, -⟩ := Run.own_pos hs
  obtain ⟨ia, iq, m, m', b, a, q, h1, h2, h3, h4, h5, h6, -, h8, -, h10, h11, h12, -, h14⟩ := B.cross hκ hc hx hu (List.getElem?_eq_some_iff.1 hr).1.le (Run.here hs) (lt.trans_le (W.cnt_mono u' x hle).2)
  obtain ⟨z, hq, hq'⟩ := hop_ordinary h12 h11
  refine Run.Flow.of L (L (?_ : P a) h14) hq (.inl hq') h2 hs le_rfl ent
  obtain ⟨o, x', kk⟩ := m
  cases kk with
  | init => cases h5
  | hop => cases h5
  | cp b => exact (h6 b rfl).elim
  | arr n tx => obtain ⟨v', h8⟩ := h8; exact F h8 h1 (.inl (by simp [tcgen05, h8]))
  | com => exact (W.no_commit h3 h4 hcom).elim
/-- a copy's completion by those who wait for the phase that it signals, -/
theorem Begun.copies (B : W.Begun) {u : Threads S} {j b : Nat} {m : Mark} (hm : W.Marks u j m) (hk : m.k = .cp b) {i0 a : X.E} (h : X.H.ev i0 = .own u (u, j) 0 (.issue .bulkMb)) (ha : X.H.issueOf a = some i0) (ho : X.H.obj a = false) : W.Reaches (X.Since (X.H.CompletedBy a)) u m.a (W.arrs u m.a j) :=
  fun _ g1 g2 _ lt _ _ _ _ hs hi c' => let ⟨f, h1, h2⟩ := B.copied g1 g2 hm hk h ha ho hs (lt.trans_le (W.cnt_mono _ _ hi).2) c'; ⟨f, h1, .inr h2⟩
/-- and a product's by those who wait for the thread's next commit. -/
theorem Begun.commits (B : W.Begun) {u : Threads S} {j k x : Nat} {c : AsyncOp} (hx : x ∈ words) (hcom : commits.contains x = true) (hu : holds x (W.who u).w (W.who u).el = true) {i0 a : X.E} (h : X.H.ev i0 = .own u (u, j) k (.issue c)) (hcc : c.committed = true) (ha : X.H.issueOf a = some i0) (ho : X.H.obj a = false) : W.Reaches (X.Since (X.H.CompletedBy a)) u x (W.arrs u x (j + 1)) :=
  fun _ g1 g2 _ lt _ _ _ _ hs hi c' => let ⟨f, h1, h2⟩ := B.committed g1 g2 hx hcom hu h hcc ha ho hs (lt.trans_le (W.cnt_mono _ _ hi).2) c'; ⟨f, h1, .inr h2⟩

/-- **What reaches the waits that the arrivals at `y` rest on reaches those at `y`.** -/
theorem Reaches.next (B : W.Begun) {P : X.E → Prop} (L : X.Lasts P) {u : Threads S} {y n : Nat} (R : W.Reaches P u (prior y) n) (hy : y ∈ words) (hcom : commits.contains y = false) : W.Reaches P u y (n + 1 - late y) := by
  intro u' hκ hc i' lt0 s i'' k z hs hle ent
  have hs' := hs
  obtain ⟨r, -, hr, -⟩ := Run.own_pos hs'
  have hi := (List.getElem?_eq_some_iff.1 hr).1.le
  have hh := Run.here hs'
  have lt := lt0.trans_le (W.cnt_mono u' y hle).2
  clear hle lt0 i'
  rename' i'' => i'
  obtain ⟨iq, h1, m', b, q, h2, h3, h4, h5, h6⟩ := W.hop_there u' (w := ⟨u.1, u.2.1.val, y⟩) hκ hc (Nat.zero_lt_of_lt lt) le_rfl hi hh
  have h0 := (parts_fine hy).1
  obtain ⟨a, ⟨v, ia, m, g1, g2, g3, g4, g5, g6, g7, g8⟩, -, -, k4⟩ := B.heard h6 (j := W.hops u' y i' - 1) (by omega) (p := 0) (by dsimp only; omega)
  have g3 : m.a = y := g3
  have g6 : W.hops u' y i' - 1 = W.arrs v y ia := g6
  have hv := (W.arrives v g4 g5).1
  have r := W.rest v g4 g5 (y := prior y) (d := late y) (List.mem_append_left _ (List.mem_map.2 ⟨y, List.mem_filter.2 ⟨hy, g3 ▸ hv⟩, by rw [g3]⟩))
  rw [g3] at r
  have hv := g8.here
  have F := R v g1 g2 ia (by omega)
  obtain ⟨z, hq, hq'⟩ := hop_ordinary h5 h4
  refine Run.Flow.of L (L (?_ : P a) k4) hq (.inl hq') h1 hs le_rfl ent
  obtain ⟨o, x', kk⟩ := m
  cases kk with
  | init => cases g5
  | hop => cases g5
  | cp b => unfold seatOf at g7; dsimp only at g7 g3; rw [g3] at g7; omega
  | arr n tx => obtain ⟨v', h8⟩ := g8; exact F h8 le_rfl (.inl (by simp [tcgen05, h8]))
  | com => exact (W.no_commit g4 g3 hcom).elim
end Ways
end Lachesis.MegaMhc
