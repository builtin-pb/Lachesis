import Kernels.MegaMoe.Layer
import Kernels.MegaMoe.Plain4
import Kernels.MegaMoe.Wrote
import Proofs.Kit.Cut

/-! # The numbers, part by part

What the layer computes goes through the buffer by three places that are each written once: a row's place in the pool, its place between the products, and its place among the results. So of each byte there it is enough to say what every write leaves in it (`Wrote`); whoever reads it behind the write, and the end of the run, find that number. Shared memory and Tensor Memory, which are used again and again, stand inside the proofs of the steps from one place to the next. -/

namespace Lachesis.MegaMoe
open Front Exec

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- Where the scale of the `c`th 32 numbers of the row at place `p` is, in the scales that begin at `a`. -/
def scaleAt (a p c : Nat) : Nat := a + (4 * (168960 * (c / 4) + (256 * (p / 240) + turn (p % 240))) + c % 4)

/-- **What stands between the products for the row at place `p`**: the numbers and their scales. -/
def Middle (W : World k d C) (p : Nat) (mid : Nat → List Nat × Nat) : Prop :=
  ∀ c < 64, (mid c).1.length = 32 ∧ (∀ j < 32, W.Wrote (buf (246465792 + 2048 * p + (32 * c + j))) ((mid c).1.getD j 0)) ∧ W.Wrote (buf (scaleAt 289719552 p c)) (mid c).2

/-- Read `r` gets the number `v` at place `l`. -/
def World.Gets (W : World k d C) (r : W.E) (l : Loc) (v : Nat) : Prop := ∃ q : Nat, (W.H.fp r)[q]? = some l ∧ (W.H.rv r).part (W.H.space l).bits q = some v

/-- **What the epilogue loads of the products for the row at place `p`**, in tasks of kind `kd`: in the task for slice `s` the block of rank `r` has 128 numbers of the row, from number `128 (2 s + r)` on, in the row's column of the round's accumulator. A load gets the number that `sum` says, where it says one. -/
def Shows (W : World k d C) (kd p : Nat) (sum : Nat → Option Nat) : Prop :=
  ∀ {r i0 : W.E} {t : Thread k} {i j n s R : Nat} {y : Ev Loc} {b : Access Loc W.E .unit}, W.H.ev i0 = .own t (t, i) j y → W.H.ev r = .unit i0 b → 8 ≤ wp t → World.rnd W t i = n + 1 → W.Job t.1 n kd (p / 240) s → R < 128 →
    W.H.In r (.cell t.1 R (240 * (n % 2) + p % 240)) → ∀ v, sum (128 * (2 * s + rk t) + R) = some v → W.Gets r (.cell t.1 R (240 * (n % 2) + p % 240)) v

/-- **The parts of the layer's numbers**, in a run that ends. -/
structure Layer (W : World k d C) : Prop where
  /-- The first product and what follows on it. -/
  first : ∀ {p x}, W.At p x → ∃ mid, Middle W p mid ∧ ∀ c < 64, ∀ g u : List Nat, (List.range 32).mapM (fun j => firstSum k d C (C.expert x) x (gate c j)) = some g → (List.range 32).mapM (fun j => firstSum k d C (C.expert x) x (gate c j + 8)) = some u →
    Inner g u (number k d (inBuffer k 192244992 + 4 * x)) (mid c).1 (mid c).2
  /-- The second product, rounded once, among the results. -/
  second : ∀ {p x mid}, W.At p x → Middle W p mid → ∀ h < 2048, ∀ v, secondSum k d C (C.expert x) mid h = some v →
    ∃ a < 2 ^ 16, Narrow v a ∧ ∀ b < 2, W.Wrote (buf (300532992 + 4096 * x + 2 * h + b)) (bits a (8 * b) 8)
  /-- The output is made from it: added to zero and rounded again; or it is zero, for padding. -/
  out : ∀ x < rows k, ∀ h < 2048, if C.expert x < 16 then
      ∀ a < 2 ^ 16, (∀ b < 2, W.Wrote (buf (300532992 + 4096 * x + 2 * h + b)) (bits a (8 * b) 8)) → ∃ y, (∃ b c, Widen a b ∧ Plus 0 b c ∧ Narrow c y) ∧ ∀ b < 2, W.Wrote (.heap 1 (4096 * x + 2 * h + b)) (bits y (8 * b) 8)
    else ∀ b < 2, W.Wrote (.heap 1 (4096 * x + 2 * h + b)) 0

namespace World
/-- A byte has a last write. -/
theorem lastOf (W : World k d C) (hx : (k.prog d).Executes W.runs W.H) (l : Loc) : ∃ w, Last k W.H w l := by
  let S := {w : W.E // ¬W.H.IsInit w ∧ W.H.Writes w ∧ W.H.In w l}
  have : Finite S := (W.he.finite_noninitial.subset fun _ h => h.1 : {w : W.E | ¬W.H.IsInit w ∧ W.H.Writes w ∧ W.H.In w l}.Finite)
  by_cases hS : Nonempty S
  · have : IsTrans S fun a b => W.H.co b.1 a.1 := ⟨fun a b c h1 h2 => W.ha.wf.co_trans _ _ _ h2 h1 ⟨l, c.2.2.2, a.2.2.2⟩⟩
    have : Std.Irrefl (α := S) fun a b => W.H.co b.1 a.1 := ⟨fun a h => W.ha.wf.co_irrefl _ h⟩
    obtain ⟨a, -, ha⟩ := (Finite.wellFounded_of_trans_of_irrefl (fun a b : S => W.H.co b.1 a.1)).has_min Set.univ ⟨hS.some, trivial⟩
    refine ⟨a.1, a.2.2.1, a.2.2.2, fun w' hw' hco => ?_⟩
    have h1 := (W.ha.wf.co_wf _ _ hco).2.1
    by_cases hi : W.H.IsInit w'
    · exact W.ha.wf.co_irrefl _ (W.ha.wf.co_trans _ _ _ hco (W.ha.wf.co_init _ _ hi a.2.2.1 ⟨l, hw', a.2.2.2⟩ fun e => a.2.1 (e ▸ hi)) ⟨l, a.2.2.2, a.2.2.2⟩)
    · exact ha ⟨w', hi, h1, hw'⟩ trivial hco
  · obtain ⟨name, -, h1, h2, -⟩ := hx
    obtain ⟨e, he⟩ := h1 (.init l) rfl
    have h3 := h2 e
    rw [he] at h3
    have h4 : W.H.ev e = .init l ((k.prog d).init l) := by
      cases h5 : W.H.ev e <;> simp_all [Prog.evAt, Event.mapE]
      obtain ⟨rfl, h⟩ := h3; exact h.symm
    exact ⟨e, by simp [Writes, h4], by simp [In, fp, h4], fun w' hw' hco => W.ha.wf.co_irrefl _ (W.ha.wf.co_trans _ _ _ hco (W.ha.wf.co_init _ _ (Classical.byContradiction fun hi => hS ⟨w', hi, (W.ha.wf.co_wf _ _ hco).2.1, hw'⟩) (W.ha.wf.co_wf _ _ hco).1 ⟨l, hw', (W.ha.wf.co_wf _ _ hco).2.2.choose_spec.1 |> fun _ => by simp [In, fp, h4]⟩ fun e => W.ha.wf.co_irrefl _ (e ▸ hco)) ⟨l, by simp [In, fp, h4], by simp [In, fp, h4]⟩)⟩
/-- **Of a byte that is written so, the end is that.** -/
theorem Wrote.last (hx : (k.prog d).Executes W.runs W.H) {l : Loc} {n : Nat} (h : W.Wrote l n) : ∃ w i x, Last k W.H w l ∧ (W.H.fp w)[i]? = some l ∧ W.H.wv w = .num x ∧ ¬W.H.IsInit w ∧ bits x (8 * i) 8 = n := by
  obtain ⟨w, hw⟩ := W.lastOf hx l
  obtain ⟨⟨w', h1, h2, h3⟩, hl⟩ := h
  have hi : ¬W.H.IsInit w := fun hi => by
    by_cases e : w = w'
    · exact h2 (e ▸ hi)
    · exact hw.2.2 _ h3 (W.ha.wf.co_init _ _ hi h1 ⟨l, hw.2.1, h3⟩ e)
  obtain ⟨i, hf⟩ := List.mem_iff_getElem?.1 hw.2.1
  obtain ⟨x, h4, h5⟩ := hl w i hw.1 hi hf
  exact ⟨w, i, x, hw, hf, h4, hi, h5⟩
end World

theorem ends_of (hx : (k.prog d).Executes W.runs W.H) {a n v : Nat} (h : ∀ b < n, ∃ l, k.allocLoc 1 (a + b) = some l ∧ W.Wrote l (bits v (8 * b) 8)) : Ends k W.H a n v := fun b hb => by
  obtain ⟨l, h1, h2⟩ := h b hb
  obtain ⟨w, i, x, h3, h4, h5, -, h6⟩ := h2.last hx
  exact ⟨l, w, i, x, h1, h3, h4, h5, h6⟩

/-- **The layer is computed.** -/
theorem output_of (hx : (k.prog d).Executes W.runs W.H) (M : Remains W) (L : Layer W) : Output k d C W.H := by
  have hout : ∀ {j}, j < Arr.size k .output → k.allocLoc 1 (Arr.output.addr k + j) = some (.heap 1 j) := fun hj => W.set.arr_loc .output hj
  have hsz : Arr.size k .output = 4096 * rows k := by simp [Arr.size]
  refine ⟨fun x hr => ?_, fun j hj => ?_, fun j hj => ?_, ⟨fun w hw b hb => ?_, fun b h1 h2 => ?_⟩, fun w l h1 h2 h3 h4 => ?_⟩
  · unfold Row
    split_ifs with he
    · obtain ⟨p, A⟩ := M.taken x hr he
      obtain ⟨mid, Mi, H⟩ := L.first A
      refine ⟨mid, H, fun h hh v _ h2 => ?_⟩
      obtain ⟨a, ha, h3, h4⟩ := L.second A Mi h hh v h2
      have := L.out x hr h hh
      rw [ite_eq_left he] at this
      obtain ⟨y, ⟨b', c, h5, h6, h7⟩, h8⟩ := this a ha h4
      exact ⟨y, ⟨a, b', c, h3, h5, h6, h7⟩, ends_of hx fun b hb => ⟨_, by
        rw [show Arr.output.addr k + 2 * (2048 * x + h) + b = Arr.output.addr k + (4096 * x + 2 * h + b) by omega]; exact hout (by omega), h8 b hb⟩⟩
    · intro h hh
      have := L.out x hr h hh
      rw [ite_eq_right he] at this
      exact ends_of hx fun b hb => ⟨_, by
        rw [show Arr.output.addr k + 2 * (2048 * x + h) + b = Arr.output.addr k + (4096 * x + 2 * h + b) by omega]; exact hout (by omega), by rw [show bits 0 (8 * b) 8 = 0 by simp [bits]]; exact this b hb⟩
  · obtain ⟨w', h1, h2, h3⟩ := M.full j hj
    obtain ⟨w, hw⟩ := W.lastOf hx (.heap 1 j)
    have hi : ¬W.H.IsInit w := fun hi => by
      by_cases e : w = w'
      · exact h2 (e ▸ hi)
      · exact hw.2.2 _ h3 (W.ha.wf.co_init _ _ hi h1 ⟨_, hw.2.1, h3⟩ e)
    obtain ⟨n, hn⟩ := M.num hw.1 hw.2.1 ⟨j, .inr rfl⟩ hi
    exact ⟨_, w, n, hout hj, hw, hn, fun h => absurd h hi⟩
  · obtain ⟨w, hw⟩ := W.lastOf hx (.heap 0 j)
    have hl : k.allocLoc 1 (Arr.buffer.addr k + j) = some (.heap 0 j) := W.set.arr_loc .buffer hj
    by_cases hi : W.H.IsInit w
    · obtain ⟨n, hn⟩ := W.set.arr_num (x := .buffer) (by decide) hj
      refine ⟨_, w, n, hl, hw, ?_, fun _ => rfl⟩
      obtain ⟨l', v, h⟩ := hi
      have h1 : Loc.heap 0 j = l' := by simpa [In, fp, h] using hw.2.1
      subst h1
      rw [show W.H.wv w = v by simp [wv, h], W.he.initial_value h]; exact hn
    · obtain ⟨n, hn⟩ := M.num hw.1 hw.2.1 ⟨j, .inl rfl⟩ hi
      exact ⟨_, w, n, hl, hw, hn, fun _ => rfl⟩
  · obtain ⟨w', h1⟩ := W.lastOf hx (buf (w.1 + b))
    obtain ⟨i, x, h2, h3, h4⟩ := M.words w hw b hb w' ⟨h1.1, h1.2.1, fun w' _ h => h1.2.2 w' h⟩
    have h5 : w.1 + b < 28 := by simp only [after, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
    exact ⟨_, w', i, x, by rw [show inBuffer k w.1 + b = Arr.buffer.addr k + (w.1 + b) by unfold inBuffer; omega]; exact W.set.arr_loc .buffer (show w.1 + b < 371311872 by omega), h1, h2, h3, h4⟩
  · intro j hj
    obtain ⟨w', h3⟩ := W.lastOf hx (buf b)
    obtain ⟨i, x, h4, h5, h6⟩ := M.zeros b h1 h2 w' ⟨h3.1, h3.2.1, fun w' _ h => h3.2.2 w' h⟩
    obtain rfl : j = 0 := by omega
    exact ⟨_, w', i, x, by rw [show inBuffer k b + 0 = Arr.buffer.addr k + b from rfl]; exact W.set.arr_loc .buffer (show b < 371311872 by omega), h3, h4, h5, by rw [h6]; simp [bits]⟩
  · rcases M.only w l h1 h2 h3 h4 with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · exact ⟨.buffer, .inl rfl, j, hj, W.set.arr_loc .buffer hj⟩
    · exact ⟨.output, .inr rfl, j, hj, W.set.arr_loc .output hj⟩
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.output_of
