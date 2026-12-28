import Kernels.MegaMhc.Spans
import Kernels.MegaMhc.Shared
import Kernels.MegaMhc.Cells

/-! # The turns of the slots

`W.Turn Q e u y n y' n'` is what one use `e` of a slot has of its ring: it comes after all that reaches the first `n` phases of the word `y`, and an event of `Q`, that ends the use, reaches those who wait for phase `n' + 1` of `y'`. The theorems give it for each kind of use, by the split. -/

namespace Lachesis.MegaMhc
open Front Flow Exec

namespace Ways
variable {S : Launches} {X : Run S} (W : Ways X)

structure Turn (Q : X.E → Prop) (e : X.E) (u : Threads S) (y n y' n' : Nat) : Prop where
  gets : ∀ {P : X.E → Prop}, X.Lasts P → ∀ {m : Nat}, m < n → W.Reaches P u y m → P e
  gives : W.Reaches (X.Since Q) u y' n'

/-- A proxy fence of a thread of the block of `u` after `e`. -/
def Fenced (X : Run S) (e : X.E) (u : Threads S) (f : X.E) : Prop := X.H.BasePath e f ∧ ∃ v r k, v.1 = u.1 ∧ v.2.1.val = u.2.1.val ∧ X.H.ev f = .own v r k (.fence (.proxy (.sp .shared)))

/-- `f` completes the unit's access `e`, whatever the proxy: a wait for the group's reads alone does not. -/
def _root_.Lachesis.MegaMhc.Run.Ends (X : Run S) (e f : X.E) : Prop := X.H.CompletedBy e f ∧ ∀ t r k n, X.H.ev f ≠ .own t r k (.asyncWait (.groupRead n))

variable {W}
/-- What waits before it is given goes on to it: for the thread's own access, -/
theorem gets_own {e : X.E} {u : Threads S} {i k o y n : Nat} {z : Ev Loc} (he : X.H.ev e = .own u (u, i) k z) (ht : X.H.tcgen05 e = false) (ho : o ≤ i) (hn : n ≤ W.hops u y o) : ∀ {P : X.E → Prop}, X.Lasts P → ∀ {m : Nat}, m < n → W.Reaches P u y m → P e :=
  fun _ _ hm R => R u rfl rfl o (by omega) he ho (.inl ht)
/-- a bulk copy's, -/
theorem gets_bulk {e i0 : X.E} {u : Threads S} {i k o y n : Nat} {c : AsyncOp} (h0 : X.H.ev i0 = .own u (u, i) k (.issue c)) (hc : c.tcgen05 = false) (hi : X.H.issueOf e = some i0) (hb : X.H.obj e = false) (ho : o ≤ i) (hn : n ≤ W.hops u y o) :
    ∀ {P : X.E → Prop}, X.Lasts P → ∀ {m : Nat}, m < n → W.Reaches P u y m → P e :=
  fun L _ hm R => L (gets_own h0 (by simp [tcgen05, h0, hc]) ho hn L hm R) (IssueEdge.base ⟨hb, hi⟩)
/-- and one of `tcgen05`, behind an after-fence. -/
theorem gets_tc {e i0 : X.E} {u : Threads S} {j o y n i k : Nat} {c : AsyncOp} {x : Tag × Spot} (hx : W.tag u j = some x) (ha : x.1.has .after o = true) (h0 : X.H.ev i0 = .own u (u, i) k (.issue c)) (hc : c.tcgen05 = true) (hi : X.H.issueOf e = some i0) (hb : X.H.obj e = false) (ho : W.base u j + o < i) (hn : n ≤ W.hops u y (W.base u j + o)) :
    ∀ {P : X.E → Prop}, X.Lasts P → ∀ {m : Nat}, m < n → W.Reaches P u y m → P e :=
  fun L _ hm R => L (issued L hx ha (R u rfl rfl _ (by omega)) le_rfl h0 ho (by simp [tcgen05, h0, hc])) (IssueEdge.base ⟨hb, hi⟩)

theorem np_sm (X : Run S) {κ : Fin S.launches.length} {c o : Nat} {u : Threads S} (hu : u.1 = κ) : ∀ l', (sid S).byte l' = sm ⟨S, κ⟩ c o → ¬Plain ⟨S, u.1⟩ l' := by
  intro l' h hp
  subst hu
  obtain ⟨-, -, e⟩ := sm_of (ρ := fun _ => 0) (c' := c) (w := 0) (L := 0) (d := 0) (B := 0) (wr := true) (p := .quiet) X (.inl hp) h
  obtain ⟨_, e', _, _, h4⟩ := hp.apart
  exact h4 _ _ _ (Prod.mk.inj (e'.symm.trans e)).2

section
variable {e : X.E} {u : Threads S} {j : Nat} {x : Tag × Spot} {it : Item} {p : Place} {wr : Bool}
theorem Use.lt (U : W.Use e u j x it p wr) : it.o < x.1.log.len := Tag.item_lt (W.tag_ok u U.tag) U.item
theorem Use.bare (U : W.Use e u j x it p wr) : it.on = none := by
  have hp := U.place
  unfold Item.place at hp; cases h : it.on with
  | none => rfl
  | some => simp [h] at hp

/-- **A tile's copy**: its signal is its completion. -/
theorem Use.fill (B : W.Begun) (U : W.Use e u j x it p wr) (hm : X.H.IsMemOp e) {b : Buf} {o q : Nat} {a : Box} (hp : p = .fill b o q a) (hq : 226304 ≤ q) {ob : Nat} (hl : X.H.In e (sm ⟨S, u.1⟩ u.2.1 ob)) (hob : ob < 226304)
    {y oi oo n n' : Nat} (h1 : oi ≤ it.o) (h2 : it.o ≤ oo) (hi : W.hops u y (W.base u j + oi) = n) (ho : W.arrs u (1024 + q) (W.base u j + oo) = n') :
    (∃ i0 b', X.H.ev e = .unit i0 b' ∧ X.H.ev i0 = .own u (u, W.base u j + it.o) 0 (.issue .bulkMb) ∧ b'.op.obj = false ∧ b'.op.operand? = none ∧ ((∃ s, b'.op = .copy s) ∨ b'.op = .write .weak 0)) ∧ W.Turn (X.H.CompletedBy e) e u y n (1024 + q) n' := by
  subst hp
  obtain ⟨i0, b', h3, h4, D⟩ := U.unit rfl hm hl (np_sm X rfl)
  have hD : (∃ s, b'.op = .copy s) ∨ b'.op = .write .weak 0 := by
    have hl' := hl
    unfold Exec.In at hl'
    rw [Exec.fp_unit h3] at hl'
    obtain ⟨l', hl', hb⟩ := List.mem_map.1 hl'
    rcases D with ⟨D, -⟩ | D | D | ⟨-, D⟩
    · obtain ⟨o', rfl⟩ := D l' hl'
      rw [byte_gl (k := ⟨S, u.1⟩) _ _ (X.setup u.1).mem] at hb; exact (hp_ne_sm hb).elim
    · exact .inl D
    · exact .inr D
    · rw [D] at hl'
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hl'
      rw [byte_sm (k := ⟨S, u.1⟩)] at hb
      have := (sm_inj.1 hb).2.2; omega
  have ho0 : b'.op.obj = false ∧ b'.op.operand? = none := by rcases hD with ⟨s, h⟩ | h <;> rw [h] <;> exact ⟨rfl, rfl⟩
  have hb : X.H.obj e = false := (obj_unit h3).trans ho0.1
  have hi0 : X.H.issueOf e = some i0 := by simp [issueOf, h3]
  refine ⟨⟨i0, b', h3, h4, ho0.1, ho0.2, hD⟩, gets_bulk h4 rfl hi0 hb (o := W.base u j + oi) (by omega) hi.ge, ?_⟩
  have M : W.Marks u (W.base u j + it.o) ⟨it.o, 1024 + q, .cp b.box⟩ := ⟨j, x, U.tag, fill_mark (W.tag_ok u U.tag) U.item U.place, rfl⟩
  exact (B.copies M rfl h4 hi0 hb).mono ((W.cnt_mono u _ (by omega)).1.trans ho.le)

/-- **A copy to global memory**: the commit of its group, at `og`, and the wait for all, at `od`, complete it. -/
theorem Use.save (B : W.Begun) (U : W.Use e u j x it p wr) (hm : X.H.IsMemOp e) {b : Buf} {o : Nat} {a : Box} (hp : p = .save b o a) {ob : Nat} (hl : X.H.In e (sm ⟨S, u.1⟩ u.2.1 ob))
    {y y' oi oo og od n n' : Nat} (h1 : oi ≤ it.o) (h2 : it.o < og) (h3 : og < od) (h4 : od < oo) (hg : x.1.has .group og = true) (hd : x.1.has .done od = true) (hi : W.hops u y (W.base u j + oi) = n) (ho : W.arrs u y' (W.base u j + oo) = n')
    (hx : y' ∈ words) (hcom : commits.contains y' = false) (hu : holds y' (W.who u).w (W.who u).el = true) :
    (∃ i0 b', X.H.ev e = .unit i0 b' ∧ X.H.ev i0 = .own u (u, W.base u j + it.o) 0 (.issue .bulkGroup) ∧ b'.op.obj = false) ∧ W.Turn (X.Ends e) e u y n y' n' := by
  subst hp
  obtain ⟨i0, b', h5, h6, D⟩ := U.unit rfl hm hl (np_sm X rfl)
  have ho0 : b'.op.obj = false := by rcases D with ⟨s, h⟩ | ⟨s, h⟩ <;> rw [h] <;> rfl
  have hb : X.H.obj e = false := (obj_unit h5).trans ho0
  have hi0 : X.H.issueOf e = some i0 := by simp [issueOf, h5]
  refine ⟨⟨i0, b', h5, h6, ho0⟩, gets_bulk h6 rfl hi0 hb (o := W.base u j + oi) (by omega) hi.ge, ?_⟩
  have F : X.Flow (X.Since (X.Ends e)) u (W.base u j + oo) := by
    intro s i' k z hs hle c
    obtain ⟨r, -, hr, -⟩ := Run.own_pos hs
    have hr := (List.getElem?_eq_some_iff.1 hr).1
    obtain ⟨g, hg⟩ := W.lit U.tag hg rfl (by omega) ((Run.here hs).mono (by omega))
    obtain ⟨d, hd⟩ := W.lit U.tag hd rfl (by omega) ((Run.here hs).mono (by omega))
    obtain ⟨name, -, -, -, hro, -⟩ := id X.he
    refine ⟨d, ⟨⟨hb, .inr ⟨i0, .bulkGroup, ⟨hi0, by simp [asyncOp, h6]⟩, ?_⟩⟩, fun t r k n h => by rw [hd] at h; cases h⟩, .inr (Run.path hd hs (.inl (by omega)) (.inl (by simp [tcgen05, hd])) c)⟩
    simp only [TrackedByArm, hd, ite_true]
    exact ⟨.inl trivial, g, Prog.po_own hro h6 hg (.inl (by omega)), ⟨_, _, _, hg⟩, Prog.po_own hro hg hd (.inl (by omega))⟩
  exact ho ▸ F.reaches B (Run.since_lasts _) hx hcom hu

/-- **A lane's load or store**, before a barrier of its warp: past that, and past a proxy fence where the elected lane has one, the elected lane hands on. -/
theorem Use.plain (B : W.Begun) (U : W.Use e u j x it p wr) (hm : X.H.IsMemOp e) {st : Bool} {n0 o : Nat} {ρ : Rel} (hp : p = .sm st n0 o ρ) (hn : n0 ≠ 8) (hb : o ≠ 226588) {i : Nat} (hj : j + (W.who u).skip = 7 + i) (ht : i < (W.who u).turns) (h3 : 3 ≤ (W.who u).w) (h16 : (W.who u).w < 16)
    (hM : meeting x.1 false = true) (hlt : it.o ≤ x.1.barrier false) {y y' oi v R v' R' : Nat} {oo : Bool → Nat} (h1 : oi ≤ it.o)
    (r1 : (⟨y, oi, true, v, R⟩ : Epoch) ∈ epochs (W.who u).w (W.who u).el (W.who u).half (decide (i + 1 = (W.who u).turns)) (i % 24))
    (r2 : ∀ h, (⟨y', oo h, false, v', R'⟩ : Epoch) ∈ epochs (W.who u).w true h (decide (i + 1 = (W.who u).turns)) (i % 24)) (hcom : commits.contains y' = false) (ho : ∀ h, (x.1.led h).barrier false < oo h) :
    (∃ k fp op, X.H.ev e = .own u (u, W.base u j + it.o) k (.acc ⟨fp, op⟩) ∧ Plainly st op) ∧ W.Turn (X.H.BasePath e) e u y (v + R * (i / 24)) y' (v' + R' * (i / 24)) ∧
      ((∀ h, (x.1.led h).has .proxy x.1.fence = true ∧ (x.1.led h).barrier false < x.1.fence ∧ x.1.fence < oo h) → W.Reaches (X.Since (Fenced X e u)) u y' (v' + R' * (i / 24))) := by
  subst hp
  obtain ⟨k, fp, op, he, ho2⟩ := U.own hn hb hm
  have tc : X.H.tcgen05 e = false := by rcases ho2 with ⟨-, v, rfl⟩ | ⟨-, v, rfl⟩ <;> simp [tcgen05, he]
  obtain ⟨-, -, -, e1⟩ := W.epoch U.tag hj ht h16 r1
  simp only [Bool.cond_true] at e1
  have hx := W.turn_of U.tag hj ht h16
  obtain ⟨ue, m, hel, hw, htu, hju, x', hx', e', F⟩ := W.hands U.tag hj ht (by omega) h16 U.item U.bare (sm_still (W.tag_ok u U.tag) U.item U.place hn) he (.inl tc) (op := fun h => (x.1.led h).barrier false) (fun h => by
    dsimp only
    rw [turnTag_led (el := (W.who u).el) (h := (W.who u).half) h3, ← hx]; exact meeting_at hM h hlt)
  have r2 := r2 (W.who ue).half
  rw [← hw, ← htu, ← hel] at r2
  obtain ⟨g1, g2, g3, e2⟩ := W.epoch hx' hju (by rw [htu]; exact ht) (by rw [hw]; exact h16) r2
  simp only [Bool.cond_false] at e2 g1 g2
  have ho := ho (W.who ue).half
  have hx2 : x'.1 = x.1.led (W.who ue).half := by rw [e', turnTag_led (el := (W.who u).el) (h := (W.who u).half) h3, ← hx]
  have hus : u.1 = ue.1 := m.launch
  have huc : u.2.1.val = ue.2.1.val := m.cta
  refine ⟨⟨k, fp, op, he, ho2⟩, ⟨gets_own he tc (o := W.base u j + oi) (by omega) e1.ge, ?_⟩, fun hf => ?_⟩
  · have F' : X.Flow (X.Since (X.H.BasePath e)) ue (W.base ue j + oo (W.who ue).half) := fun s i' k' z' a b c => ⟨s, F a (by omega) c, .inl rfl⟩
    exact ((e2 ▸ F'.reaches B (Run.since_lasts _) g1 hcom (g3 rfl)) : W.Reaches _ ue _ _).into hus huc
  · obtain ⟨f1, f2, f3⟩ := hf (W.who ue).half
    rw [← hx2] at f1
    have F' : X.Flow (X.Since (Fenced X e u)) ue (W.base ue j + oo (W.who ue).half) := fun s i' k' z' a b c => by
      obtain ⟨f, hf, hP⟩ := proxied hx' f1 F (by omega) a (by omega)
      exact ⟨f, ⟨hP, ue, _, _, hus.symm, huc.symm, hf⟩, .inr (Run.path hf a (.inl (by omega)) (.inl (by simp [tcgen05, hf])) c)⟩
    exact ((e2 ▸ F'.reaches B (Run.since_lasts _) g1 hcom (g3 rfl)) : W.Reaches _ ue _ _).into hus huc
end
end Ways
end Lachesis.MegaMhc
