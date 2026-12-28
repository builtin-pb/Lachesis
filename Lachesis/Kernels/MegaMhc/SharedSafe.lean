import Kernels.MegaMhc.SharedRanks
import Kernels.MegaMhc.Begin

/-! # No race in the shared array

A byte of the slots has a round (`roundOf`), and each of its uses a rank there (`Taken`): a copy into it, a unit's reading, or a lane's own access. Two uses of different ranks are ordered by the ranks (`Taken.order`); two of one rank, one of which writes, are one copy's or one lane's (`Taken.same`). So nothing races at the byte (`Ways.shared_safe`). -/

namespace Lachesis.MegaMhc
open Front Flow Exec

/-- The round of the slot that byte `o` is of. -/
def roundOf (o : Nat) : List Nat :=
  if o < 131072 then resC (o / 32768) else if o < 163840 then resC ((o - 131072) / 8192) else if o < 212992 then fnC ((o - 163840) / 24576)
  else if o < 217088 then coefC ((o - 212992) % 2048 / 1024) else if o < 225280 then coefC ((o - 217088) / 4096) else sumC

/-- Where the copy of rank `r` into the byte is: its leg, its warp and its place. -/
def copyAt (o r : Nat) : Nat × Nat × Place :=
  if o < 131072 then (7 + r / 3, 0, .fill .residual (32768 * (o / 32768)) (226304 + 8 * (o / 32768)) (.big (o / 32768) true))
  else if o < 163840 then let k := (o - 131072) / 8192; (7 + r / 3, 0, .fill .x (131072 + 8192 * k) (226304 + 8 * k) (.big k false))
  else if o < 212992 then let b := (o - 163840) / 24576; let h := (o - 163840) % 24576 / 12288; (7 + r / 4, 1, .fill .fn (163840 + 24576 * b + 12288 * h) (226400 + 8 * b) (.wt (2 * (r / 2 % 2) + b) h))
  else let b : Buf := if o < 215040 then .pre else if o < 217088 then .post else .comb
    let z := (o - b.slots) / b.box
    (6 + r + z, 3, .fill b (b.slots + b.box * z) (226528 + 8 * z) (if r + z = 0 then .first else .next))

theorem resC_ne {k b : Nat} : resC k ≠ fnC b := fun h => by have := congrArg List.length h; simp at this

theorem copy_fill (o r : Nat) : ∃ b o' q a, (copyAt o r).2.2 = .fill b o' q a := by
  unfold copyAt; (repeat' split) <;> exact ⟨_, _, _, _, rfl⟩

/-- The lane, by its warp and number, that reads and writes the byte of a row, or writes that of a sum. -/
def laneFor (o : Nat) : Nat × Nat :=
  if o < 163840 then let R := o % 8192 / 128 % 64; let l := R % 8; (4 + 4 * ((o % 128 / 16 ^^^ l) % 2) + R / 16, 4 * l + o % 16 / 4)
  else let R := (o - 225280) % 256 / 4; (4 + 4 * ((o - 225280) / 256 % 2) + R / 16, 4 * (R % 8))

namespace Ways
variable {S : Launches} {X : Run S} {W : Ways X}

/-- **What a use of the byte is to its slot**, of rank `r`. -/
inductive Taken (W : Ways X) (κ : Fin S.launches.length) (c o : Nat) (e : X.E) (u : Threads S) (r : Nat) : Prop
  | copy {j : Nat} {x : Tag × Spot} {it : Item} {p : Place} (U : W.Use e u j x it p true) (F : W.Filling e u (W.base u j + it.o)) (el : (W.who u).el = true) (key : (j + (W.who u).skip, (W.who u).w, p) = copyAt o r)
      (A : X.Async κ c e) (R : W.Rank (X.Ends e) e u (roundOf o) r) (ho : o < 225280) (stage : r % (roundOf o).length = 0)
      (more : ∀ b < 2, roundOf o = fnC b → ∀ {P : X.E → Prop}, X.Lasts P → ∀ {m : Nat}, m < r / 2 → W.Reaches P u (fnF b) m → P e)
  | unit (nw : ¬X.H.Writes e) (A : X.Async κ c e) (R : W.Rank (X.Ends e) e u (roundOf o) r) (ho : o < 212992) (bulk : o < 163840 → X.H.IsBulk e) (stage : (r + 1) % (roundOf o).length = 0)
  | own {n k : Nat} {b : Access Loc Empty .thread} (h : X.H.ev e = .own u (u, n) k (.acc b)) (one : X.H.Writes e → ∀ {e' k' b'}, X.H.ev e' = .own u (u, n) k' (.acc b') → e = e') (tc : X.H.tcgen05 e = false) (I : X.Inside κ c e) (g : X.H.proxy e = .generic)
      (R : W.Rank (X.H.BasePath e) e u (roundOf o) r) (F : o < 225280 → W.Rank (Fenced X e u) e u (roundOf o) r) (ho : o < 163840 ∨ 212992 ≤ o) (lane : o < 163840 ∨ X.H.Writes e → 212992 ≤ o ∧ o < 225280 ∨ ((W.who u).w, (W.who u).l) = laneFor o)
      (stage : if o < 163840 then r % 3 = 1 else if o < 225280 then r % 2 = 1 ∧ ¬X.H.Writes e else (X.H.Writes e ↔ r % 2 = 0))

theorem round_spun {o : Nat} (ho : o < 226304) (h : o < 163840 ∨ 212992 ≤ o) : spun (roundOf o) = true := by
  obtain ⟨h1, h2, h3⟩ := spun_ok
  unfold roundOf
  split; · exact h1 _ (by omega)
  split; · exact h1 _ (by omega)
  split; · omega
  split; · exact h2 _ (by omega)
  split; · exact h2 _ (by omega)
  exact h3

section
variable {κ : Fin S.launches.length} {c o : Nat} {a b : X.E} {u u' : Threads S} {r r' : Nat}

theorem own_ends {e f : X.E} {u : Threads S} {i k : Nat} {b : Access Loc Empty .thread} (h : X.H.ev f = .own u (u, i) k (.acc b)) : ¬X.H.CompletedBy e f := by
  rintro ⟨-, ⟨⟨i, -, h1⟩, -⟩ | ⟨j, c, -, h1⟩⟩
  · simp [issueOf, h] at h1
  · simp [TrackedByArm, h] at h1

/-- What the ranks order, causality does: `a` before `b`. -/
theorem Taken.cause (ha : W.Taken κ c o a u r) (hb : W.Taken κ c o b u' r') (h1 : u.1 = κ ∧ u.2.1.val = c) (ho : o < 226304) (hne : a ≠ b)
    (key : ∀ {Q Q' : X.E → Prop}, W.Rank Q a u (roundOf o) r → W.Rank Q' b u' (roundOf o) r' → X.Since Q b) : X.H.Cause a b := by
  have go : ∀ {Q' : X.E → Prop}, W.Rank Q' b u' (roundOf o) r' → (X.Async κ c a ∧ W.Rank (X.Ends a) a u (roundOf o) r ∧ (o < 163840 ∨ 212992 ≤ o → X.H.IsBulk a)) → ((X.Async κ c b) ∨ (o < 163840 ∨ 212992 ≤ o) ∧ X.Inside κ c b ∧ X.H.proxy b = .generic ∧ ∃ n k z, X.H.ev b = .own u' (u', n) k (.acc z)) → X.H.Cause a b := by
    rintro Q' Rb ⟨A, R, B⟩ hb
    obtain ⟨f, hf, h⟩ := key R Rb
    rcases hb with Ab | ⟨h2, I, g, n, k, z, hb⟩
    · exact A.cause Ab hf h hne
    · rcases h with rfl | h
      · exact (own_ends hb hf.1).elim
      · exact A.then_own I g (B h2) hf h hne
  have bulk : ∀ {e : X.E} {u : Threads S} {n : Nat}, W.Filling e u n → X.H.IsBulk e := by
    rintro e u n ⟨i0, b', h1, h2, -⟩; exact ⟨i0, by simp [issueOf, h1], by simp [asyncOp, h2]; rfl⟩
  cases hb with
  | copy U F el key' A R ho' st more =>
    cases ha with
    | copy U' F' el' key'' A' R' => exact go R ⟨A', R', fun _ => bulk F'⟩ (.inl A)
    | unit nw A' R' h1 B => exact go R ⟨A', R', fun h => B (by omega)⟩ (.inl A)
    | own h one tc I g R' F' =>
      obtain ⟨f, hf, h⟩ := key (F' ho') R
      rcases h with rfl | h
      · obtain ⟨i0, b', h3, -⟩ := F; obtain ⟨-, v, r, k, -, -, h4⟩ := hf; rw [h3] at h4; cases h4
      · exact A.after_own I g hf h1.1 h1.2 h hne
  | unit nw A R ho' B st =>
    cases ha with
    | copy U' F' el' key'' A' R' => exact go R ⟨A', R', fun _ => bulk F'⟩ (.inl A)
    | unit nw A' R' h1 B => exact go R ⟨A', R', fun h => B (by omega)⟩ (.inl A)
    | own h one tc I g R' F' =>
      obtain ⟨f, hf, h⟩ := key (F' (by omega)) R
      rcases h with rfl | h
      · obtain ⟨-, v, r, k, -, -, h4⟩ := hf
        have := A.proxy; rw [proxy_own h4 (by simp)] at this; cases this
      · exact A.after_own I g hf h1.1 h1.2 h hne
  | own h one tc I g R F ho' ln st =>
    cases ha with
    | copy U' F' el' key'' A' R' => exact go R ⟨A', R', fun _ => bulk F'⟩ (.inr ⟨ho', I, g, _, _, _, h⟩)
    | unit nw A' R' h1 B => exact go R ⟨A', R', fun h => B (by omega)⟩ (.inr ⟨ho', I, g, _, _, _, h⟩)
    | own h' one' tc' I' g' R' F' =>
      obtain ⟨f, hf, h⟩ := key R' R
      exact BaseCause.cause (h.elim (fun h => h ▸ hf.reach) fun h => Exec.BasePath.reach (Relation.TransGen.trans hf h)) hne g' g (I'.addr.trans I.addr.symm)

set_option maxRecDepth 4000 in
/-- **The lower rank is first.** -/
theorem Taken.lt (B : W.Begun) (ha : W.Taken κ c o a u r) (hb : W.Taken κ c o b u' r') (h1 : u.1 = κ ∧ u.2.1.val = c) (h2 : u'.1 = κ ∧ u'.2.1.val = c) (ho : o < 226304) (hne : a ≠ b) (hw : X.H.Writes a ∨ X.H.Writes b) (h : r < r') : X.H.Cause a b := by
  by_cases hs : o < 163840 ∨ 212992 ≤ o
  · exact ha.cause hb h1 ho hne fun R R' => R.before B R' (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm) (round_spun ho hs) h
  have hC : roundOf o = fnC ((o - 163840) / 24576) := by unfold roundOf; simp only [show ¬o < 131072 by omega, show ¬o < 163840 by omega, show o < 212992 by omega, ite_true, ite_false]
  have far : (r' - r) % 2 = 1 → X.H.Cause a b := fun hd => ha.cause hb h1 ho hne fun R R' => by
    rw [hC] at R R'; exact R.across R' (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm) h hd
  have l2 : (roundOf o).length = 2 := by rw [hC]; rfl
  cases ha with
  | own _ _ _ _ _ _ _ ho' => exact (hs ho').elim
  | unit nw _ _ _ _ st =>
    cases hb with
    | own _ _ _ _ _ _ _ ho' => exact (hs ho').elim
    | unit nw' => exact (hw.elim nw nw').elim
    | copy _ _ _ _ _ _ _ st' => rw [l2] at st st'; exact far (by omega)
  | copy U F el key A R ho1 st more =>
    cases hb with
    | own _ _ _ _ _ _ _ ho' => exact (hs ho').elim
    | unit _ _ _ _ _ st' => rw [l2] at st st'; exact far (by omega)
    | copy U' F' el' key' A' R' ho2 st' more' =>
      refine Taken.cause (.copy U F el key A R ho1 st more) (.copy U' F' el' key' A' R' ho2 st' more') h1 ho hne fun {Q Q'} R1 _ => ?_
      have := R1.gives
      unfold Stage at this
      rw [l2] at st st'
      rw [l2, hC, show (r + 1) % 2 = 1 by omega] at this
      simp only [fnC, List.getD_cons_succ, List.getD_cons_zero, Nat.add_sub_cancel] at this
      exact more' _ (by omega) hC (Run.since_lasts Q) (m := r / 2) (by omega) (this.into (h2.1.trans h1.1.symm) (h2.2.trans h1.2.symm))

theorem who_one {u u' : Threads S} (h1 : u.1 = u'.1) (h2 : u.2.1.val = u'.2.1.val) (hw : (W.who u).w = (W.who u').w) (hl : (W.who u).l = (W.who u').l) : u = u' := by
  obtain ⟨κ, b, t⟩ := u; obtain ⟨κ', b', t'⟩ := u'
  cases h1
  obtain rfl := Fin.ext h2
  rw [W.isW, W.isW] at hw; rw [W.isL, W.isL] at hl
  simp only at hw hl
  obtain rfl : t = t' := Fin.ext (by omega)
  rfl

/-- Where a copy into the array goes. -/
def _root_.Lachesis.MegaMhc.Place.goal : Place → Option Nat
  | .fill _ o _ (.wt k _) => some (8 * o + k)
  | .fill _ o _ _ => some (8 * o)
  | _ => none
set_option maxRecDepth 100000 in
private theorem fill_one_all : (Tag.all.all fun t => let l := t.log.items.filterMap fun it => (it.place.bind Place.goal).map (it.o, ·); l.all fun a => l.all fun b => Nat.beq a.1 b.1 || !Nat.beq a.2 b.2) = true := by decide +kernel
theorem fill_one {t : Tag} (h : t.ok = true) {it it' : Item} (hi : it ∈ t.log.items) (hi' : it' ∈ t.log.items) {b : Buf} {o q : Nat} {a : Box} (hp : it.place = some (.fill b o q a)) (hp' : it'.place = some (.fill b o q a)) : it.o = it'.o := by
  have H := List.all_eq_true.1 fill_one_all t (Tag.mem_all t h)
  obtain ⟨n, hn⟩ : ∃ n, (Place.fill b o q a).goal = some n := by cases a <;> exact ⟨_, rfl⟩
  have m : ∀ {it : Item}, it ∈ t.log.items → it.place = some (.fill b o q a) → (it.o, n) ∈ t.log.items.filterMap fun it => (it.place.bind Place.goal).map (it.o, ·) := fun {it} hi hp => List.mem_filterMap.2 ⟨it, hi, by rw [hp, Option.bind_some, hn]; rfl⟩
  have := List.all_eq_true.1 (List.all_eq_true.1 H _ (m hi hp)) _ (m hi' hp')
  simpa using this

/-- **At one rank, where one writes**, the uses are one copy's or one lane's. -/
theorem Taken.same (ha : W.Taken κ c o a u r) (hb : W.Taken κ c o b u' r) (h1 : u.1 = κ ∧ u.2.1.val = c) (h2 : u'.1 = κ ∧ u'.2.1.val = c) (ho : o < 226304) (hne : a ≠ b) (hw : X.H.Writes a) : (X.H.SameUnit a b ∧ X.H.operand? b = none) ∨ X.H.Cause a b ∨ X.H.Cause b a := by
  have len : (roundOf o).length = if o < 163840 then 3 else 2 := by unfold roundOf; (repeat' split) <;> first | rfl | omega
  cases ha with
  | unit nw => exact (nw hw).elim
  | copy U F el key A R ho' st more =>
    cases hb with
    | unit _ _ _ ho2 _ st' => rw [len] at st st'; by_cases h3 : o < 163840 <;> simp only [h3, ite_true, ite_false] at st st' <;> omega
    | own _ _ _ _ _ _ _ _ _ st' => rw [len] at st; by_cases h3 : o < 163840 <;> simp only [h3, ho', ite_true, ite_false] at st st' <;> omega
    | copy U' F' el' key' =>
      left
      have hk := key.trans key'.symm
      simp only [Prod.mk.injEq] at hk
      obtain ⟨k1, k2, k3⟩ := hk
      obtain rfl := W.maker_one (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm) k2 el el'
      obtain rfl := Nat.add_right_cancel k1
      obtain rfl := Option.some.inj (U.tag.symm.trans U'.tag)
      subst k3
      obtain ⟨i0, b1, f1, f2, -⟩ := F
      obtain ⟨i0', b1', f1', f2', -, f3, -⟩ := F'
      obtain ⟨b2, o2, q2, a2, hp⟩ := copy_fill o r
      rw [← key] at hp
      dsimp only at hp
      subst hp
      rw [← fill_one (W.tag_ok u U.tag) U.item U'.item U.place U'.place] at f2'
      obtain ⟨_, hr, _, _, rfl⟩ := U.record
      obtain ⟨rfl, -⟩ := Run.own_one _ hr (by simp only [tileRec]; rfl) f2 f2'
      exact ⟨⟨i0, by simp [issueOf, f1], by simp [issueOf, f1']⟩, by simp [operand?, acc?, f1', f3]⟩
  | own h one tc I g R F ho' ln st =>
    right
    cases hb with
    | copy _ _ _ _ _ _ ho2 st' => rw [len] at st'; by_cases h3 : o < 163840 <;> simp only [h3, ho2, ite_true, ite_false] at st st' <;> omega
    | unit _ _ _ ho2 _ st' => rw [len] at st'; by_cases h3 : o < 163840 <;> simp only [h3, ite_true, ite_false] at st st' <;> omega
    | own h' one' tc' I' g' R' F' ho2 ln' st' =>
      have hww : o < 163840 ∨ X.H.Writes b := by
        by_cases h3 : o < 163840
        · exact .inl h3
        · rw [ite_eq_right h3] at st st'
          split at st
          · exact (st.2 hw).elim
          · next h4 => rw [ite_eq_right h4] at st'; exact .inr (st'.2 (st.1 hw))
      have h4 : ¬(212992 ≤ o ∧ o < 225280) := fun h4 => by rw [ite_eq_right (by omega), ite_eq_left h4.2] at st; exact st.2 hw
      have e1 := ((ln (.inr hw)).resolve_left h4).trans ((ln' hww).resolve_left h4).symm
      rw [Prod.mk.injEq] at e1
      obtain rfl := who_one (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm) e1.1 e1.2
      rename_i n k _ n' k' _
      rcases Nat.lt_trichotomy n n' with h5 | rfl | h5
      · exact .inl (BaseCause.cause (Exec.BasePath.reach (Run.path h h' (.inl h5) (.inl tc) (.inl tc'))) hne g g' (I.addr.trans I'.addr.symm))
      · exact (hne (one hw h')).elim
      · exact .inr (BaseCause.cause (Exec.BasePath.reach (Run.path h' h (.inl h5) (.inl tc') (.inl tc))) hne.symm g' g (I'.addr.trans I.addr.symm))

/-! ## Which use has which rank -/

/-- **The rank of a use** at place `p` of the leg `t`, the `i`-th of its thread. -/
def rankOf (i : Nat) (t : Tag) (p : Place) : Nat := match t, p with
  | .res .., _ => 3 * (i - 7)
  | .fn _, .fill _ _ _ (.wt k _) => 2 * (2 * (i - 7) + k / 2)
  | .coef .., .fill .. => 2 * ((i - 6) / 2)
  | .coef .., .save .. => 3 * (i - 7) + 2
  | .coef .., _ | .drain .., _ => 2 * (i - 7) + 1
  | .mulK _ _ k, _ => 2 * (2 * ((i - 7) / 6) + k / 2) + 1
  | .postP .., _ => 2 * ((i - 7) / 6 / 2) + 1
  | .postK .., _ => 3 * ((i - 7) / 6) + 1
  | .postE .., _ => 2 * ((i - 7) / 6)
  | _, _ => 0

theorem put_in {b : Buf} {o v : Nat} (hv : v < b.box) : o ≤ put b o v ∧ put b o v < o + b.box := by
  obtain ⟨w, h1, h2⟩ := put_near (b := b) (o := o) (u := v)
  rw [h2]
  have h3 : b.box % 128 = 0 := by cases b <;> rfl
  omega

theorem Taken.of_fill {j : Nat} {x : Tag × Spot} {it : Item} {b : Buf} {o' q : Nat} {y : Box} (U : W.Use a u j x it (.fill b o' q y) true) (F : W.Filling a u (W.base u j + it.o)) {ρ : Valuation} {c0 w L d B0 : Nat} (hl : X.H.In a (sm ⟨S, u.1⟩ c0 o))
    (hits : ∀ l, X.H.In a l → ∃ l', (sid S).byte l' = l ∧ (Place.fill b o' q y).Hits ⟨S, u.1⟩ ρ c0 w L d B0 true l') (el : (W.who u).el = true) (key : (j + (W.who u).skip, (W.who u).w, Place.fill b o' q y) = copyAt o r)
    (R : W.Rank (X.H.CompletedBy a) a u (roundOf o) r) (ho : o < 225280) (stage : r % (roundOf o).length = 0)
    (more : ∀ b < 2, roundOf o = fnC b → ∀ {P : X.E → Prop}, X.Lasts P → ∀ {m : Nat}, m < r / 2 → W.Reaches P u (fnF b) m → P a) : W.Taken u.1 c0 o a u r := by
  obtain ⟨i0, b', h1, h2, h3, h4, h5⟩ := id F
  have A : X.Async u.1 c0 a := X.async_of h1 h3 (by simp [asyncOp, h2]) (a := .bulkMb) rfl (by rw [h4]; nofun) ⟨_, hl⟩ fun l hl => by
    obtain ⟨l', rfl, ⟨-, ⟨u', -, rfl⟩ | ⟨v, -, rfl⟩⟩ | ⟨h, -⟩⟩ := hits l hl
    · exact ⟨_, byte_sm (k := ⟨S, u.1⟩) ..⟩
    · exact ⟨_, byte_sm (k := ⟨S, u.1⟩) ..⟩
    · cases h
  exact .copy U F el key A (R.map fun f hf => A.ends (i0 := i0) (o := .bulkMb) (by simp [issueOf, h1]) (by simp [asyncOp, h2]) (by simp) hf) ho stage more

theorem Taken.of_own {j : Nat} {x : Tag × Spot} {it : Item} {st : Bool} {n o' : Nat} {ρ' : Rel} {wr : Bool} (U : W.Use a u j x it (.sm st n o' ρ') wr) (hn : n ≠ 8) (hb : o' ≠ 226588) (F : ∃ k fp op, X.H.ev a = .own u (u, W.base u j + it.o) k (.acc ⟨fp, op⟩) ∧ Plainly st op) {ρ : Valuation} {c0 w L d B0 : Nat} (hl : X.H.In a (sm ⟨S, u.1⟩ c0 o))
    (hits : ∀ l, X.H.In a l → ∃ l', (sid S).byte l' = l ∧ (Place.sm st n o' ρ').Hits ⟨S, u.1⟩ ρ c0 w L d B0 wr l') (R : W.Rank (X.H.BasePath a) a u (roundOf o) r) (F' : o < 225280 → W.Rank (Fenced X a u) a u (roundOf o) r) (ho : o < 163840 ∨ 212992 ≤ o)
    (lane : o < 163840 ∨ st = true → 212992 ≤ o ∧ o < 225280 ∨ ((W.who u).w, (W.who u).l) = laneFor o) (stage : if o < 163840 then r % 3 = 1 else if o < 225280 then r % 2 = 1 ∧ st = false else (st = true ↔ r % 2 = 0)) : W.Taken u.1 c0 o a u r := by
  obtain ⟨k, fp, op, h, P⟩ := F
  have hw : X.H.Writes a ↔ st = true := by rcases P with ⟨rfl, v, rfl⟩ | ⟨rfl, v, rfl⟩ <;> simp [Exec.Writes, Exec.acc?, h, Op.writes]
  refine .own h (fun hw' => ?_) (by rcases P with ⟨-, v, rfl⟩ | ⟨-, v, rfl⟩ <;> simp [tcgen05, h]) (X.inside_of (by rintro ⟨_, _, h'⟩; rw [h] at h'; cases h') ⟨_, hl⟩ fun l hl => ?_) (by rcases P with ⟨-, v, rfl⟩ | ⟨-, v, rfl⟩ <;> exact proxy_own h (by simp)) R F' ho (by rw [hw]; exact lane) (by rw [hw]; simpa using stage)
  · obtain rfl := hw.1 hw'
    exact fun h' => U.own_one hn hb h h'
  · obtain ⟨l', rfl, -, q, -, rfl⟩ := hits l hl
    exact ⟨_, byte_sm (k := ⟨S, u.1⟩) ..⟩

theorem xor_lt8 {a b : Nat} (ha : a < 8) (hb : b < 8) : a ^^^ b < 8 := Nat.xor_lt_two_pow (n := 3) ha hb

theorem row_split {w l h r a v o : Nat} (hl : l < 32) (hh : h < 2) (ha : a < 8) (hv : v < 4) (e : o = 8192 * r + 1024 * h + (128 * (16 * (w % 4) + l / 4) + 16 * (l / 4 ^^^ a) + 4 * (l % 4)) + v) :
    o % 8192 / 128 % 64 % 8 = l / 4 ∧ o % 8192 / 128 % 64 / 16 = w % 4 ∧ (o % 128 / 16 ^^^ l / 4) = a ∧ o % 16 / 4 = l % 4 ∧ o / 8192 = r := by
  have hx := xor_lt8 (a := l / 4) (b := a) (by omega) ha
  have key : ∀ {R X y : Nat}, R < 64 → X < 8 → y < 4 → o = 8192 * r + 128 * R + 16 * X + 4 * y + v → o % 8192 / 128 % 64 = R ∧ o % 128 / 16 = X ∧ o % 16 / 4 = y ∧ o / 8192 = r := by
    intro R X y h1 h2 h3 e; clear hx; omega
  obtain ⟨h1, h2, h3, h4⟩ := key (R := 8 * h + 16 * (w % 4) + l / 4) (by omega) hx (Nat.mod_lt l (by decide)) (by rw [e]; ring)
  rw [h1, h2, Nat.xor_comm, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  exact ⟨by omega, by omega, rfl, h3, h4⟩

theorem round_sum {o : Nat} (h : 225280 ≤ o) : roundOf o = sumC := by
  unfold roundOf; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The bytes of a coefficient's slot `z`. -/
theorem coef_round {b : Buf} {z o : Nat} (hb : b = .pre ∨ b = .post ∨ b = .comb) (hz : z < 2) (h1 : b.slots + b.box * z ≤ o) (h2 : o < b.slots + b.box * z + b.box) :
    212992 ≤ o ∧ o < 225280 ∧ roundOf o = coefC z ∧ ∀ r, copyAt o r = (6 + r + z, 3, .fill b (b.slots + b.box * z) (226528 + 8 * z) (if r + z = 0 then .first else .next)) := by
  rcases hb with rfl | rfl | rfl <;> simp only [Buf.slots, Buf.box] at h1 h2 <;> refine ⟨by omega, by omega, ?_, fun r => ?_⟩
  · unfold roundOf; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show (o - 212992) % 2048 / 1024 = z by omega]
  · unfold copyAt; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    dsimp only; rw [ite_eq_left (show o < 215040 by omega), show (o - Buf.pre.slots) / Buf.pre.box = z by change (o - 212992) / 1024 = z; omega]
  · unfold roundOf; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show (o - 212992) % 2048 / 1024 = z by omega]
  · unfold copyAt; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    dsimp only; rw [ite_eq_right (show ¬o < 215040 by omega), ite_eq_left (show o < 217088 by omega), show (o - Buf.post.slots) / Buf.post.box = z by change (o - 215040) / 1024 = z; omega]
  · unfold roundOf; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show (o - 217088) / 4096 = z by omega]
  · unfold copyAt; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    dsimp only; rw [ite_eq_right (show ¬o < 215040 by omega), ite_eq_right (show ¬o < 217088 by omega), show (o - Buf.comb.slots) / Buf.comb.box = z by change (o - 217088) / 4096 = z; omega]

theorem Taken.of_save (B : W.Begun) {j : Nat} {x : Tag × Spot} {it : Item} {b : Buf} {o' : Nat} (hm : X.H.IsMemOp a) {last three : Bool} {q k : Nat} (U : W.Use a u j x it (.save b o' (.big k three)) false) (ht : x.1 = .coef true last q) (hk : k < 4) {ρ : Valuation} {w L d B0 : Nat} (hl : X.H.In a (sm ⟨S, u.1⟩ u.2.1 o))
    (hits : ∀ l, X.H.In a l → ∃ l', (sid S).byte l' = l ∧ (Place.save b o' (.big k three)).Hits ⟨S, u.1⟩ ρ u.2.1 w L d B0 false l') (er : roundOf o = resC k) (ho : o < 163840) : W.Taken u.1 u.2.1 o a u (rankOf (j + (W.who u).skip) x.1 (.save b o' (.big k three))) := by
  obtain ⟨-, s, hj, R⟩ := U.coef_save B hm ht hk rfl hl
  obtain ⟨i0, b', h1, h2, D⟩ := U.unit rfl hm hl (np_sm X rfl)
  have nw : ¬X.H.Writes a := fun h => Bool.false_ne_true (U.writes.2 h)
  have A : X.Async u.1 u.2.1 a := X.async_of h1 (by rcases D with ⟨s, h⟩ | ⟨s, h⟩ <;> rw [h] <;> rfl) (by simp [asyncOp, h2]) (a := .bulkGroup) rfl (by rcases D with ⟨s, h⟩ | ⟨s, h⟩ <;> rw [h] <;> simp [Op.operand?]) ⟨_, hl⟩ fun l hl => by
    obtain ⟨l', rfl, u', -, g, -, ⟨-, rfl⟩ | ⟨h, -⟩⟩ := hits l hl
    · exact ⟨_, byte_sm (k := ⟨S, u.1⟩) ..⟩
    · cases h
  rw [ht, hj, show rankOf (7 + s) (.coef true last q) (.save b o' (.big k three)) = 3 * s + 2 by simp only [rankOf]; omega]
  exact .unit nw A (er ▸ R) (by omega) (fun _ => ⟨i0, by simp [issueOf, h1], by simp [asyncOp, h2]; rfl⟩) (by rw [er]; change (3 * s + 2 + 1) % 3 = 0; omega)

theorem Taken.of_mul (B : W.Begun) {j : Nat} {x : Tag × Spot} {it : Item} (hm : X.H.IsMemOp a) {q k n o' y : Nat} {acc : Bool} (U : W.Use a u j x it (.mma q n o' y acc) false) (ht : x.1 = .mulK true q k) (hl : X.H.In a (sm ⟨S, u.1⟩ u.2.1 o)) (er : roundOf o = fnC (k % 2)) (ho : o < 212992) (ho1 : 163840 ≤ o) : W.Taken u.1 u.2.1 o a u (rankOf (j + (W.who u).skip) x.1 (.mma q n o' y acc)) := by
  obtain ⟨i0, b, h1, h2, D⟩ := U.unit rfl hm hl (np_sm X rfl)
  have nw : ¬X.H.Writes a := fun h => Bool.false_ne_true (U.writes.2 h)
  have cells : ∀ {o1 n1 : Nat}, b.fp = rowsOf ⟨S, u.1⟩ u.2.1 0 o1 n1 → False := fun h => by
    unfold Exec.In at hl
    rw [Exec.fp_unit h1, h] at hl
    obtain ⟨l', hl, e⟩ := List.mem_map.1 hl
    simp only [rowsOf, List.mem_map] at hl
    obtain ⟨_, -, rfl⟩ := hl
    rw [Launches.byte_own (by rintro _ _ ⟨⟩)] at e
    simp [sm] at e
  obtain ⟨hfp, v, hop⟩ : (∀ l ∈ b.fp, ∃ o, l = sm ⟨S, u.1⟩ u.2.1 o) ∧ ∃ v, b.op = .read .weak (.feed .src) v := by
    rcases D with ⟨h, -⟩ | h | ⟨-, h, -⟩ | ⟨h, -⟩
    exacts [(cells h).elim, h, (cells h).elim, (cells h).elim]
  have A : X.Async u.1 u.2.1 a := X.async_of h1 (by rw [hop]; rfl) (by simp [asyncOp, h2]; rfl) rfl (by rw [hop]; simp [Op.operand?]) ⟨_, hl⟩ fun l hl => by
    unfold Exec.In at hl
    rw [Exec.fp_unit h1] at hl
    obtain ⟨l', hl2, rfl⟩ := List.mem_map.1 hl
    obtain ⟨o1, rfl⟩ := hfp l' hl2
    exact ⟨_, byte_sm (k := ⟨S, u.1⟩) ..⟩
  obtain ⟨s, hj, hs, hk, hq, hw, hel, T⟩ := U.product B ht rfl h1 h2 (by rw [hop]; rfl)
  have hn := within_at (W.tag_ok u U.tag) U.item U.place
  have hL := lined_at (W.tag_ok u U.tag)
  rw [ht] at hn hL
  simp only [within, lined, List.any_eq_true, List.mem_range, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hn hL
  obtain ⟨r, hr, ⟨-, h3⟩, h4⟩ := hn
  have h5 : 13 ≤ mIn r ∧ mOut r ≤ 746 := by clear h3 h4; revert r; decide
  have E := fun (h l : Bool) => ep_mul (h := h) (l := l) (c := (6 * s + 1 + k) % 24) (by omega) (by omega)
  dsimp only at E
  rw [show (6 * s + 1 + k) % 24 % 6 - 1 = k by omega, show (6 * s + 1 + k) % 24 / 6 = s % 4 by omega] at E
  have T := T (by rw [ht]; exact hL.1) (by omega) (by omega) (by have := Nat.mod_lt k (show 0 < 2 by decide); generalize k % 2 = z at this ⊢; revert z; decide) (fun h l => (E h l).1) (fun h l => (E h l).2.1)
  rw [ht, hj, show rankOf (7 + (6 * s + 1 + k)) (.mulK true q k) (.mma q n o' y acc) = 2 * (2 * s + k / 2) + 1 by simp only [rankOf]; omega]
  refine .unit nw A (er ▸ (T.rank (fun _ => ⟨?_, ?_⟩) ?_ ?_).map fun f hf => A.ends (i0 := i0) (o := .mma ((W.who u).base + 128 + 24 * q) (64, 24) false) (by simp [issueOf, h1]) (by simp [asyncOp, h2]) (by simp) hf) ho (fun h => by omega) (by rw [er]; change (2 * (2 * s + k / 2) + 1 + 1) % 2 = 0; omega) <;> simp only [fnC, List.length_cons, List.length_nil, Nat.zero_add]
  · rw [show (2 * (2 * s + k / 2) + 1) % 2 = 1 by omega]; rfl
  · omega
  · rw [show (2 * (2 * s + k / 2) + 1 + 1) % 2 = 0 by omega]; rfl
  · omega

/-- **Every use of a byte of the slots has a rank there.** -/
theorem ranked (B : W.Begun) {e : X.E} (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) (hl : X.H.In e (sm ⟨S, κ⟩ c o)) (ho : o < 226304) :
    ∃ (t : Thread ⟨S, κ⟩) (j : Nat) (x : Tag × Spot) (it : Item) (p : Place) (wr : Bool), t.1.val = c ∧ W.Use e ⟨κ, t⟩ j x it p wr ∧ SharedUse (W.who ⟨κ, t⟩) x.1 p wr o ∧ W.Taken κ c o e ⟨κ, t⟩ (rankOf (j + (W.who ⟨κ, t⟩).skip) x.1 p) := by
  obtain ⟨t, j, x, it, p, wr, rfl, U, D, hits⟩ := W.shared_all hi hm hl
  refine ⟨t, j, x, it, p, wr, rfl, U, D, ?_⟩
  suffices H : ∃ r, rankOf (j + (W.who ⟨κ, t⟩).skip) x.1 p = r ∧ W.Taken κ t.1 o e ⟨κ, t⟩ r by obtain ⟨r, h1, h2⟩ := H; exact h1 ▸ h2
  have hW := (W.fits ⟨κ, t⟩).w
  have hL := (W.fits ⟨κ, t⟩).l
  cases D with
  | @residual q last k v ht hk hp hw hv ho' =>
    subst hp hw
    have := put_in (b := .residual) (o := 32768 * k) hv
    rw [← ho'] at this
    change _ ∧ o < _ + 32768 at this
    obtain ⟨F, s, hj, R⟩ := U.residual_fill B hm ht hk rfl hl ho
    have hw := U.who; unfold Who.At at hw; rw [ht] at hw
    have ek : o / 32768 = k := by omega
    have er : roundOf o = resC k := by unfold roundOf; rw [ite_eq_left (by omega), ek]
    exact ⟨3 * s, by rw [ht, hj]; simp only [rankOf]; omega, .of_fill U F hl hits hw.2.1 (by unfold copyAt; rw [ite_eq_left (by omega), ek, hj, hw.1, show 3 * s / 3 = s by omega]) (er ▸ R) (by omega) (by rw [er]; change 3 * s % 3 = 0; omega) fun b _ h => (resC_ne (er.symm.trans h)).elim⟩
  | @x q last k v ht hk hp hw hv ho' =>
    subst hp hw
    have := put_in (b := .x) (o := 131072 + 8192 * k) hv
    rw [← ho'] at this
    change _ ∧ o < _ + 8192 at this
    obtain ⟨F, s, hj, R⟩ := U.residual_fill B hm ht hk rfl hl ho
    have hw := U.who; unfold Who.At at hw; rw [ht] at hw
    have ek : (o - 131072) / 8192 = k := by omega
    have er : roundOf o = resC k := by unfold roundOf; rw [ite_eq_right (by omega), ite_eq_left (by omega), ek]
    exact ⟨3 * s, by rw [ht, hj]; simp only [rankOf]; omega, .of_fill U F hl hits hw.2.1 (by unfold copyAt; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; dsimp only; rw [ek, hj, hw.1, show 3 * s / 3 = s by omega]) (er ▸ R) (by omega) (by rw [er]; change 3 * s % 3 = 0; omega) fun b _ h => (resC_ne (er.symm.trans h)).elim⟩
  | @fn last k h v ht hk hp hw hv ho' =>
    subst hp hw
    have := put_in (b := .fn) (o := 163840 + 24576 * (k % 2) + 12288 * h) hv
    rw [← ho'] at this
    change _ ∧ o < _ + 12288 at this
    obtain ⟨F, s, hj, R, M⟩ := U.fn_fill B hm ht hk.1 rfl hl ho
    have hw := U.who; unfold Who.At at hw; rw [ht] at hw
    have ek : (o - 163840) / 24576 = k % 2 := by omega
    have eh : (o - 163840) % 24576 / 12288 = h := by omega
    have er : roundOf o = fnC (k % 2) := by unfold roundOf; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ek]
    refine ⟨2 * (2 * s + k / 2), by rw [ht, hj]; simp only [rankOf]; omega, .of_fill U F hl hits hw.2.1 ?_ (er ▸ R) (by omega) (by rw [er]; change 2 * (2 * s + k / 2) % 2 = 0; omega) fun b _ h P L m hm' R' => M L (m := m) (by omega) ?_⟩
    · unfold copyAt; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; dsimp only
      rw [ek, eh, hj, hw.1, show 2 * (2 * s + k / 2) / 4 = s by omega, show 2 * (2 * (2 * s + k / 2) / 2 % 2) + k % 2 = k by omega]
    · rw [er] at h
      have : fnE (k % 2) = fnE b := by injection h
      have : k % 2 = b := by change 227440 + 8 * (k % 2) = 227440 + 8 * b at this; omega
      rw [this]; exact R'
  | @coef b z v a ht hb hp hw hv ho' =>
    subst hp hw
    have hp := put_in (o := b.slots + b.box * z) hv
    rw [← ho'] at hp
    have hz : z < 2 := by rcases ht with ⟨-, rfl, -⟩ | ⟨q, last, -, rfl, -⟩ <;> omega
    obtain ⟨o1, o2, er, ec⟩ := coef_round hb hz hp.1 hp.2
    have nf : ∀ b < 2, roundOf o ≠ fnC b := fun b hb' h => by
      have h := (List.cons.inj (er.symm.trans h)).1
      change 227568 + 8 * z = 227440 + 8 * b at h; omega
    rcases ht with ⟨⟨i, ht⟩, rfl, rfl⟩ | ⟨q, last, ht, hzq, rfl⟩
    · obtain ⟨F, hj, hw, hel, R⟩ := U.coef_first B hm ht rfl hl ho
      exact ⟨0, by rw [ht]; rfl, .of_fill U F hl hits hel (by rw [ec, hj, hw]; rfl) (er ▸ R) o2 (Nat.zero_mod _) fun b hb' h => (nf b hb' h).elim⟩
    · obtain ⟨F, s, hj, hz', R⟩ := U.coef_fill B hm ht hzq rfl hl ho
      have hw := U.who; unfold Who.At at hw; rw [ht] at hw
      exact ⟨2 * ((s + 1) / 2), by rw [ht, hj]; simp only [rankOf]; omega, .of_fill U F hl hits hw.2.1.symm (by rw [ec, hj, hw.1, ite_eq_right (by omega), show 6 + 2 * ((s + 1) / 2) + z = 7 + s by omega]) (er ▸ R) o2 (by rw [er]; change 2 * ((s + 1) / 2) % 2 = 0; omega) fun b hb' h => (nf b hb' h).elim⟩
  | @newResidual q last k v ht hk hp hw hv ho' =>
    subst hp hw
    have := put_in (b := .newResidual) (o := 32768 * k) hv
    rw [← ho'] at this
    change _ ∧ o < _ + 32768 at this
    have T := Taken.of_save B hm U ht hk hl hits (by unfold roundOf; rw [ite_eq_left (by omega), show o / 32768 = k by omega]) (by omega)
    exact ⟨_, rfl, T⟩
  | @y q last k v ht hk hp hw hv ho' =>
    subst hp hw
    have := put_in (b := .y) (o := 131072 + 8192 * k) hv
    rw [← ho'] at this
    change _ ∧ o < _ + 8192 at this
    have T := Taken.of_save B hm U ht hk hl hits (by unfold roundOf; rw [ite_eq_right (by omega), ite_eq_left (by omega), show (o - 131072) / 8192 = k by omega]) (by omega)
    exact ⟨_, rfl, T⟩
  | @mul q k h i s m j' acc ht hk hp hw hm' ho' =>
    subst hp hw
    have := put_in (b := .fn) (o := 163840 + 24576 * (k % 2) + 12288 * h) (v := 32 * i + 3072 * s + 128 * m + j') (by change _ < 12288; omega)
    rw [← ho'] at this
    change _ ∧ o < _ + 12288 at this
    have T := Taken.of_mul B hm U ht hl (by unfold roundOf; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show (o - 163840) / 24576 = k % 2 by omega]) (by omega) (by omega)
    exact ⟨_, rfl, T⟩
  | @row g q k r h c' v el ht hk hp hv ho' =>
    subst hp
    have hw := U.who; unfold Who.At at hw; rw [ht] at hw
    obtain ⟨F, s, hj, R, R'⟩ := U.row_rank B hm ht rfl (by omega)
    simp only [Rel.at, laneRow] at ho'
    obtain ⟨e1, e2, e3, e4, e5⟩ := row_split (w := (W.who ⟨κ, t⟩).w) (r := 4 * k + r) (a := 2 * c' + g) hL hk.2.2.1 (by omega) hv (ho'.trans (by ring))
    have ek : o / 32768 = k := by omega
    have er : roundOf o = resC k := by unfold roundOf; rw [ite_eq_left (by omega), ek]
    refine ⟨3 * s + 1, by rw [ht, hj]; simp only [rankOf]; omega, .of_own U (by decide) (by omega) F hl hits (er ▸ R) (fun _ => er ▸ R') (by omega) (fun _ => .inr ?_) (by rw [ite_eq_left (by omega)]; omega)⟩
    obtain ⟨w1, w2, w3, -⟩ := hw
    unfold laneFor; rw [ite_eq_left (by omega)]; dsimp only
    rw [e1, e2, e3, e4, Prod.mk.injEq]
    clear ho' hits; omega
  | @rowX g q k h c' v el ht hk hp hv ho' =>
    subst hp
    have hw := U.who; unfold Who.At at hw; rw [ht] at hw
    obtain ⟨F, s, hj, R, R'⟩ := U.row_rank B hm ht rfl (by omega)
    simp only [Rel.at, laneRow] at ho'
    obtain ⟨e1, e2, e3, e4, e5⟩ := row_split (w := (W.who ⟨κ, t⟩).w) (r := 16 + k) (a := 2 * c' + g) hL hk.2.1 (by omega) hv (ho'.trans (by ring))
    have ek : (o - 131072) / 8192 = k := by omega
    have er : roundOf o = resC k := by unfold roundOf; rw [ite_eq_right (by omega), ite_eq_left (by omega), ek]
    refine ⟨3 * s + 1, by rw [ht, hj]; simp only [rankOf]; omega, .of_own U (by decide) (by omega) F hl hits (er ▸ R) (fun _ => er ▸ R') (by omega) (fun _ => .inr ?_) (by rw [ite_eq_left (by omega)]; omega)⟩
    obtain ⟨w1, w2, w3, -⟩ := hw
    unfold laneFor; rw [ite_eq_left (by omega)]; dsimp only
    rw [e1, e2, e3, e4, Prod.mk.injEq]
    clear ho' hits; omega
  | @prePost b g q h v el ht hb hh hp hw hv ho' =>
    subst hp hw
    simp only [Rel.at, laneRow] at ho'
    obtain ⟨F, s, hj, hq, R, R'⟩ := U.coef_rank B hm ht rfl (by rcases hb with rfl | rfl <;> simp only [Buf.slots] <;> omega)
    obtain ⟨o1, o2, er, -⟩ := coef_round (o := o) (z := q % 2) (hb.imp_right .inl) (by omega) (by rcases hb with rfl | rfl <;> simp only [Buf.slots, Buf.box] at ho' ⊢ <;> omega) (by rcases hb with rfl | rfl <;> simp only [Buf.slots, Buf.box] at ho' ⊢ <;> omega)
    exact ⟨2 * (s / 2) + 1, by rw [ht, hj]; simp only [rankOf]; omega, .of_own U (by decide) (by rcases hb with rfl | rfl <;> simp only [Buf.slots] <;> omega) F hl hits (er ▸ R) (fun _ => er ▸ R') (.inr o1) (fun _ => .inl ⟨o1, o2⟩) (by rw [ite_eq_right (by omega), ite_eq_left o2]; exact ⟨by omega, rfl⟩)⟩
  | @comb g q h j' v el ht hh hp hw hv ho' =>
    subst hp hw
    simp only [Rel.at, laneRow] at ho'
    have hx : (W.who ⟨κ, t⟩).l / 8 ^^^ j' < 4 := Nat.xor_lt_two_pow (n := 2) (by omega) (by omega)
    obtain ⟨F, s, hj, hq, R, R'⟩ := U.coef_rank B hm ht rfl (by omega)
    obtain ⟨o1, o2, er, -⟩ := coef_round (b := .comb) (o := o) (z := q % 2) (.inr (.inr rfl)) (by omega) (by simp only [Buf.slots, Buf.box]; omega) (by simp only [Buf.slots, Buf.box]; omega)
    exact ⟨2 * (s / 2) + 1, by rw [ht, hj]; simp only [rankOf]; omega, .of_own U (by decide) (by omega) F hl hits (er ▸ R) (fun _ => er ▸ R') (.inr o1) (fun _ => .inl ⟨o1, o2⟩) (by rw [ite_eq_right (by omega), ite_eq_left o2]; exact ⟨by omega, rfl⟩)⟩
  | @sum g q n h v el last ht hh hp hw hv ho' =>
    subst hp hw
    simp only [Rel.at, laneRow] at ho'
    obtain ⟨F, s, hj, R⟩ := U.sum_rank B hm ht rfl (by omega)
    have hw := U.who; unfold Who.At at hw; rw [ht] at hw
    obtain ⟨w1, w2, w3, -, w4, -⟩ := hw
    have w4 : (W.who ⟨κ, t⟩).l % 4 = 0 := by simpa using w4.symm
    have er := round_sum (o := o) (by omega)
    refine ⟨2 * s, by rw [ht, hj]; simp only [rankOf]; omega, .of_own U (by decide) (by omega) F hl hits (er ▸ R) (fun h => by omega) (by omega) (fun _ => .inr ?_) (by rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp)⟩
    unfold laneFor; rw [ite_eq_right (by omega)]; dsimp only
    clear hits
    rw [show (o - 225280) % 256 / 4 = 8 * h + (16 * ((W.who ⟨κ, t⟩).w % 4) + (W.who ⟨κ, t⟩).l / 4) by omega, show (o - 225280) / 256 % 2 = g by omega, Prod.mk.injEq]
    omega
  | @drain w12 el last q g v ht hh hp hw hv ho' =>
    subst hp hw
    obtain ⟨F, s, hj, R⟩ := U.drain_rank B hm ht rfl (by omega)
    have er := round_sum (o := o) (by omega)
    exact ⟨2 * s + 1, by rw [ht, hj]; simp only [rankOf]; omega, .of_own U (by decide) (by omega) F hl hits (er ▸ R) (fun h => by omega) (by omega) (fun h => by simp at h; omega) (by rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp)⟩
  | @lane q i v el last ht hh hp hw hv ho' =>
    subst hp hw
    obtain ⟨F, s, hj, R⟩ := U.lane_rank B hm ht rfl (by omega)
    have er := round_sum (o := o) (by omega)
    exact ⟨2 * s + 1, by rw [ht, hj]; simp only [rankOf]; omega, .of_own U (by decide) (by omega) F hl hits (er ▸ R) (fun h => by omega) (by omega) (fun h => by simp at h; omega) (by rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp)⟩
  | barrier _ h => omega
  | setBase _ _ _ _ h => omega
  | getBase _ _ _ _ h => omega
  | setTicket _ _ _ _ h => omega
  | ticket _ _ _ _ h => omega

theorem taken (B : W.Begun) {e : X.E} (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) (hl : X.H.In e (sm ⟨S, κ⟩ c o)) (ho : o < 226304) : ∃ u r, (u.1 = κ ∧ u.2.1.val = c) ∧ W.Taken κ c o e u r :=
  let ⟨_, _, _, _, _, _, h, _, _, T⟩ := ranked B hi hm hl ho; ⟨_, _, ⟨rfl, h⟩, T⟩

/-- **Nothing races at a byte of the slots.** -/
theorem shared_safe (B : W.Begun) (κ : Fin S.launches.length) (c : Nat) {o : Nat} (ho : o < 226304) : ¬X.H.RaceAt (sm ⟨S, κ⟩ c o) := by
  rintro ⟨a, b, wa, mb, ia, ib, la, lb, su, at_, h1, h2, -⟩
  have hne := Exec.ne_of_conflict wa ia su at_
  obtain ⟨u, r, k1, A⟩ := taken B ia (.inr wa) la ho
  obtain ⟨u', r', k2, A'⟩ := taken B ib mb lb ho
  rcases Nat.lt_trichotomy r r' with h | rfl | h
  · exact h1 (A.lt B A' k1 k2 ho hne (.inl wa) h)
  · rcases A.same A' k1 k2 ho hne wa with ⟨h3, h4⟩ | h3 | h3
    · have := su h3; rw [h4] at this; cases this
    · exact h1 h3
    · exact h2 h3
  · exact h2 (A'.lt B A k2 k1 ho hne.symm (.inr wa) h)

/-- **The source of a read**: no write of a lower rank hides it, and it is of no higher rank. -/
theorem shared_source (B : W.Begun) (ho : o < 226304) {w e x : X.E} (hrf : X.H.rf w (sm ⟨S, κ⟩ c o) e) (h2 : u'.1 = κ ∧ u'.2.1.val = c) (he : W.Taken κ c o e u' r')
    (wx : X.H.Writes x) (lx : X.H.In x (sm ⟨S, κ⟩ c o)) (hxe : x ≠ e) (h1 : u.1 = κ ∧ u.2.1.val = c) (hx : W.Taken κ c o x u n) (hn : n < r') :
    w = x ∨ ¬X.H.IsInit w ∧ ∀ {v : Threads S} {m : Nat}, (v.1 = κ ∧ v.2.1.val = c) → W.Taken κ c o w v m → n ≤ m ∧ (w ≠ e → m ≤ r') := by
  obtain ⟨ww, -, lw, -⟩ := X.ha.wf.rf_wf _ _ _ hrf
  by_cases h4 : w = x
  · exact .inl h4
  have hc := X.ha.co_of_cause_rf hrf wx lx (Ne.symm h4) hxe (hx.lt B he h1 h2 ho hxe (.inl wx) hn)
  refine .inr ⟨fun i => ?_, fun {v m} h3 hw => ⟨?_, fun hwe => ?_⟩⟩
  · exact X.ha.co_cycle hc (X.ha.wf.co_init _ _ i wx ⟨_, lw, lx⟩ h4)
  · by_contra h
    exact X.ha.co_cycle hc (X.ha.co_of_cause ww wx ⟨_, lw, lx⟩ h4 (hw.lt B hx h3 h1 ho h4 (.inl ww) (by omega)))
  · by_contra h
    exact X.ha.not_cause_rf hrf (he.lt B hw h2 h3 ho (Ne.symm hwe) (.inr ww) (by omega))
end
end Ways
end Lachesis.MegaMhc
