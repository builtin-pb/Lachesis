import Kernels.MegaMhc.Found

/-! # What is read of D

A product adds to what the product before it left, and a drain reads what the last product of its split left. The products of a split are of one thread, 32 to a leg. -/

namespace Lachesis.MegaMhc
open Front Flow Exec

/-- The slot of D that a product adds to. -/
def Place.sums : Place → Option Nat | .mma q .. => some q | _ => none
theorem Place.sums_eq {p : Place} {q : Nat} (h : p.sums = some q) : ∃ n o x acc, p = .mma q n o x acc := by
  cases p <;> first | (cases h; done) | (cases h; exact ⟨_, _, _, _, rfl⟩)

set_option maxRecDepth 100000 in
/-- The products of a leg: the last is at 735, and before one that adds is another, in the leg or in the leg before. -/
private theorem sums_all : (Tag.all.all fun t => match t with
    | .mulK true q k => (t.log.items.any fun it => Nat.beq it.o 735 && decide (it.place.bind Place.sums = some q)) && t.log.items.all fun it => match it.place with
      | some (.mma _ _ _ _ acc) => (Nat.ble it.o 735 && Nat.ble 31 it.o) && (!acc || (Nat.beq it.o 31 && Nat.blt 0 k || t.log.items.any fun i => (Nat.blt i.o it.o && decide (i.place.bind Place.sums = some q)) && t.log.items.all fun m => (!(m.place.bind Place.sums).isSome || Nat.ble m.o i.o) || Nat.ble it.o m.o))
      | _ => true
    | _ => true) = true := by decide +kernel

theorem Tag.sums_last {t : Tag} (h : t.ok = true) {q k : Nat} (ht : t = .mulK true q k) : ∃ it ∈ t.log.items, it.o = 735 ∧ ∃ n o x acc, it.place = some (.mma q n o x acc) := by
  have T := List.all_eq_true.1 sums_all _ (Tag.mem_all _ h)
  subst ht
  simp only [Bool.and_eq_true] at T
  obtain ⟨it, hit, h⟩ := List.any_eq_true.1 T.1
  rw [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at h
  obtain ⟨p, h1, h2⟩ := Option.bind_eq_some_iff.1 h.2
  obtain ⟨n, o, x, acc, rfl⟩ := Place.sums_eq h2
  exact ⟨it, hit, h.1, n, o, x, acc, h1⟩
theorem Tag.sums_prior {t : Tag} (h : t.ok = true) {q k : Nat} (ht : t = .mulK true q k) {it : Item} (hit : it ∈ t.log.items) {q' n o x : Nat} {acc : Bool} (hp : it.place = some (.mma q' n o x acc)) :
    (31 ≤ it.o ∧ it.o ≤ 735) ∧ (acc = true → it.o = 31 ∧ 0 < k ∨ ∃ i ∈ t.log.items, i.o < it.o ∧ (∃ n o x acc, i.place = some (.mma q n o x acc)) ∧ ∀ m ∈ t.log.items, ∀ {q n o x acc}, m.place = some (.mma q n o x acc) → m.o ≤ i.o ∨ it.o ≤ m.o) := by
  have T := List.all_eq_true.1 sums_all _ (Tag.mem_all _ h)
  subst ht
  simp only [Bool.and_eq_true] at T
  have T := List.all_eq_true.1 T.2 it hit
  rw [hp] at T
  simp only [Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true] at T
  refine ⟨⟨T.1.2, T.1.1⟩, fun ha => ?_⟩
  subst ha
  rcases T.2 with h | h | h
  · cases h
  · rw [Nat.beq_eq, Nat.blt_eq] at h; exact .inl h
  · obtain ⟨i, hi, h⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨p, h4, h5⟩ := Option.bind_eq_some_iff.1 h2
    obtain ⟨n, o, x, acc, rfl⟩ := Place.sums_eq h5
    refine .inr ⟨i, hi, h1, ⟨n, o, x, acc, h4⟩, fun m hm {_ _ _ _ _} h => ?_⟩
    have := List.all_eq_true.1 h3 m hm
    rw [h] at this
    simpa [Place.sums] using this

namespace Ways
variable {S : Launches} {X : Run S} {W : Ways X} {κ : Fin S.launches.length} {t : Thread ⟨S, κ⟩} {j q k n0 o xo v z : Nat} {acc : Bool} {x : Tag × Spot} {it : Item}

theorem mem_rowsOf {k : Job} {c b : Nat} (hv : v < 64) (hz : z < 24) : cl k c (rowAt v) (b + z) ∈ rowsOf k c 0 b 24 := by
  unfold rowsOf
  refine List.mem_map.2 ⟨24 * v + z, List.mem_range.2 (by omega), ?_⟩
  rw [show (24 * v + z) / 24 = v by omega, show (24 * v + z) % 24 = z by omega, Nat.zero_add]

/-- **What a product leaves in a cell of D.** -/
theorem product_wrote (B : W.Begun) (hx : W.tag ⟨κ, t⟩ j = some x) (ht : x.1 = .mulK true q k) (hit : it ∈ x.1.log.items) (hp : it.place = some (.mma q n0 o xo acc))
    (hl : W.base ⟨κ, t⟩ j + it.o < (X.all ⟨κ, t⟩).length) (hh : X.Here ⟨κ, t⟩ (W.base ⟨κ, t⟩ j + it.o + 1)) (hv : v < 64) (hz : z < 24) :
    ∃ a s i0 b oo b0, W.Use a ⟨κ, t⟩ j x it (.mma q n0 o xo acc) true ∧ X.H.In a (cl ⟨S, κ⟩ t.1 (rowAt v) ((W.who ⟨κ, t⟩).base + (128 + 24 * q + z))) ∧ j + (W.who ⟨κ, t⟩).skip = 7 + (6 * s + 1 + k) ∧ q = s % 2 ∧
      W.Celled (128 + 24 * q + z) (rowAt v) a ⟨κ, t⟩ (2 * (s / 2)) i0 b (W.base ⟨κ, t⟩ j + it.o) oo b0 := by
  have hA := (W.who ⟨κ, t⟩).at_of (W.fits ⟨κ, t⟩).w hx
  obtain ⟨r, hr, u0, V, rfl⟩ := W.record_at hx hA hit hp hl (hh.mono (Nat.le_succ _))
  obtain ⟨e0, he0⟩ := hh _ (Nat.lt_succ_self _) 0 0 (.issue (.mma ((W.who ⟨κ, t⟩).base + 128 + 24 * q) (64, 24) false)) (by simp [ownAt, hr])
  obtain ⟨a, i1, b, e1, e2, name, e3⟩ := X.units he0 hr (u := 0) (j' := 2 + acc.toNat) (b0 := ⟨rowsOf ⟨S, κ⟩ t.1 0 ((W.who ⟨κ, t⟩).base + 128 + 24 * q) 24, .write .weak V⟩) (x := .issue (.mma ((W.who ⟨κ, t⟩).base + 128 + 24 * q) (64, 24) false)) (by cases acc <;> simp) (by simp [ownAt, hr])
  injection e3 with e3 e4
  have la : X.H.In a (cl ⟨S, κ⟩ t.1 (rowAt v) ((W.who ⟨κ, t⟩).base + (128 + 24 * q + z))) := by
    unfold Exec.In
    rw [Exec.fp_unit e1, e3]
    have h := mem_rowsOf (k := ⟨S, κ⟩) (c := t.1.val) (b := (W.who ⟨κ, t⟩).base + 128 + 24 * q) hv hz
    rw [show (W.who ⟨κ, t⟩).base + 128 + 24 * q + z = (W.who ⟨κ, t⟩).base + (128 + 24 * q + z) by omega] at h
    have h' := List.mem_map_of_mem (f := (sid S).byte) h
    rw [Launches.byte_own (by rintro _ _ ⟨⟩)] at h'
    dsimp only
    generalize rowsOf ⟨S, κ⟩ t.1 0 ((W.who ⟨κ, t⟩).base + 128 + 24 * q) 24 = L at h' ⊢
    exact h'
  have wa : X.H.Writes a := by
    obtain ⟨fp, op⟩ := b
    cases op <;> simp_all [Exec.Writes, Exec.acc?, Op.writes, Op.mapR]
  have ia : ¬X.H.IsInit a := by rintro ⟨_, _, h⟩; rw [e1] at h; cases h
  have U : W.Use a ⟨κ, t⟩ j x it (.mma q n0 o xo acc) true := ⟨hx, hA, hit, hp, .inr ⟨_, _, _, e1, e2⟩, by simp [wa]⟩
  have hb : b.op.obj = false := by
    obtain ⟨fp, op⟩ := b
    cases op <;> simp_all [Op.obj, Op.mapR]
  obtain ⟨w1, w2, s, r, hj, -, -, -, -, hq, -, R⟩ := U.mul_ranks B ht rfl e1 e2 hb
  obtain ⟨t', j', x', it', p', wr', c', U', D', hits⟩ := W.cells_all ia (.inr wa) la
  obtain ⟨h1, rfl, rfl, rfl, rfl, rfl⟩ := U.one U'
  cases h1
  obtain ⟨-, r', i2, b2, pos, o2, c2, C⟩ := celled B (.inr wa) ia U D' la hits nofun nofun
  refine ⟨a, s, i1, b, _, .write .weak V, U, la, hj, hq, ?_, e1, e2, fun {i1 z} h => (Run.own_one _ hr rfl e2 h).1, ⟨fun _ => 0, ?_⟩, ?_, C.addr⟩
  · unfold cellRound; rw [ite_eq_right (by omega), show (128 + 24 * q + z - 128) / 24 = q by omega]; exact R
  · obtain ⟨fp, op⟩ := b
    cases op <;> simp_all [Op.mapR]
  · have F := CellForm.mulD (u := W.who ⟨κ, t⟩) (n := 128 + 24 * q + z) (r0 := rowAt v) (r := 2 * (s / 2)) (V := V) (by omega) (by omega) w1 w2
    rw [show (128 + 24 * q + z - 128) / 24 = q by omega] at F; exact F

/-- **The last product of a split is there** for who waits for the split's sums. -/
theorem product_drained (B : W.Begun) {Q : X.E → Prop} {e : X.E} {u : Threads S} {s : Nat} (hs : s < (W.who u).splits) (R : W.Rank Q e u (dC (s % 2)) (2 * (s / 2) + 1)) (hv : v < 64) (hz : z < 24) :
    ∃ (t : Thread ⟨S, u.1⟩) (j : Nat) (x : Tag × Spot) (it : Item) (p : Place) (a i0 : X.E) (b : Access Loc X.E .unit) (oo : AsyncOp) (b0 : Op Nat .unit), t.1 = u.2.1 ∧ W.Use a ⟨u.1, t⟩ j x it p true ∧ x.1 = .mulK true (s % 2) 3 ∧ it.o = 735 ∧ p.data = true ∧ j + (W.who ⟨u.1, t⟩).skip = 7 + (6 * s + 1 + 3) ∧
      X.H.In a (cl ⟨S, u.1⟩ u.2.1 (rowAt v) ((W.who u).base + (128 + 24 * (s % 2) + z))) ∧ W.Celled (128 + 24 * (s % 2) + z) (rowAt v) a ⟨u.1, t⟩ (2 * (s / 2)) i0 b (W.base ⟨u.1, t⟩ j + 735) oo b0 := by
  obtain ⟨⟨κ, t⟩, e1, e2, w2, wel⟩ := W.maker_there u.2.1 (show 2 < 24 by decide)
  cases e1
  have f2 : t.1 = u.2.1 := Fin.ext e2
  generalize hv0 : (⟨u.1, t⟩ : Threads S) = v0 at e2 w2 wel
  have hsp := splits_eq (W := W) (u := v0) (v := u) (by rw [← hv0]) e2
  have hsk := W.skip_le v0
  have ht : 6 * s + 1 + 3 < (W.who v0).turns := by unfold Who.turns; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
  have hj : 7 + (6 * s + 1 + 3) - (W.who v0).skip + (W.who v0).skip = 7 + (6 * s + 1 + 3) := by omega
  generalize 7 + (6 * s + 1 + 3) - (W.who v0).skip = j at hj
  have hx : W.tag v0 j = some ((W.who v0).turn (6 * s + 1 + 3)) := by change (W.who v0).sched _ = _; rw [hj, Who.sched_turn ht]
  generalize hy : (W.who v0).turn (6 * s + 1 + 3) = x at hx
  have hx1 : x.1 = .mulK true (s % 2) 3 := by
    rw [← hy]; unfold Who.turn
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), wel, show (6 * s + 1 + 3) / 6 % 2 = s % 2 by omega, show (6 * s + 1 + 3) % 6 - 1 = 3 by omega]
  let Past : Prop := ∃ ia, W.base v0 j + 756 ≤ ia ∧ ia < (X.all v0).length ∧ X.Here v0 ia
  have E := (ep_mul (h := (W.who v0).half) (l := decide (6 * s + 1 + 3 + 1 = (W.who v0).turns)) (c := (6 * s + 1 + 3) % 24) (by omega) (by omega)).2.2.2.1
  obtain ⟨-, -, -, g4⟩ := W.epoch hx hj ht (by omega) (by rw [w2, wel]; exact E)
  simp only [Bool.cond_false] at g4
  have m1 : (6 * s + 1 + 3) % 24 / 6 % 2 = s % 2 := by omega
  rw [m1] at g4
  have hdF : dF (s % 2) ∈ MegaMhc.words := by rcases Nat.mod_two_eq_zero_or_one s with h | h <;> rw [h] <;> decide
  have hh : holds (dF (s % 2)) (W.who v0).w (W.who v0).el = true := by rw [w2, wel]; rcases Nat.mod_two_eq_zero_or_one s with h | h <;> rw [h] <;> decide
  obtain ⟨ia, hia, hl, hr⟩ : Past := R.gets (P := fun _ => Past) (fun _ _ h _ => h) (by omega) (by
    unfold Stage
    simp only [dC, List.length_cons, List.length_nil, Nat.zero_add]
    rw [show (2 * (s / 2) + 1) % 2 = 1 by omega]
    intro u' h1 h2 i' lt s' i2 k' z' hs' hle _
    obtain ⟨r, -, hr, -⟩ := Run.own_pos hs'
    have hlen := (List.getElem?_eq_some_iff.1 hr).1
    obtain ⟨ia, iq, m, m', b, a, q, h3, -, -, -, -, -, -, D, -⟩ := B.cross (u := v0) (u' := u') (by rw [h1, ← hv0]) (h2.trans e2.symm) hdF hh (i := W.base v0 j + 756) (by omega) ((Run.here hs').mono hle) (by rw [g4]; refine lt_of_le_of_lt ?_ lt; omega)
    obtain ⟨i0, k0, z0, h4, -⟩ := D.root
    obtain ⟨r0, -, hr0, -⟩ := Run.own_pos h4
    exact ⟨ia, h3, (List.getElem?_eq_some_iff.1 hr0).1, Run.here h4⟩)
  obtain ⟨it, hit, o1, n0, o, xo, acc, hp⟩ := Tag.sums_last (W.tag_ok v0 hx) hx1
  subst hv0
  obtain ⟨a, s', i0, b, oo, b0, U, la, hj', -, C⟩ := product_wrote (v := v) (z := z) B hx hx1 hit hp (by omega) (hr.mono (by omega)) hv hz
  obtain rfl : s = s' := by omega
  rw [o1] at C
  rw [W.bases u.1 t u.2 f2, f2] at la
  exact ⟨t, j, x, it, _, a, i0, b, oo, b0, f2, U, hx1, o1, rfl, hj, la, C⟩

/-- **Before a product that adds is another**, the last before it of its thread's, in the same split. -/
theorem product_before (B : W.Begun) {e : X.E} {wr : Bool} (U : W.Use e ⟨κ, t⟩ j x it (.mma q n0 o xo true) wr) (ht : x.1 = .mulK true q k) (hv : v < 64) (hz : z < 24) :
    ∃ (j' k' : Nat) (x' : Tag × Spot) (it' : Item) (p : Place) (a : X.E) (s : Nat) (i0 : X.E) (b : Access Loc X.E .unit) (oo : AsyncOp) (b0 : Op Nat .unit), W.Use a ⟨κ, t⟩ j' x' it' p true ∧ x'.1 = .mulK true q k' ∧ p.data = true ∧
      j + (W.who ⟨κ, t⟩).skip = 7 + (6 * s + 1 + k) ∧ j' + (W.who ⟨κ, t⟩).skip = 7 + (6 * s + 1 + k') ∧ q = s % 2 ∧
      X.H.In a (cl ⟨S, κ⟩ t.1 (rowAt v) ((W.who ⟨κ, t⟩).base + (128 + 24 * q + z))) ∧ W.Celled (128 + 24 * q + z) (rowAt v) a ⟨κ, t⟩ (2 * (s / 2)) i0 b (W.base ⟨κ, t⟩ j' + it'.o) oo b0 ∧
      W.base ⟨κ, t⟩ j' + it'.o < W.base ⟨κ, t⟩ j + it.o ∧ ∀ {w : X.E} {j2 : Nat} {x2 : Tag × Spot} {it2 : Item} {q2 k2 n2 o2 xo2 : Nat} {acc2 wr2 : Bool}, W.Use w ⟨κ, t⟩ j2 x2 it2 (.mma q2 n2 o2 xo2 acc2) wr2 → x2.1 = .mulK true q2 k2 →
        W.base ⟨κ, t⟩ j' + it'.o < W.base ⟨κ, t⟩ j2 + it2.o → W.base ⟨κ, t⟩ j + it.o ≤ W.base ⟨κ, t⟩ j2 + it2.o := by
  have hw := U.who
  unfold Who.At at hw; rw [ht] at hw
  obtain ⟨w2, wel, hk, s, hs, hj, hq, -⟩ := hw
  have wel := wel.symm
  obtain ⟨k0, z0, i0, he⟩ : ∃ k0 z0 i0, X.H.ev i0 = .own ⟨κ, t⟩ (⟨κ, t⟩, W.base ⟨κ, t⟩ j + it.o) k0 z0 := by
    rcases U.step with ⟨k, z, h⟩ | ⟨i, _, z, -, h⟩
    exacts [⟨_, _, _, h⟩, ⟨_, _, _, h⟩]
  obtain ⟨r, -, hr, -⟩ := Run.own_pos he
  have hlen := (List.getElem?_eq_some_iff.1 hr).1
  have hh := Run.here he
  have legs : ∀ {j2 : Nat} {x2 : Tag × Spot} {it2 : Item}, W.tag ⟨κ, t⟩ j2 = some x2 → it2 ∈ x2.1.log.items → ∀ {j3 : Nat}, j2 < j3 → W.base ⟨κ, t⟩ j2 + it2.o < W.base ⟨κ, t⟩ j3 := fun h1 h2 _ h3 => by
    have := W.base_lt ⟨κ, t⟩ h1 h3
    have := Tag.item_lt (W.tag_ok ⟨κ, t⟩ h1) h2
    omega
  obtain ⟨⟨-, -⟩, T⟩ := Tag.sums_prior (W.tag_ok _ U.tag) ht U.item U.place
  rcases T rfl with ⟨o1, hk0⟩ | ⟨i, hi, o1, ⟨n1, o', x1, acc1, hp⟩, last⟩
  · have ht' : 6 * s + 1 + (k - 1) < (W.who ⟨κ, t⟩).turns := by unfold Who.turns; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    have hx : W.tag ⟨κ, t⟩ (j - 1) = some ((W.who ⟨κ, t⟩).turn (6 * s + 1 + (k - 1))) := by change (W.who ⟨κ, t⟩).sched _ = _; have := W.skip_le ⟨κ, t⟩; rw [show j - 1 + (W.who ⟨κ, t⟩).skip = 7 + (6 * s + 1 + (k - 1)) by omega, Who.sched_turn ht']
    generalize hy : (W.who ⟨κ, t⟩).turn (6 * s + 1 + (k - 1)) = x' at hx
    have hx1 : x'.1 = .mulK true q (k - 1) := by
      rw [← hy]; unfold Who.turn
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), wel, show (6 * s + 1 + (k - 1)) / 6 % 2 = q by omega, show (6 * s + 1 + (k - 1)) % 6 - 1 = k - 1 by omega]
    obtain ⟨it', hit', o2, n1, o', x1, acc1, hp⟩ := Tag.sums_last (W.tag_ok _ hx) hx1
    have hlt := legs hx hit' (j3 := j) (by have := W.skip_le ⟨κ, t⟩; omega)
    obtain ⟨a, s', i0, b, oo, b0, U', la, hj', -, C⟩ := product_wrote (v := v) (z := z) B hx hx1 hit' hp (by omega) (hh.mono (by omega)) hv hz
    obtain rfl : s = s' := by have := W.skip_le ⟨κ, t⟩; omega
    refine ⟨_, _, _, _, _, a, s, i0, b, oo, b0, U', hx1, rfl, by omega, hj', by omega, la, C, by omega, fun {w j2 x2 it2 q2 k2 n2 o2 xo2 acc2 wr2} V hx2 lt => ?_⟩
    obtain ⟨⟨l1, l2⟩, -⟩ := Tag.sums_prior (W.tag_ok _ V.tag) hx2 V.item V.place
    rcases Nat.lt_trichotomy j2 (j - 1) with h | rfl | h
    · have := legs V.tag V.item h; omega
    · omega
    · rcases Nat.eq_or_lt_of_le (show j ≤ j2 by omega) with rfl | h
      · omega
      · have := legs U.tag U.item h; omega
  · obtain ⟨a, s', i0, b, oo, b0, U', la, hj', -, C⟩ := product_wrote (v := v) (z := z) B U.tag ht hi hp (by omega) (hh.mono (by omega)) hv hz
    obtain rfl : s = s' := by omega
    refine ⟨_, _, _, _, _, a, s, i0, b, oo, b0, U', ht, rfl, by omega, hj', by omega, la, C, by omega, fun {w j2 x2 it2 q2 k2 n2 o2 xo2 acc2 wr2} V hx2 lt => ?_⟩
    rcases Nat.lt_trichotomy j2 j with h | rfl | h
    · have := legs V.tag V.item h; omega
    · obtain rfl := Option.some.inj (U.tag.symm.trans V.tag)
      have := last it2 V.item V.place
      omega
    · have := legs U.tag U.item h; omega

/-- A product's write in D has its split's rank there. -/
theorem Use.sum_celled (B : W.Begun) {a : X.E} {n r0 : Nat} (U : W.Use a ⟨κ, t⟩ j x it (.mma q n0 o xo acc) true) (ht : x.1 = .mulK true q k) (D : CellUse (W.who ⟨κ, t⟩) x.1 (.mma q n0 o xo acc) true r0 ((W.who ⟨κ, t⟩).base + n)) (la : X.H.In a (cl ⟨S, κ⟩ t.1 r0 ((W.who ⟨κ, t⟩).base + n)))
    (hits : ∀ l, X.H.In a l → ∃ l', (sid S).byte l' = l ∧ (Place.mma q n0 o xo acc).Hits ⟨S, κ⟩ (W.val ⟨κ, t⟩ j) t.1.val (t.2.val / 32) (t.2.val % 32) x.2.d (W.who ⟨κ, t⟩).base true l') :
    ∃ s i0 b oo b0, j + (W.who ⟨κ, t⟩).skip = 7 + (6 * s + 1 + k) ∧ k < 4 ∧ q = s % 2 ∧ q = (n - 128) / 24 ∧ 128 ≤ n ∧ W.Celled n r0 a ⟨κ, t⟩ (2 * (s / 2)) i0 b (W.base ⟨κ, t⟩ j + it.o) oo b0 := by
  have wa := U.writes.1 rfl
  have ia : ¬X.H.IsInit a := by rintro ⟨_, _, h⟩; have := U.thread; simp [Exec.thOf, h] at this
  obtain ⟨-, r', i2, b2, pos, o2, c2, C⟩ := celled B (.inr wa) ia U D la hits nofun nofun
  rw [Nat.add_sub_cancel_left] at C
  obtain ⟨i0, b, e1, e2, D'⟩ := U.unit rfl (.inr wa) la (np_cl X rfl)
  have hb : b.op.obj = false := by rcases D' with ⟨-, _, h⟩ | ⟨-, _, h⟩ | ⟨-, -, _, h⟩ | ⟨-, _, h⟩ <;> rw [h] <;> rfl
  obtain ⟨w1, w2, s, r, hj, -, hk, -, -, hq, -, R⟩ := U.mul_ranks B ht rfl e1 e2 hb
  obtain ⟨rfl, rfl⟩ : i2 = i0 ∧ b2 = b := by have := C.ev.symm.trans e1; injection this with h1 h2; exact ⟨h1, h2⟩
  have hpos : pos = W.base ⟨κ, t⟩ j + it.o := by have := C.own.symm.trans e2; injection this with h1 h2; exact congrArg Prod.snd h2
  have hn : q = (n - 128) / 24 ∧ 128 ≤ n := by
    cases D with
    | mulA _ _ _ hw => cases hw
    | mulD _ hp _ _ hz _ hj => cases hp; omega
    | alloc _ hp | free _ hp | store _ _ hp | load _ hp => cases hp
  have F : CellForm (W.who ⟨κ, t⟩) n r0 (2 * (s / 2)) o2 c2 := by
    obtain ⟨-, e1, -, -, ⟨f, e2⟩, e3, -⟩ := C
    cases e3 with
    | mulD h hr hw el => exact .mulD h (by omega) hw el
    | store h => omega
    | _ => exfalso; obtain ⟨fp, op⟩ := b2; cases op <;> simp_all [Exec.Writes, Exec.acc?, Op.writes, Op.mapR]
  subst hpos
  exact ⟨s, i2, b2, o2, c2, hj, hk, hq, hn.1, hn.2, by unfold cellRound; rw [ite_eq_right (by omega), ← hn.1]; exact R, C.ev, C.own, C.one, C.op, F, C.addr⟩

/-- **A write of a cell past A's** is the allocation's, the free's or a product's. -/
theorem write_of_D (B : W.Begun) {a : X.E} {c n r0 : Nat} {t0 : Thread ⟨S, κ⟩} (hc0 : t0.1.val = c) (hn : 128 ≤ n) (ia : ¬X.H.IsInit a) (wa : X.H.Writes a) (la : X.H.In a (cl ⟨S, κ⟩ c r0 ((W.who ⟨κ, t0⟩).base + n))) :
    Bare X a ∧ ∃ (t : Thread ⟨S, κ⟩) (j : Nat) (x : Tag × Spot) (it : Item) (p : Place) (wr : Bool), t.1.val = c ∧ W.Use a ⟨κ, t⟩ j x it p wr ∧ CellUse (W.who ⟨κ, t⟩) x.1 p wr r0 ((W.who ⟨κ, t0⟩).base + n) ∧
      ((p = .alloc ∧ x.1.isFirst = true) ∨ (p = .dealloc ∧ x.1 = .out3) ∨ wr = true ∧ ∃ q k n0 o xo acc s i0 b oo b0, x.1 = .mulK true q k ∧ p = .mma q n0 o xo acc ∧ j + (W.who ⟨κ, t⟩).skip = 7 + (6 * s + 1 + k) ∧ k < 4 ∧ q = s % 2 ∧ q = (n - 128) / 24 ∧
        W.Celled n r0 a ⟨κ, t⟩ (2 * (s / 2)) i0 b (W.base ⟨κ, t⟩ j + it.o) oo b0) := by
  obtain ⟨t, j, x, it, p, wr, hc, U, D, hits⟩ := W.cells_all ia (.inr wa) la
  have hB := W.bases κ t0 t (Fin.ext (hc0.trans hc.symm))
  refine ⟨U.bared B ia (.inr wa) la hc D hits, t, j, x, it, p, wr, hc, U, D, ?_⟩
  have hwr := U.writes.2 wa
  have D0 := D
  cases D with
  | alloc ht hp => exact .inl ⟨hp, by rw [ht]; rfl⟩
  | free ht hp => exact .inr (.inl ⟨hp, ht⟩)
  | mulA _ _ _ hw => rw [hw] at hwr; cases hwr
  | load _ _ hw => rw [hw] at hwr; cases hwr
  | @store g q k c' i el ht hc' hp hw hi' hr0 hj =>
    have hL := (W.fits ⟨κ, t⟩).l
    have hW := U.who; unfold Who.At at hW; rw [ht] at hW
    obtain ⟨w1, w2, w3, -, w5, -⟩ := hW
    omega
  | @mulD q k n0 o xo _ _ acc ht hp =>
    subst hp hwr hc
    rw [hB] at D0 la
    obtain ⟨s, i0, b, oo, b0, h1, h2, h3, h4, -, C⟩ := U.sum_celled B ht D0 la hits
    exact .inr (.inr ⟨rfl, q, k, n0, o, xo, acc, s, i0, b, oo, b0, ht, rfl, h1, h2, h3, h4, C⟩)

/-- **The sums that a read of D is to find are before it**: those of the last product of its split, or of the product before it; and no later product's are what it reads. -/
theorem sums_ready (B : W.Begun) {e : X.E} {n r0 : Nat} {p : Place} (hn : 128 ≤ n) (U : W.Use e ⟨κ, t⟩ j x it p false) (D : CellUse (W.who ⟨κ, t⟩) x.1 p false r0 ((W.who ⟨κ, t⟩).base + n)) (re : X.H.Reads e) (oe : X.H.obj e = false) (le : X.H.In e (cl ⟨S, κ⟩ t.1 r0 ((W.who ⟨κ, t⟩).base + n))) (be : Bare X e)
    (hits : ∀ l, X.H.In e l → ∃ l', (sid S).byte l' = l ∧ p.Hits ⟨S, κ⟩ (W.val ⟨κ, t⟩ j) t.1.val (t.2.val / 32) (t.2.val % 32) x.2.d (W.who ⟨κ, t⟩).base false l') :
    ∃ (v : Thread ⟨S, κ⟩) (j' : Nat) (x' : Tag × Spot) (it' : Item) (p' : Place) (a : X.E) (s k' : Nat) (i0 : X.E) (b : Access Loc X.E .unit) (oo : AsyncOp) (b0 : Op Nat .unit), v.1 = t.1 ∧ W.Use a ⟨κ, v⟩ j' x' it' p' true ∧ x'.1 = .mulK true (s % 2) k' ∧ p'.data = true ∧ j' + (W.who ⟨κ, v⟩).skip = 7 + (6 * s + 1 + k') ∧
      X.H.In a (cl ⟨S, κ⟩ t.1 r0 ((W.who ⟨κ, t⟩).base + n)) ∧ X.H.Writes a ∧ ¬X.H.IsInit a ∧ Bare X a ∧ a ≠ e ∧ X.H.Cause a e ∧ W.Celled n r0 a ⟨κ, v⟩ (2 * (s / 2)) i0 b (W.base ⟨κ, v⟩ j' + it'.o) oo b0 ∧
      (∀ {w : X.E} {j2 : Nat} {x2 : Tag × Spot} {it2 : Item} {q2 k2 n2 o2 xo2 : Nat} {acc2 : Bool}, W.Use w ⟨κ, v⟩ j2 x2 it2 (.mma q2 n2 o2 xo2 acc2) true → CellUse (W.who ⟨κ, v⟩) x2.1 (.mma q2 n2 o2 xo2 acc2) true r0 ((W.who ⟨κ, t⟩).base + n) → x2.1 = .mulK true q2 k2 → W.base ⟨κ, v⟩ j' + it'.o < W.base ⟨κ, v⟩ j2 + it2.o → ¬X.H.rf w (cl ⟨S, κ⟩ t.1 r0 ((W.who ⟨κ, t⟩).base + n)) e) ∧
      ((∃ w12 el h last more, x.1 = .drain w12 el (s % 4) h last ∧ p = .tcLd (s % 2) more ∧ j + (W.who ⟨κ, t⟩).skip = 7 + s ∧ k' = 3 ∧ it'.o = 735) ∨
        ∃ k n0 o xo, v = t ∧ x.1 = .mulK true (s % 2) k ∧ p = .mma (s % 2) n0 o xo true ∧ j + (W.who ⟨κ, t⟩).skip = 7 + (6 * s + 1 + k) ∧ W.base ⟨κ, t⟩ j' + it'.o < W.base ⟨κ, t⟩ j + it.o ∧
          ∀ {w : X.E} {j2 : Nat} {x2 : Tag × Spot} {it2 : Item} {q2 k2 n2 o2 xo2 : Nat} {acc2 wr2 : Bool}, W.Use w ⟨κ, t⟩ j2 x2 it2 (.mma q2 n2 o2 xo2 acc2) wr2 → x2.1 = .mulK true q2 k2 → W.base ⟨κ, t⟩ j' + it'.o < W.base ⟨κ, t⟩ j2 + it2.o → W.base ⟨κ, t⟩ j + it.o ≤ W.base ⟨κ, t⟩ j2 + it2.o) := by
  have ie : ¬X.H.IsInit e := re.not_init
  have me : X.H.IsMemOp e := .inl re
  have nw : ∀ {w : X.E}, X.H.Writes w → w ≠ e := by rintro w hw rfl; exact absurd (U.writes.2 hw) nofun
  have hL := (W.fits ⟨κ, t⟩).l
  have D0 := D
  cases D with
  | alloc _ _ hw | free _ _ hw | store _ _ _ hw => cases hw
  | mulA _ _ _ _ _ _ _ hj => omega
  | @load w12 el h last more q i ht hp _ hi hr hj =>
    subst hp
    have hw := U.who; unfold Who.At at hw; rw [ht] at hw
    obtain ⟨w1, w2, -⟩ := hw
    obtain ⟨-, -, -, -, -, s, hj1, hq, ⟨_, _, M, -, h3, h4, -⟩, R⟩ := U.load_rank B me ht rfl le
    have hs : s < (W.who ⟨κ, t⟩).splits := by
      have := (W.who_mate M).w
      unfold Who.turns at h4
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)] at h4
      rwa [splits_eq M.launch.symm M.cta.symm] at h4
    subst hq
    rw [show s % 4 % 2 = s % 2 by omega] at R hj ⊢
    have hv : 16 * (r0 / 32) + r0 % 32 < 64 := by cases more <;> simp at hi <;> omega
    have hz : n - 128 - 24 * (s % 2) < 24 := by cases more <;> simp at hi hj <;> omega
    have hn' : n = 128 + 24 * (s % 2) + (n - 128 - 24 * (s % 2)) := by cases more <;> simp at hi hj <;> omega
    have hr' : r0 = rowAt (16 * (r0 / 32) + r0 % 32) := by unfold rowAt; cases more <;> simp at hi <;> omega
    obtain ⟨v, j', x', it', p', a, i0, b, oo, b0, e2, Ua, hx', o1, hp', hj', la, C⟩ := product_drained B hs R hv hz
    rw [← hn', ← hr'] at la C
    change j' + (W.who ⟨κ, v⟩).skip = _ at hj'
    rw [← o1] at C
    have wa := Ua.writes.1 rfl
    have ia : ¬X.H.IsInit a := by rintro ⟨_, _, h⟩; have := Ua.thread; simp [Exec.thOf, h] at this
    have ba := (write_of_D (t0 := t) B rfl hn ia wa la).1
    have R1 := C.rank; unfold cellRound at R1; rw [ite_eq_right (by omega), show (n - 128) / 24 = s % 2 by omega] at R1
    refine ⟨v, j', x', it', p', a, s, 3, i0, b, oo, b0, e2, Ua, hx', hp', hj', la, wa, ia, ba, nw wa, ?_, C, fun {w j2 x2 it2 q2 k2 n2 o2 xo2 acc2} V DV hx2 lt hrf => ?_, .inl ⟨w12, el, h, last, more, ht, rfl, hj1, rfl, o1⟩⟩
    · refine ba.cause be la le (nw wa) ?_
      obtain ⟨f, hf, h5⟩ := R1.across R rfl (congrArg Fin.val e2) (by omega) (by omega)
      exact h5.elim (fun h => h ▸ hf.reach) hf.reach.path
    · have ww := V.writes.1 rfl
      have iw : ¬X.H.IsInit w := by rintro ⟨_, _, h⟩; have := V.thread; simp [Exec.thOf, h] at this
      have lw := (X.ha.wf.rf_wf _ _ _ hrf).2.2.1
      obtain ⟨bw, t3, j3, x3, it3, p3, wr3, -, V', -, K⟩ := write_of_D (t0 := t) B rfl hn iw ww lw
      obtain ⟨h1, rfl, rfl, rfl, rfl, rfl⟩ := V.one V'
      cases h1
      rcases K with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, q3, k3, n3, o3, xo3, acc3, s3, i3, b3, oo3, b4, hx3, -, hj3, hk3, h3, h4, C3⟩
      · cases h
      · cases h
      obtain ⟨⟨-, l2⟩, -⟩ := Tag.sums_prior (W.tag_ok _ V.tag) hx2 V.item V.place
      have hjj : j' < j2 := by
        by_contra h
        rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt h) with rfl | h
        · omega
        · have := W.base_lt ⟨κ, v⟩ V.tag h
          have := Tag.item_lt (W.tag_ok ⟨κ, v⟩ V.tag) V.item
          omega
      have R3 := C3.rank; unfold cellRound at R3; rw [ite_eq_right (by omega), show (n - 128) / 24 = s % 2 by omega] at R3
      obtain ⟨f, hf, h5⟩ := R.across R3 rfl (congrArg Fin.val e2).symm (by omega) (by omega)
      exact X.ha.not_cause_rf hrf (be.cause bw le lw (nw ww).symm (h5.elim (fun h => h ▸ hf.reach) hf.reach.path))
  | @mulD q k n0 o xo v' z acc ht hp hw hv hz hr hj =>
    obtain rfl : acc = true := hw.resolve_left nofun
    subst hp hr
    obtain rfl : n = 128 + 24 * q + z := by omega
    clear hj
    obtain ⟨j', k', x', it', p', a, s, i0, b, oo, b0, Ua, hx', hp', hj, hj', rfl, la, C, lt, last⟩ := product_before B U ht hv hz
    have wa := Ua.writes.1 rfl
    have ia : ¬X.H.IsInit a := by rintro ⟨_, _, h⟩; have := Ua.thread; simp [Exec.thOf, h] at this
    have ba := (write_of_D (t0 := t) B rfl hn ia wa la).1
    obtain ⟨-, r', i2, b2, pos, o2, c2, Ce⟩ := celled B me ie U D0 le hits nofun nofun
    rw [Nat.add_sub_cancel_left] at Ce
    obtain ⟨i4, b4, e1, e2, -⟩ := U.unit rfl me le (np_cl X rfl)
    obtain ⟨rfl, rfl⟩ : i2 = i4 ∧ b2 = b4 := by have := Ce.ev.symm.trans e1; injection this with h1 h2; exact ⟨h1, h2⟩
    obtain rfl : pos = W.base ⟨κ, t⟩ j + it.o := by have := Ce.own.symm.trans e2; injection this with h1 h2; exact congrArg Prod.snd h2
    have even : r' % 2 = 0 := by
      have F := Ce.form
      generalize 128 + 24 * (s % 2) + z = n at hn F
      cases F with
      | store h | mulA h => omega
      | mulC _ h | mulD _ h => exact h
      | load => have := Ce.own.symm.trans e2; simp at this
    have hc : X.H.Cause a e := (C.line Ce la le rfl rfl (nw wa) wa (by omega)).2.1 lt
    refine ⟨t, j', x', it', p', a, s, k', i0, b, oo, b0, rfl, Ua, hx', hp', hj', la, wa, ia, ba, nw wa, hc, C, fun {w j2 x2 it2 q2 k2 n2 o2 xo2 acc2} V DV hx2 lt' hrf => ?_, .inr ⟨k, n0, o, xo, rfl, ht, rfl, hj, lt, last⟩⟩
    have ww := V.writes.1 rfl
    have iw : ¬X.H.IsInit w := by rintro ⟨_, _, h⟩; have := V.thread; simp [Exec.thOf, h] at this
    have lw := (X.ha.wf.rf_wf _ _ _ hrf).2.2.1
    obtain ⟨bw, t3, j3, x3, it3, p3, wr3, -, V', -, K⟩ := write_of_D (t0 := t) B rfl hn iw ww lw
    obtain ⟨h1, rfl, rfl, rfl, rfl, rfl⟩ := V.one V'
    cases h1
    rcases K with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, q3, k3, n3, o3, xo3, acc3, s3, i3, b3, oo3, b4, hx3, -, hj3, hk3, h3, h4, C3⟩
    · cases h
    · cases h
    obtain ⟨-, -, h5, h6⟩ := C3.line Ce lw le rfl rfl (nw ww) ww (by omega)
    rcases Nat.eq_or_lt_of_le (last V hx2 lt') with h | h
    · obtain ⟨⟨i5, h7, h8⟩, -⟩ := h6 h.symm
      exact X.ha.noThinAir e (.head (.inr (.inl ⟨⟨i5, h8, h7⟩, fun h => nw h rfl, ww⟩)) (.single (.inr (.inr ⟨_, hrf⟩))))
    · exact X.ha.not_cause_rf hrf (h5 h)

/-- **Which sums a read of D finds**: a drain's load in split `s` those that the split's last product left, and a product that adds those of the product just before it in its split. -/
theorem sums_source (B : W.Begun) {e w : X.E} {n r0 : Nat} {p : Place} (hn : 128 ≤ n) (U : W.Use e ⟨κ, t⟩ j x it p false) (oe : X.H.obj e = false) (hrf : X.H.rf w (cl ⟨S, κ⟩ t.1 r0 ((W.who ⟨κ, t⟩).base + n)) e) :
    ∃ (v : Thread ⟨S, κ⟩) (j' : Nat) (x' : Tag × Spot) (it' : Item) (p' : Place) (s k' : Nat), v.1 = t.1 ∧ W.Use w ⟨κ, v⟩ j' x' it' p' true ∧ x'.1 = .mulK true (s % 2) k' ∧ p'.data = true ∧ j' + (W.who ⟨κ, v⟩).skip = 7 + (6 * s + 1 + k') ∧
      ((∃ w12 el h last more, x.1 = .drain w12 el (s % 4) h last ∧ p = .tcLd (s % 2) more ∧ j + (W.who ⟨κ, t⟩).skip = 7 + s ∧ k' = 3 ∧ it'.o = 735) ∨
        ∃ k n0 o xo, v = t ∧ x.1 = .mulK true (s % 2) k ∧ p = .mma (s % 2) n0 o xo true ∧ j + (W.who ⟨κ, t⟩).skip = 7 + (6 * s + 1 + k) ∧ W.base ⟨κ, t⟩ j' + it'.o < W.base ⟨κ, t⟩ j + it.o ∧
          ∀ {w : X.E} {j2 : Nat} {x2 : Tag × Spot} {it2 : Item} {q2 k2 n2 o2 xo2 : Nat} {acc2 wr2 : Bool}, W.Use w ⟨κ, t⟩ j2 x2 it2 (.mma q2 n2 o2 xo2 acc2) wr2 → x2.1 = .mulK true q2 k2 → W.base ⟨κ, t⟩ j' + it'.o < W.base ⟨κ, t⟩ j2 + it2.o → W.base ⟨κ, t⟩ j + it.o ≤ W.base ⟨κ, t⟩ j2 + it2.o) := by
  obtain ⟨ww, re, lw, le⟩ := X.ha.wf.rf_wf _ _ _ hrf
  have me : X.H.IsMemOp e := .inl re
  obtain ⟨t1, j1, x1, it1, p1, wr1, hc, U1, D, hits⟩ := W.cells_all re.not_init me le
  obtain ⟨h1, rfl, rfl, rfl, rfl, rfl⟩ := U.one U1
  cases h1
  have be := U.bared B re.not_init me le rfl D hits
  obtain ⟨v, j', x', it', p', a, s, k', i0, b, oo, b0, e2, Ua, hx', hp', hj', la, wa, ia, ba, hae, late, C, after, fin⟩ := sums_ready B hn U D re oe le be hits
  by_cases hwa : w = a
  · subst hwa; exact ⟨v, j', x', it', p', s, k', e2, Ua, hx', hp', hj', fin⟩
  have hco := X.ha.co_of_cause_rf hrf wa la (Ne.symm hwa) hae late
  have iw : ¬X.H.IsInit w := fun i => X.ha.co_cycle hco (X.ha.wf.co_init _ _ i wa ⟨_, lw, la⟩ hwa)
  have hwe : w ≠ e := by rintro rfl; exact absurd (U.writes.2 ww) nofun
  obtain ⟨bw, t2, j2, x2, it2, p2, wr2, c2, U2, D2, K2⟩ := write_of_D (t0 := t) B rfl hn iw ww lw
  rcases K2 with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, q3, k3, n3, o3, xo3, acc3, s3, i3, b3, oo3, b4, hx3, rfl, hj3, hk3, h3, h4, C3⟩
  · exact (X.ha.co_cycle hco (X.ha.co_of_cause ww wa ⟨_, lw, la⟩ hwa (bw.cause ba lw la hwa (granted_before U2 h (.inr ww) lw Ua hp' (.inr wa) la rfl rfl (c2.trans (congrArg Fin.val e2).symm))))).elim
  · refine (X.ha.not_cause_rf hrf (be.cause bw le lw (Ne.symm hwe) (freed_after B U2 h (.inr ww) lw U D ?_ me le rfl rfl c2.symm))).elim
    rcases fin with ⟨_, _, _, _, _, -, rfl, -⟩ | ⟨_, _, _, _, -, -, rfl, -⟩ <;> rfl
  obtain ⟨h5, -, h6, -⟩ := C.line C3 la lw rfl ((congrArg Fin.val e2).trans c2.symm) (Ne.symm hwa) wa (by omega)
  cases h5
  rcases Nat.lt_trichotomy (W.base ⟨κ, v⟩ j' + it'.o) (W.base ⟨κ, v⟩ j2 + it2.o) with h | h | h
  · exact (after U2 D2 hx3 h hrf).elim
  · obtain ⟨rfl, h7⟩ := W.leg_one ⟨κ, v⟩ Ua.tag U2.tag (Tag.item_lt (W.tag_ok _ Ua.tag) Ua.item) (Tag.item_lt (W.tag_ok _ U2.tag) U2.item) h
    obtain rfl := Option.some.inj (Ua.tag.symm.trans U2.tag)
    obtain rfl := Tag.item_one (W.tag_ok _ Ua.tag) Ua.item U2.item h7
    exact ⟨v, j', x', it', _, s, k', e2, U2, hx', rfl, hj', fin⟩
  · exact (X.ha.co_cycle hco (X.ha.co_of_cause ww wa ⟨_, lw, la⟩ hwa (h6 h))).elim

/-- **Every cell that is read holds a number.** -/
theorem cells_fed (B : W.Begun) (κ : Fin S.launches.length) (c r0 n : Nat) : X.H.FedAt (cl ⟨S, κ⟩ c r0 n) := by
  intro e w re ie oe le ww lw
  have me : X.H.IsMemOp e := .inl re
  obtain ⟨t, j, x, it, p, wr, hc, U, D, hits⟩ := W.cells_all ie me le
  have hold : p = .alloc ∨ p = .dealloc → False := fun hp => by
    obtain ⟨-, k, ⟨fp, op⟩, h, ⟨_, _, _, ho, h2⟩, -⟩ := U.held rfl hp me le
    dsimp only at ho; subst ho
    rcases h2 with ⟨_, _, -, rfl⟩ | ⟨_, _, _, -, rfl⟩ <;> simp [Exec.obj, Exec.acc?, h, Op.obj, Upd.obj] at oe
  subst hc
  obtain ⟨hb, r, i2, b2, pos, o2, c2, Ce⟩ := celled B me ie U D le hits (fun h => hold (.inl h)) (fun h => hold (.inr h))
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [Nat.add_sub_cancel_left] at Ce
  rcases Nat.lt_or_ge n 128 with hn | hn
  · exact fed_A B κ t hn r0 re ie oe le ww lw
  have be := U.bared B ie me le rfl D hits
  obtain rfl : wr = false := by
    by_contra h
    have h := Bool.eq_true_of_not_eq_false h
    subst h
    obtain ⟨-, e1, -, -, ⟨f, e2⟩, e3, -⟩ := Ce
    have wa := U.writes.1 rfl
    obtain ⟨fp, op⟩ := b2
    cases e3 <;> cases op <;> simp_all [Exec.Writes, Exec.Reads, Exec.acc?, Op.reads, Op.writes, Op.mapR]
  obtain ⟨v, j', x', it', p', a, s, k', i0, b, oo, b0, e2, Ua, hx', hp', hj', la, wa, ia, ba, hae, late, C, after, fin⟩ := sums_ready B hn U D re oe le be hits
  by_cases hwa : w = a
  · subst hwa; exact .inl (C.num wa)
  by_cases iw : X.H.IsInit w
  · exact .inr (.inr ⟨a, wa, la, X.ha.wf.co_init _ _ iw wa ⟨_, lw, la⟩ hwa, hae, late⟩)
  have hwe : w ≠ e := by rintro rfl; exact absurd (U.writes.2 ww) nofun
  obtain ⟨bw, t2, j2, x2, it2, p2, wr2, c2, U2, D2, K2⟩ := write_of_D (t0 := t) B rfl hn iw ww lw
  rcases K2 with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, q3, k3, n3, o3, xo3, acc3, s3, i3, b3, oo3, b4, hx3, rfl, hj3, hk3, h3, h4, C3⟩
  · exact .inr (.inr ⟨a, wa, la, X.ha.co_of_cause ww wa ⟨_, lw, la⟩ hwa (bw.cause ba lw la hwa (granted_before U2 h (.inr ww) lw Ua hp' (.inr wa) la rfl rfl (c2.trans (congrArg Fin.val e2).symm))), hae, late⟩)
  · refine .inr (.inl (be.cause bw le lw (Ne.symm hwe) (freed_after B U2 h (.inr ww) lw U D ?_ me le rfl rfl c2.symm)))
    rcases fin with ⟨_, _, _, _, _, -, rfl, -⟩ | ⟨_, _, _, _, -, -, rfl, -⟩ <;> rfl
  · exact .inl (C3.num ww)
end Ways
end Lachesis.MegaMhc
