import Kernels.MegaMhc.Products
import Kernels.MegaMhc.SumNums

/-! # The products of a split: their text, and what each does

A leg of warp 2 has 32 products, in the order of `Product`: eight times eight positions of the hidden block, and four routes for each. -/

namespace Lachesis.MegaMhc
open Front Flow Exec

/-- Where in its leg product `m` is. -/
def prodO (m : Nat) : Nat := [31, 50, 69, 88, 123, 142, 161, 180, 215, 234, 253, 272, 307, 326, 345, 364, 399, 418, 437, 456, 492, 511, 530, 549, 585, 604, 623, 642, 678, 697, 716, 735].getD m 0
/-- What product `m` of hidden block `k` of a split is: eight columns of A, a box of the weights and where in it. -/
def prodAt (q k m : Nat) : Place := .mma q (m % 16) (163840 + 24576 * (k % 2) + 12288 * (m / 16)) (32 * (m / 4 % 4) + 3072 * (m % 4)) (!(Nat.beq k 0 && Nat.beq m 0))

def prodRow (q k m : Nat) : Nat × Nat × Nat × Nat × Nat × Bool := (prodO m, q, m % 16, 163840 + 24576 * (k % 2) + 12288 * (m / 16), 32 * (m / 4 % 4) + 3072 * (m % 4), !(Nat.beq k 0 && Nat.beq m 0))
noncomputable def prods (t : Tag) : List (Nat × Nat × Nat × Nat × Nat × Bool) := t.log.items.filterMap fun it => match it.place with | some (.mma q n o x acc) => some (it.o, q, n, o, x, acc) | _ => none

set_option maxRecDepth 100000 in
private theorem prods_all : (Tag.all.all fun t => match t with
    | .mulK true q k => decide (prods t = (List.range 32).map (prodRow q k)) && Nat.ble 736 t.log.len
    | _ => true) = true := by decide +kernel

section
variable {t : Tag} {q k : Nat}
theorem Tag.prods_eq (h : t.ok = true) (ht : t = .mulK true q k) : prods t = (List.range 32).map (prodRow q k) ∧ 736 ≤ t.log.len := by
  have T := List.all_eq_true.1 prods_all _ (Tag.mem_all _ h)
  subst ht
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at T
  exact T
theorem mem_prods {it : Item} (hit : it ∈ t.log.items) {q' n o x : Nat} {acc : Bool} (hp : it.place = some (.mma q' n o x acc)) : (it.o, q', n, o, x, acc) ∈ prods t :=
  List.mem_filterMap.2 ⟨it, hit, by rw [hp]⟩
/-- Product `m` is there, -/
theorem Tag.prod_item (h : t.ok = true) (ht : t = .mulK true q k) {m : Nat} (hm : m < 32) : ∃ it ∈ t.log.items, it.o = prodO m ∧ it.place = some (prodAt q k m) := by
  have : prodRow q k m ∈ (List.range 32).map (prodRow q k) := List.mem_map.2 ⟨m, List.mem_range.2 hm, rfl⟩
  rw [← (Tag.prods_eq h ht).1] at this
  obtain ⟨it, hit, h1⟩ := List.mem_filterMap.1 this
  refine ⟨it, hit, ?_⟩
  split at h1
  · next h2 =>
    have h1 := Option.some.inj h1
    simp only [prodRow, Prod.mk.injEq] at h1
    obtain ⟨h3, rfl, rfl, rfl, rfl, rfl⟩ := h1
    exact ⟨h3, h2⟩
  · cases h1
/-- and there are no others. -/
theorem Tag.prod_of (h : t.ok = true) (ht : t = .mulK true q k) {it : Item} (hit : it ∈ t.log.items) {q' n o x : Nat} {acc : Bool} (hp : it.place = some (.mma q' n o x acc)) : ∃ m < 32, it.o = prodO m ∧ it.place = some (prodAt q k m) := by
  have h1 := mem_prods hit hp
  rw [(Tag.prods_eq h ht).1] at h1
  obtain ⟨m, hm, h2⟩ := List.mem_map.1 h1
  simp only [prodRow, Prod.mk.injEq] at h2
  obtain ⟨h3, rfl, rfl, rfl, rfl, rfl⟩ := h2
  exact ⟨m, List.mem_range.1 hm, h3.symm, hp⟩
end
private theorem prodO_all : ((List.range 32).all fun m => ((List.range 32).all fun m' => decide (prodO m < prodO m' ↔ m < m')) && decide (mIn (m / 4) < prodO m ∧ prodO m < mOut (m / 4) ∧ prodO m ≤ 735)) = true := by decide +kernel
theorem prodO_lt {m m' : Nat} (h : m < 32) (h' : m' < 32) : prodO m < prodO m' ↔ m < m' := by
  have T := List.all_eq_true.1 prodO_all m (List.mem_range.2 h)
  rw [Bool.and_eq_true] at T
  simpa using List.all_eq_true.1 T.1 m' (List.mem_range.2 h')
theorem prodO_in {m : Nat} (h : m < 32) : mIn (m / 4) < prodO m ∧ prodO m < mOut (m / 4) ∧ prodO m ≤ 735 := by
  have T := List.all_eq_true.1 prodO_all m (List.mem_range.2 h)
  rw [Bool.and_eq_true] at T
  simpa using T.2

set_option maxRecDepth 100000 in
private theorem puts_all : (Tag.all.all fun t => match t with
    | .postK g _ _ _ => t.log.items.all fun it => match it.place with
      | some (.tcSt _) => (List.range 4).all fun r => !(Nat.blt (aIn g r) it.o && Nat.blt it.o (aWait g r)) || (t.log.nth (fun | .tcSt .. => true | _ => false) r).elim false fun it' => decide (it' = it)
      | _ => true
    | _ => true) = true := by decide +kernel
/-- What Post's store of turn `r` puts in Tensor Memory. -/
theorem Tag.tcPut_eq {t : Tag} (h : t.ok = true) {g q k : Nat} {el : Bool} (ht : t = .postK g el q k) {it : Item} (hit : it ∈ t.log.items) {m r : Nat} (hp : it.place = some (.tcSt m)) (hr : r < 4) (hi : aIn g r < it.o ∧ it.o < aWait g r) (i : Nat) :
    t.log.tcPut r i = it.args.getD i (.lit 0) := by
  have T := List.all_eq_true.1 puts_all _ (Tag.mem_all _ h)
  rw [ht] at T
  dsimp only at T
  have T := List.all_eq_true.1 T it (ht ▸ hit)
  rw [hp] at T
  have T := List.all_eq_true.1 T r (List.mem_range.2 hr)
  rw [Nat.blt_eq.mpr hi.1, Nat.blt_eq.mpr hi.2, Bool.and_self, Bool.not_true, Bool.false_or, ← ht] at T
  unfold Log.tcPut
  cases hz : t.log.nth (fun | .tcSt .. => true | _ => false) r with
  | none => rw [hz] at T; cases T
  | some z =>
    rw [hz] at T; obtain rfl := of_decide_eq_true T
    exact congrArg (fun z : Option Item => z.elim (.lit 0) fun it => it.args.getD i (.lit 0)) hz

set_option maxRecDepth 100000 in
private theorem drainLoads_all : (Tag.all.all fun t => match t with
    | .drain _ _ q _ _ => [true, false].all fun more => (t.log.step (if more then 3599 else 3597) 0).elim false fun it => match it.place with | some (.tcLd q' more') => Nat.beq q' (q % 2) && (more' == more) | _ => false
    | _ => true) = true := by decide +kernel
/-- A draining lane's two loads. -/
theorem Tag.drain_loads {t : Tag} (h : t.ok = true) {w12 el hf last : Bool} {q : Nat} (ht : t = .drain w12 el q hf last) (more : Bool) : ∃ it ∈ t.log.items, it.place = some (.tcLd (q % 2) more) ∧ ∀ k, t.log.at (if more then 3599 else 3597) 0 k = told it.o k := by
  have T := List.all_eq_true.1 drainLoads_all _ (Tag.mem_all _ h)
  rw [ht] at T
  have T := List.all_eq_true.1 T more (by cases more <;> decide)
  rw [← ht] at T
  unfold Log.at
  generalize hz : t.log.step _ 0 = z at T ⊢
  cases z with
  | none => cases T
  | some it =>
    refine ⟨it, List.mem_of_mem_filter (List.mem_of_getElem? hz), ?_, fun _ => rfl⟩
    dsimp only [Option.elim] at T
    split at T
    · next h1 => rw [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at T; rw [h1, T.1, T.2]
    · cases T

/-! ## What the steps do -/

section
variable {k : Job} {t : Thread k} (h : Setup k) {ρ : Valuation} {w L d B : Nat} {s s' : State} {i : Instr Nat} {as : List Term} {r : StepOut Loc}
include h

/-- **A product at its place.** -/
theorem mma_rec (n : Nums k t ρ w L d B) (A : At (env k t) s i (as.map (Term.eval ρ)) r s') {q r' o x : Nat} {acc : Bool} (hp : place i as = some (.mma q r' o x acc)) :
    ∃ (u : Nat → Val) (V : Nat), r = ⟨[[.issue (.mma (B + 128 + 24 * q) (64, 24) false)]],
        [[⟨rowsOf k t.1 0 (B + 8 * r') 8, .read .weak (.feed .tmem) (u 0)⟩, ⟨(List.range 768).map fun v => MegaMhc.sm k t.1 (put .fn o (x + 128 * (v / 32) + v % 32)), .read .weak (.feed .src) (u 1)⟩] ++
          (if acc then [⟨rowsOf k t.1 0 (B + 128 + 24 * q) 24, .read .weak (.feed .acc) (u 2)⟩] else []) ++ [⟨rowsOf k t.1 0 (B + 128 + 24 * q) 24, .write .weak V⟩]]⟩ ∧
      ∀ R < 64, ∀ M < 24, ∃ z < 2 ^ 32, (Val.num V).part 32 (24 * R + M) = some z ∧ ∀ (xs ys : Nat → Nat) (c : Nat), (∀ i < 8, (u 0).part 32 (8 * R + i) = some (xs i)) → (∀ i < 8, (u 1).part 32 (8 * M + i) = some (ys i)) →
        (if acc then (u 2).part 32 (24 * R + M) else some 0) = some c →
          ∀ y, Numerics.dot core Numerics.blackwell [] [] ⟨(List.range 8).map xs, Numerics.operand_length⟩ ⟨(List.range 8).map ys, Numerics.operand_length⟩ c = some y → z = y := by
  unfold place at hp
  split at hp
  · cases hp
  split at hp
  · cases hp
  · obtain ⟨⟨o, r0⟩, -, h2⟩ := Option.bind_eq_some_iff.1 hp; dsimp only at h2; split at h2 <;> cases h2
  · obtain ⟨⟨o, r0⟩, -, h2⟩ := Option.bind_eq_some_iff.1 hp; dsimp only at h2; split at h2 <;> cases h2
  · split at hp <;> cases hp
  · cases hp
  · cases hp
  · split at hp
    · obtain ⟨⟨i', b⟩, -, h2⟩ := Option.bind_eq_some_iff.1 hp
      dsimp only at h2
      split at h2
      · obtain ⟨_, -, h3⟩ := Option.map_eq_some_iff.1 h2; cases h3
      · cases h2
    · obtain ⟨⟨i', b⟩, -, h2⟩ := Option.bind_eq_some_iff.1 hp
      dsimp only at h2
      split at h2
      · obtain ⟨_, -, h3⟩ := Option.map_eq_some_iff.1 h2; cases h3
      · cases h2
    · dsimp only at hp
      split at hp
      · next hc =>
        rename_i D a y en _ _
        obtain ⟨q, hq, h2⟩ := Option.bind_eq_some_iff.1 hp
        obtain ⟨r, hr, h3⟩ := Option.map_eq_some_iff.1 h2
        cases h3
        have e1 : colD q = D := by simpa using List.find?_some hq
        have e2 : colA r' = a := by simpa using List.find?_some hr
        replace hq := List.mem_range.1 (List.mem_of_find?_eq_some hq)
        replace hr := List.mem_range.1 (List.mem_of_find?_eq_some hr)
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
        obtain ⟨hy, hx, hx', ho⟩ := hc
        clear hp h2
        replace hy : y = 4611756662049472512 + _ / 16 := Term.lit.inj (Option.some.inj hy)
        generalize h4 : (16 * (y - 4611756662049472512) - 1024 - 163840) = z at *
        subst e1 e2
        simp only [List.map_cons, List.map_nil, show ∀ n, (Term.lit n).eval ρ = n from fun _ => rfl] at A
        rw [hy, colD_eval n hq, colA_eval n hr] at A
        have hB := n.base.2
        obtain ⟨u, V, e, H⟩ := At.mma h A (.inl rfl) (by omega) (by omega) (by omega) hx (by simp only [smBytes]; omega)
        refine ⟨u, V, e.trans ?_, fun R hR M hM => ?_⟩
        · by_cases he : en = 0 <;> simp [he]
        · obtain ⟨z, h1, h2, h3⟩ := H R hR M hM
          exact ⟨z, h1, h2, fun xs ys c g1 g2 g3 => h3 xs ys c g1 g2 (by by_cases he : en = 0 <;> simpa [he] using g3)⟩
      · cases hp
    · split at hp
      · obtain ⟨_, -, h1⟩ := Option.map_eq_some_iff.1 hp; cases h1
      · cases hp
    · split at hp
      · obtain ⟨_, -, h1⟩ := Option.map_eq_some_iff.1 hp; cases h1
      · cases hp
    · cases hp
    · cases hp
    · cases hp
/-- **A store of sixteen words**, what its operands are. -/
theorem tcSt_rec (n : Nums k t ρ w L d B) (A : At (env k t) s i (as.map (Term.eval ρ)) r s') {m : Nat} (hp : place i as = some (.tcSt m)) :
    r.unit = [(List.range 16).map fun j => ⟨[cellOf k t (32 * (w % 4)) (B + 32 * m) j], .write .weak ((as.getD (j + 1) (.lit 0)).eval ρ % 2 ^ 32)⟩] := by
  unfold place at hp
  split at hp
  · cases hp
  split at hp
  · cases hp
  · obtain ⟨⟨o, r0⟩, -, h2⟩ := Option.bind_eq_some_iff.1 hp; dsimp only at h2; split at h2 <;> cases h2
  · obtain ⟨⟨o, r0⟩, -, h2⟩ := Option.bind_eq_some_iff.1 hp; dsimp only at h2; split at h2 <;> cases h2
  · split at hp <;> cases hp
  · cases hp
  · cases hp
  · split at hp
    · obtain ⟨⟨i', b⟩, -, h2⟩ := Option.bind_eq_some_iff.1 hp
      dsimp only at h2
      split at h2
      · obtain ⟨_, -, h3⟩ := Option.map_eq_some_iff.1 h2; cases h3
      · cases h2
    · obtain ⟨⟨i', b⟩, -, h2⟩ := Option.bind_eq_some_iff.1 hp
      dsimp only at h2
      split at h2
      · obtain ⟨_, -, h3⟩ := Option.map_eq_some_iff.1 h2; cases h3
      · cases h2
    · dsimp only at hp
      split at hp
      · obtain ⟨_, -, h2⟩ := Option.bind_eq_some_iff.1 hp
        obtain ⟨_, -, h3⟩ := Option.map_eq_some_iff.1 h2; cases h3
      · cases hp
    · split at hp
      · next hx =>
        obtain ⟨m, hm, h1⟩ := Option.map_eq_some_iff.1 hp
        cases h1
        have hc := List.find?_some hm
        have hm := List.mem_range.1 (List.mem_of_find?_eq_some hm)
        rw [← of_decide_eq_true hc, List.map_cons, colS_eval n hm] at A
        have hB := n.base.2; have := n.lane.2; have := n.tid
        have hl := vals_length (vals_cons.1 A.args).2
        obtain ⟨r0, e, M⟩ := At.tcSt h A (by rw [hx]; exact ⟨⟨by omega, by omega⟩, by omega⟩)
        rw [e]
        rename_i as' _
        rw [hx, List.length_map] at hl
        refine congrArg (fun l => [l]) (List.ext_getElem? fun j => ?_)
        rw [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_map, List.getElem?_map]
        by_cases hj : j < 16
        · rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by simpa using hj)]
          simp [List.getD, hl, hj]
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simpa using hj)]; rfl
      · cases hp
    · split at hp
      · obtain ⟨_, -, h1⟩ := Option.map_eq_some_iff.1 hp; cases h1
      · cases hp
    · cases hp
    · cases hp
    · cases hp

/-- **A load of Tensor Memory**, where the warp's lanes agree on it. -/
theorem tcLd_rec (n : Nums k t ρ w L d B) (A : At (env k t) s i (as.map (Term.eval ρ)) r s') {q : Nat} {more : Bool} (hp : place i as = some (.tcLd q more)) (hc : ∀ st ∈ r.own, Ev.fail ∉ st) :
    ∃ (u : Nat → Val) (p : Nat → Nat), r.own[0]? = some [.issue .tcLd] ∧ r.unit = [(List.range (if more then 4 else 8)).map fun j => ⟨[cellOf k t (32 * (w % 4)) (B + 128 + 24 * q + if more then 16 else 0) j], .read .weak (.feed .tmem) (u j)⟩] ∧
      ∀ j < (if more then 4 else 8), ∃ d, i.dsts[j]? = some d ∧ s'.regs d = some ((u j).loaded 4 (p j)) := by
  unfold place at hp
  split at hp
  · cases hp
  split at hp
  · cases hp
  · obtain ⟨⟨o, r0⟩, -, h2⟩ := Option.bind_eq_some_iff.1 hp; dsimp only at h2; split at h2 <;> cases h2
  · obtain ⟨⟨o, r0⟩, -, h2⟩ := Option.bind_eq_some_iff.1 hp; dsimp only at h2; split at h2 <;> cases h2
  · split at hp <;> cases hp
  · cases hp
  · cases hp
  · split at hp
    · obtain ⟨⟨i', b⟩, -, h2⟩ := Option.bind_eq_some_iff.1 hp
      dsimp only at h2
      split at h2
      · obtain ⟨_, -, h3⟩ := Option.map_eq_some_iff.1 h2; cases h3
      · cases h2
    · obtain ⟨⟨i', b⟩, -, h2⟩ := Option.bind_eq_some_iff.1 hp
      dsimp only at h2
      split at h2
      · obtain ⟨_, -, h3⟩ := Option.map_eq_some_iff.1 h2; cases h3
      · cases h2
    · dsimp only at hp
      split at hp
      · obtain ⟨_, -, h2⟩ := Option.bind_eq_some_iff.1 hp
        obtain ⟨_, -, h3⟩ := Option.map_eq_some_iff.1 h2; cases h3
      · cases hp
    · split at hp
      · obtain ⟨_, -, h1⟩ := Option.map_eq_some_iff.1 hp; cases h1
      · cases hp
    · split at hp
      · next hx =>
        rename_i ds _ _ _ _
        obtain ⟨m, hm, h1⟩ := Option.map_eq_some_iff.1 hp
        cases h1
        have hf := List.find?_some hm
        have hm := List.mem_range.1 (List.mem_of_find?_eq_some hm)
        rw [← of_decide_eq_true hf, List.map_singleton, colL_eval n hm] at A
        have hB := n.base.2; have := n.lane.2; have := n.tid
        obtain ⟨u, p, r0, e, -, ins, ⟨-, _, _, _, -, -, H⟩ | ⟨-, e0⟩⟩ := At.tcLd h A hx.2 (by rcases hx.1 with h | h <;> simp only [h] <;> exact ⟨⟨by omega, by omega⟩, by simp <;> omega⟩)
        · refine ⟨u, p, by rw [e]; rfl, ?_, fun j hj => ?_⟩
          · rw [e]; rcases hx.1 with h | h <;> simp [h]
          · have hj : j < ds.length := by rcases hx.1 with h | h <;> simpa [h] using hj
            exact ⟨_, by simp [Instr.dsts, List.getElem?_eq_getElem hj], H j _ (List.getElem?_eq_getElem hj)⟩
        · rw [e, e0] at hc
          exact (hc [.fail] (by simp [missed]) (by simp)).elim
      · cases hp
    · cases hp
    · cases hp
    · cases hp
end
end Lachesis.MegaMhc
