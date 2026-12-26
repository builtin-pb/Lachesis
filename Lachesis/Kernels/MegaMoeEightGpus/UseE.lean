import Kernels.MegaMoeEightGpus.UseR
import Kernels.MegaMoeEightGpus.PlainU

/-! # Whose bytes an access of a kernel touches, and where, if its threads were told right -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- The copies out of global memory: a row, half a row of results, or a tile through a map. -/
def loadOk (p : Nat) (src : Src Nat) (sz : Span Nat) : Bool := match sz with
  | .bytes n => Nat.beq p 5892 || Nat.beq p 6047 || Nat.beq p 680 && ((rd (bankAt 680) n).any fun t => sameT t (.lit 7168)) && (rd (bankAt 680) src).any fun t => (rngAt (knownAt facts (ranges ++ owed) 680) 680 [] t).any fun r => r.le ⟨4, 165449472, 180122368, 1, 0⟩
  | .tile _ => (rd (bankAt p) src).any fun t => (mapT t).isSome
  | _ => false
theorem loads_ok : ((List.range len).all fun p => match line p with | (_, .cpBulk .cluster (.sp .global) _ src sz _ _ _) => Nat.blt p 6503 && loadOk p src sz | (_, .cpBulk (.sp .global) sw _ _ _ mb _ _) => !glob sw && mb.isNone | (_, .cpBulk ..) => false | _ => true) = true := by decide +kernel

/-- What a copy at line `p` reads of a buffer: a peer's row, a half row of the rank's own results, or of a map's tile. -/
def ReadAt (k : Job) (C : Calls) (p n : Nat) : Prop :=
  p = 680 ∧ (∃ q < 8, ∃ z, n = C.buffer k.r q + z ∧ 165449472 ≤ z ∧ z < 180129536) ∨ (p = 5892 ∨ p = 6047) ∧ (∃ z, n = C.buffer k.r k.r + z ∧ 1965103872 ≤ z ∧ z < At.size) ∨ InMap k C n

theorem tail_num {p h n j : Nat} (hp : p ≤ 6) (hn : n ≤ 17280) (hh : h < 2 * n) (hj : j < 7168) : 1965103872 ≤ 1965103872 + 247726080 * p + 7168 * h + j ∧ 1965103872 + 247726080 * p + 7168 * h + j < 3699186432 := by omega

/-- A row's copy adds its bytes to the address given. -/
theorem copies_bytes {ev : Env Nat Loc} {s : State} {dw sw : Win} {vd vs : Nat} {M : Option Tmap} {n : Src Nat} {ps : List (Option Nat × Nat)} (h : ev.copies s dw sw vd vs M (.bytes n) = some ps) {x : Nat} (hn : s.val ev n = some x) : ∀ p ∈ ps, ∃ j < x % 2 ^ 32, p = (some (vs + j), vd + j) := by
  simp only [Env.copies] at h
  obtain ⟨y, hy, h⟩ := bind_iff.1 h
  rw [hn] at hy; cases hy
  obtain ⟨_, -, h⟩ := bind_iff.1 h
  cases h
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
  exact ⟨j, List.mem_range.1 hj, rfl⟩
theorem copies_tile {ev : Env Nat Loc} {s : State} {dw : Win} {vd vs : Nat} {M : Option Tmap} {bs : List (List (Src Nat))} {ps : List (Option Nat × Nat)} (h : ev.copies s dw (.sp .global) vd vs M (.tile bs) = some ps) : ∃ m, M = some m ∧ ∀ p ∈ ps, ∀ g, p.1 = some g → m.base ≤ g ∧ g < m.base + m.extent := by
  simp only [Env.copies] at h
  obtain ⟨_, -, h⟩ := bind_iff.1 h
  obtain ⟨m, hm, h⟩ := bind_iff.1 h
  obtain ⟨_, -, h⟩ := bind_iff.1 h
  rw [ite_eq_left trivial] at h
  obtain ⟨_, -, h⟩ := bind_iff.1 h
  exact ⟨m, hm, rows_ext h⟩

/-- The memory of the launch's own tensor `x`. -/
def tensorMem (k : Job) (x : Arr) : Nat := MegaMoeEightGpus.own (kernel k.j k.r) x.nth
theorem tensor_alloc (h : Setup k C) (x : Arr) : ∃ A, k.ℓ.allocs[8 + x.nth]? = some A ∧ x.addr k.g = A.base ∧ A.size = x.size k.rows := by
  have ht := congrArg (·[8 + x.nth]?) h.host.tensors
  have key : (arrs.map (Arr.size k.rows))[x.nth]? = some (x.size k.rows) := by cases x <;> rfl
  rw [List.getElem?_append_right (by simp)] at ht
  simp only [List.getElem?_map, List.length_replicate, Nat.add_sub_cancel_left] at ht
  rw [List.getElem?_map] at key
  rw [key] at ht
  obtain ⟨B, hB, hs⟩ := Option.map_eq_some_iff.1 ht
  exact ⟨B, hB, by unfold Arr.addr base; rw [hB]; rfl, hs⟩
theorem tensor_mem (h : Setup k C) (x : Arr) : k.g.memory (8 + x.nth) = tensorMem k x := by
  rw [h.host.memories (8 + x.nth) (by cases x <;> decide), ite_eq_right (by omega), Nat.add_sub_cancel_left]; rfl

theorem tensor_inj {x y : Arr} (h : tensorMem k x = tensorMem k y) : x = y := by
  have : x.nth = y.nth := by unfold tensorMem MegaMoeEightGpus.own at h; omega
  revert this; cases x <;> cases y <;> decide
theorem tensor_ne {x : Arr} {q : Nat} (hq : q < 8) : tensorMem k x ≠ q := by unfold tensorMem MegaMoeEightGpus.own; omega

namespace World
/-- **What a copy reads there.** -/
theorem copy_read (F : Tails W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (T : Told' W t i) {dst src : Src Nat} {sz : Span Nat} {mb : Option (Src Nat)} (hl : line (W.pc t i) = (none, .cpBulk .cluster (.sp .global) dst src sz mb none false)) {fp : List Loc} (hf : LoadFrom (env k t) (W.st t i) dst src sz fp) {l : Loc} (h : l ∈ fp) :
    ∃ n, (env k t).locate (.sp .global) 1 n = some l ∧ ReadAt k C (W.pc t i) n := by
  obtain ⟨vd, vs, ps, hvd, hvs, hps, hf⟩ := hf
  obtain ⟨p, hpp, n, hn, hloc⟩ := hf l h
  refine ⟨n, hloc, ?_⟩
  have N := W.nx (List.getElem?_eq_getElem hi)
  have ok := List.all_eq_true.1 loads_ok _ (List.mem_range.2 N.lt)
  rw [show (W.st t i).pc = W.pc t i from rfl, hl] at ok
  simp only [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at ok
  obtain ⟨hlt, ok⟩ := ok
  cases sz with
  | im2col cs os => cases ok
  | tile bs =>
    obtain ⟨m, hm, h1⟩ := copies_tile hps
    obtain ⟨h2, h3⟩ := h1 p hpp n hn
    exact .inr (.inr (placed_where W.set (tmap_placed W.set hm) h2 h3))
  | bytes x =>
    by_cases ht : W.pc t i = 5892 ∨ W.pc t i = 6047
    · obtain ⟨⟨x', hx', hv⟩, q, hq, h', hh, h2⟩ := F hi hp ht hl
      cases hx'
      obtain ⟨j, hj, rfl⟩ := copies_bytes hps hv p hpp
      cases hn
      rw [hvs] at h2
      have hr := W.set.host.rows
      obtain ⟨h3, h4⟩ := tail_num hq (by omega : k.rows ≤ 17280) hh hj
      exact .inr (.inl ⟨ht, 1965103872 + 247726080 * q + 7168 * h' + j, by rw [Option.some.inj h2]; omega, h3, h4⟩)
    · simp only [loadOk, Bool.or_eq_true, Bool.and_eq_true, beq_dec, decide_eq_true_eq] at ok
      obtain ⟨⟨h680, h1⟩, h2⟩ : (W.pc t i = 680 ∧ _) ∧ _ := by
        rcases ok with (h | h) | h
        · exact absurd (.inl h) ht
        · exact absurd (.inr h) ht
        · exact h
      obtain ⟨t1, h3, h4⟩ := (Option.any_eq_true _ _).1 h1
      obtain ⟨t2, h5, h6⟩ := (Option.any_eq_true _ _).1 h2
      obtain ⟨r, h7, h8⟩ := (Option.any_eq_true _ _).1 h6
      have e1 := rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 680 from h680]; exact h3)
      have e2 := rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 680 from h680]; exact h5)
      rw [sameT_eq h4] at e1
      rw [hvs] at e2
      obtain ⟨j, hj, rfl⟩ := copies_bytes hps e1 p hpp
      cases hn
      have hj : j < 7168 := hj
      have K := known_at hi hp T.owed ⟨by omega, hlt⟩
      rw [h680] at K
      obtain ⟨q, hq, -, z, h9, h10, h11⟩ := site_of (n := 7168) (lo := 165449472) (hi := 180129536) (by decide) (.inr rfl) W.set (le_ok (K.at_ (starts_ok W t) (by simp) h7) h8)
      exact .inl ⟨h680, q, hq, z + j, by rw [Option.some.inj e2, h9, Nat.add_assoc], by omega, by omega⟩

/-- **Which bytes of global memory a kernel touches**, and by what. -/
inductive Touches (W : World k C) (e : W.E) (m o : Nat) : Prop
  /-- a thread's own access, in a buffer between the offsets of its line; -/
  | tap (t : Thread k) (i j : Nat) (a : Access Loc Empty .thread) (L : Lands W e m o t i j a) (h8 : m < 8) (ho : o < At.size) (site : At_ k allL (W.pc t i) m o)
  /-- a store of the output; -/
  | out (t : Thread k) (i j : Nat) (a : Access Loc Empty .thread) (L : Lands W e m o t i j a) (hm : m = tensorMem k .output) (hp : W.pc t i ∈ outLs)
  /-- a copy's read; -/
  | load (t : Thread k) (i : Nat) (i0 : W.E) (b : Access Loc W.E .unit) (c : AsyncOp) (ev : W.H.ev e = .unit i0 b) (ev0 : W.H.ev i0 = .own t (t, i) 0 (.issue c)) (lt : i < (W.runs t).length) (hp : W.Past t i) (ln : copyG (line (W.pc t i)).2 = true) (hr : ∃ v, b.op = .read .weak (.feed .src) v)
      (site : W.pc t i = 680 ∧ m < 8 ∧ 165449472 ≤ o ∧ o < 180129536 ∨ (W.pc t i = 5892 ∨ W.pc t i = 6047) ∧ m = k.r ∧ 1965103872 ≤ o ∧ o < At.size ∨ m = k.r ∧ (At.token ≤ o ∧ o < At.sharedInner ∨ 325393152 ≤ o ∧ o < 1965103872) ∨ ∃ x : Arr, x ≠ .output ∧ m = tensorMem k x)
  /-- a copy's write. -/
  | store (i0 : W.E) (b : Access Loc W.E .unit) (ev : W.H.ev e = .unit i0 b) (hw : W.H.Writes e) (hm : m = k.r) (site : 391748352 ≤ o ∧ o < 1272552192 ∨ 325393152 ≤ o ∧ o < 378477312 ∨ 1493244672 ≤ o ∧ o < 1870732032)

theorem touches (F : Tails W) (T : ∀ (t : Thread k) i, i < (W.runs t).length → W.Past t i → Told' W t i) {e : W.E} (hM : W.Mine e) (hmo : W.H.IsMemOp e) {m o : Nat} (hl : W.H.In e (none, .heap m o)) : Touches W e m o := by
  rcases lands hM hmo hl with ⟨t, i, j, a, L⟩ | ⟨t, i, L⟩
  · obtain ⟨y, hy, v, j', hv, hj, ha⟩ := L.at_
    have hg : tapG (line (W.pc t i)).2 = true := by
      have := List.all_eq_true.1 taps_tap _ (List.mem_range.2 (W.nx (List.getElem?_eq_getElem L.lt)).lt)
      rw [Bool.or_eq_true] at this
      exact this.resolve_left fun h => by rw [List.isEmpty_iff] at h; rw [show line (W.pc t i) = line (W.st t i).pc from rfl, h] at hy; cases hy
    rcases tap_where L.lt L.past (T t i L.lt L.past) hg hy hv with ⟨x, hx, h1, h2, q, hq, h3, z, rfl, h4, h5⟩ | ⟨h1, h2, n, hn, rfl⟩
    · obtain ⟨rfl, rfl⟩ := ha.same W.set hq (Nat.add_assoc ..) (by omega)
      exact .tap t i j a L hq (by omega) ⟨x, hx, h1, h3, by omega, by omega⟩
    · obtain ⟨B, hB, h3, h4, -⟩ := out_alloc W
      have h5 := (ha.alloc W.set hB (by omega) (by omega)).1
      rw [W.set.host.memories 8 (by decide)] at h5
      exact .out t i j a L (h5.trans (ite_eq_right (by decide))) h1
  · rcases W.reaches hM hmo hl with ⟨_, _, _, _, _, _, ev, _⟩ | ⟨t', i', i0, b, c, dst, src, sz, mb, ev, ev0, -, lt, hp, ln, shape, src_, all, fp⟩ | ⟨t', i', i0, b, c, q, un, rc, dst, src, sz, ev, ev0, -, -, -, -, -, -, shape, -, -⟩
    · obtain ⟨i0, a, x, h, -⟩ := L.ev
      rw [h] at ev; cases ev
    · have hin := hl
      unfold Exec.In at hin
      rw [fp] at hin
      obtain ⟨l, h1, h2⟩ := List.mem_map.1 hin
      obtain ⟨a, o', rfl⟩ := all l h1
      rw [k.byte_heap] at h2
      obtain ⟨n, h3, h4⟩ := copy_read F lt hp (T t' i' lt hp) ln src_ h1
      have ha := Addr.of (locate_heap h3).2
      obtain ⟨rfl, rfl⟩ : k.g.memory a = m ∧ o' = o := by cases h2; exact ⟨rfl, rfl⟩
      refine .load t' i' i0 b c ev ev0 lt hp (by rw [ln]; rfl) shape ?_
      rcases h4 with ⟨h5, q, hq, z, rfl, h6, h7⟩ | ⟨h5, z, rfl, h6, h7⟩ | ⟨z, rfl, h6⟩ | ⟨x, hx, j, hj, rfl⟩
      · obtain ⟨h8, rfl⟩ := ha.same W.set hq rfl (by unfold At.size; omega)
        exact .inl ⟨h5, by omega, h6, h7⟩
      · obtain ⟨h8, rfl⟩ := ha.same W.set W.set.gpu rfl h7
        exact .inr (.inl ⟨h5, h8, h6, h7⟩)
      · obtain ⟨h8, rfl⟩ := ha.same W.set W.set.gpu rfl (by unfold At.size; unfold At.token At.sharedInner at h6; omega)
        exact .inr (.inr (.inl ⟨h8, h6⟩))
      · obtain ⟨A, hA, h8, h9⟩ := tensor_alloc W.set x
        have h10 := (ha.alloc W.set hA (by omega) (by omega)).1
        exact .inr (.inr (.inr ⟨x, hx, h10.trans (tensor_mem W.set x)⟩))
    · have hw : W.H.Writes e := by
        obtain ⟨f, op⟩ := b
        simp only at shape; subst shape
        simp [Exec.Writes, Exec.acc?, ev, Op.writes]
      obtain ⟨h1, h2⟩ := copy_writes hw L
      exact .store i0 b ev hw h1 h2
end World
end Lachesis.MegaMoeEightGpus
