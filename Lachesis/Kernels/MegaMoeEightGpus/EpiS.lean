import Kernels.MegaMoeEightGpus.Stm
import Kernels.MegaMoeEightGpus.Site
import Kernels.MegaMoeEightGpus.Hits
import Kernels.MegaMoeEightGpus.Smsp

/-! # What a store, a load and a transposed store of shared memory record, access by access -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t : Thread k}

/-- `w` bytes of block `c`'s shared array from `o` on. -/
def piece (k : Job) (c o w : Nat) : List Loc := (List.range w).map fun q => sm k c (o + q)
theorem mem_piece {c o w c' x : Nat} : sm k c' x ∈ piece k c o w ↔ c' = c ∧ o ≤ x ∧ x < o + w := by
  unfold piece; rw [List.mem_map]
  constructor
  · rintro ⟨q, h1, h2⟩; obtain ⟨rfl, rfl⟩ := sm_inj h2; have := List.mem_range.1 h1; exact ⟨rfl, by omega, by omega⟩
  · rintro ⟨rfl, h1, h2⟩; exact ⟨x - o, List.mem_range.2 (by omega), by rw [show o + (x - o) = x by omega]⟩

/-- A store of a number (`true`), or a load. -/
def Does (st : Bool) (x : Op Empty .thread) : Prop := (st = true ∧ ∃ y, x = .write .weak y) ∨ (st = false ∧ ∃ v, x = .read .weak .ret v)
/-- **Stage `j` of record `i` has `m` accesses**, the `n`-th of `w` bytes from `p n` on, and the record none elsewhere in shared memory. -/
structure Stg (W : World k C) (t : Thread k) (i j m w : Nat) (p : Nat → Nat) (st : Bool) : Prop where
  ex : ∃ rc ls, (W.runs t)[i]? = some rc ∧ rc.unit = [] ∧ rc.own[j]? = some ls ∧ ls.length = m ∧ (∀ n < m, ∃ x, ls[n]? = some (Ev.acc ⟨piece k t.1 (p n) w, x⟩) ∧ Does st x) ∧
    ∀ j' ls', j' ≠ j → rc.own[j']? = some ls' → ∀ b, Ev.acc b ∈ ls' → ∀ c o, sm k c o ∉ b.fp

/-- **An event of the record on a byte is one of these accesses.** -/
theorem Stg.event {i j m w : Nat} {p : Nat → Nat} {st : Bool} (S : Stg W t i j m w p st) {e e0 : W.E} {j0 c o : Nat} {y : Ev Loc} (he0 : W.H.ev e0 = .own t (t, i) j0 y) (hroot : e0 = e ∨ W.H.issueOf e = some e0) (hl : W.H.In e (sm k c o)) :
    c = t.1 ∧ ∃ n < m, p n ≤ o ∧ o < p n + w ∧ ∃ x, W.H.ev e = .own t (t, i) j (.acc ⟨piece k t.1 (p n) w, x⟩) ∧ Does st x := by
  obtain ⟨rc, ls, h1, h2, h3, h4, h5, h6⟩ := S.ex
  rcases hroot with rfl | hu
  · obtain ⟨i', n, rc', g1, g2, g3⟩ := own_pos he0
    cases g1
    obtain rfl := Option.some.inj (h1.symm.trans g2)
    obtain ⟨ls', g4, g5⟩ := Option.bind_eq_some_iff.1 g3
    replace hl := (W.in_own he0).1 hl
    cases y with
    | acc b =>
      have hl : sm k c o ∈ b.fp := hl
      by_cases hj : j0 = j
      · subst hj
        obtain rfl := Option.some.inj (h3.symm.trans g4)
        have hn : n < m := by rw [← h4]; exact (List.getElem?_eq_some_iff.1 g5).1
        obtain ⟨x, g6, g7⟩ := h5 n hn
        cases g5.symm.trans g6
        obtain ⟨a1, a2, a3⟩ := mem_piece.1 hl
        exact ⟨a1, n, hn, a2, a3, x, he0, g7⟩
      · exact absurd hl (h6 _ _ hj g4 b (List.mem_of_getElem? g5) c o)
    | meet l o' z =>
      have hx : sm k c o = l := List.mem_singleton.1 hl
      exfalso
      obtain ⟨-, a1, -⟩ := meets_at g2 (⟨j0, n, g3⟩ : MeetR _ l o' z)
      exact ns_far.1 t _ _ c o (meet_word.trans (a1.symm.trans hx.symm))
    | _ => cases hl
  · exfalso
    obtain ⟨b, hb⟩ : ∃ b, W.H.ev e = .unit e0 b := by
      unfold Exec.issueOf at hu; split at hu
      · rename_i b hb; cases hu; exact ⟨b, hb⟩
      · cases hu
    obtain ⟨t', n, u, j', rc', b0, x, h18, h19, h20, -⟩ := unit_pos hb (.inr ⟨_, _, _, _, he0⟩)
    rw [he0] at h20; cases h20
    obtain rfl := Option.some.inj (h1.symm.trans h18)
    rw [h2] at h19; simp at h19

/-- Two of them on one byte are one, if only one holds it. -/
theorem Stg.one {i j m w : Nat} {p : Nat → Nat} {st : Bool} (S : Stg W t i j m w p st) {e e' : W.E} {o n n' : Nat} {x x' : Op Empty .thread} (hn : n < m) (hn' : n' < m) (h : W.H.ev e = .own t (t, i) j (.acc ⟨piece k t.1 (p n) w, x⟩)) (h' : W.H.ev e' = .own t (t, i) j (.acc ⟨piece k t.1 (p n') w, x'⟩))
    (h1 : p n ≤ o ∧ o < p n + w) (h2 : p n' ≤ o ∧ o < p n' + w) (key : ∀ {a b}, a < m → b < m → (p a ≤ o ∧ o < p a + w) → (p b ≤ o ∧ o < p b + w) → a = b) : e = e' := by
  obtain ⟨rc, ls, g1, -, g3, g4, g5, -⟩ := S.ex
  obtain ⟨name, hi, hnm⟩ := W.named
  obtain ⟨a, q, h3, h4, h5⟩ := Prog.own_name hnm h
  obtain ⟨a', q', h3', h4', h5'⟩ := Prog.own_name hnm h'
  cases h3; cases h3'
  have at_ : ∀ {q r : Nat} {x : Op Empty .thread}, ownAt W.X.all t i j q = some (.acc ⟨piece k t.1 (p r) w, x⟩) → (p r ≤ o ∧ o < p r + w) → q < m ∧ p q ≤ o ∧ o < p q + w := fun {q r x} h hr => by
    rw [own_of g1, g3, Option.bind_some] at h
    have hq : q < m := by rw [← g4]; exact (List.getElem?_eq_some_iff.1 h).1
    obtain ⟨z, h6, -⟩ := g5 q hq
    have h7 := h6.symm.trans h
    have h8 : piece k t.1 (p q) w = piece k t.1 (p r) w := by injection h7 with h7; injection h7 with h7; injection h7
    have h9 : sm k t.1 o ∈ piece k t.1 (p q) w := by rw [h8]; exact mem_piece.2 ⟨rfl, hr⟩
    exact ⟨hq, (mem_piece.1 h9).2⟩
  obtain ⟨b1, b2⟩ := at_ h5 h1
  obtain ⟨b3, b4⟩ := at_ h5' h2
  rw [key b1 b3 b2 b4] at h4
  exact hi (h4.trans h4'.symm)

/-- They are all there where the record is done. -/
theorem Stg.there {i j m w : Nat} {p : Nat → Nat} {st : Bool} (S : Stg W t i j m w p st) (hd : W.Done t i) {n : Nat} (hn : n < m) : ∃ e x, W.H.ev e = .own t (t, i) j (.acc ⟨piece k t.1 (p n) w, x⟩) ∧ Does st x := by
  obtain ⟨rc, ls, g1, -, g3, g4, g5, -⟩ := S.ex
  obtain ⟨x, h1, h2⟩ := g5 n hn
  obtain ⟨e, he⟩ := hd ((own_of g1).2 (by rw [g3, Option.bind_some]; exact h1) : ownAt W.runs t i j n = some _)
  exact ⟨e, x, he, h2⟩

theorem mapM_len {α β : Type} {f : α → Option β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by simp at h; simp [h]
  | a :: xs, ys, h => by
    rw [List.mapM_cons] at h
    replace h := bind_iff.1 h; obtain ⟨z, -, h⟩ := h
    replace h := bind_iff.1 h; obtain ⟨zs, h2, h⟩ := h
    cases h; simp [mapM_len h2]

theorem elems_own (h : Setup k C) {w m o : Nat} (h0 : 0 < w) (ho : o + w * m ≤ smBytes) (hm : 0 < m) (h1 : o % (w * m) = 0) (h2 : 1024 % (w * m) = 0) : (env k t).elems (.sp .shared) w m (adr t.1 o) = some ((List.range m).map fun i => piece k t.1 (o + w * i) w) := by
  have h3 : 0 < w * m := Nat.mul_pos h0 hm
  simp only [Env.elems, h.own t (show o < smBytes by omega) h1 h2, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  refine mapM_all fun i hi => ?_
  refine mapM_all fun j hj => ?_
  rw [List.mem_range] at hi hj
  have h4 : w * i + j < w * m := by
    calc _ < w * i + w := by omega
      _ = w * (i + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hi
  rw [Nat.mul_comm i w, adr_add, adr_add, h.own t (by omega) (Nat.mod_one _) (Nat.mod_one _)]

/-- A store. -/
theorem st_stg {i w o : Nat} {a : Src Nat} {xs : List (Src Nat)} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1))) (hl : line (W.pc t i) = (none, .st .weak (.sp .shared) w a xs)) (ha : (W.st t i).val (env k t) a = some (sa (rk t) o))
    (h0 : 0 < w) (hm : 0 < xs.length) (ho : o + w * xs.length ≤ smBytes) (h1 : o % (w * xs.length) = 0) (h2 : 1024 % (w * xs.length) = 0) : Stg W t i 0 xs.length w (fun n => o + w * n) true := by
  obtain ⟨told, pick, h⟩ := (W.nx hr).step_of hl hv
  simp only [Instr.step] at h
  replace h := bind_iff.1 h; obtain ⟨v, b1, h⟩ := h
  rw [ha] at b1; cases b1
  replace h := bind_iff.1 h; obtain ⟨ls, b2, h⟩ := h
  rw [show sa (rk t) o = adr t.1 o by rw [adr_def]; rfl, elems_own W.set h0 ho hm h1 h2] at b2
  cases b2
  replace h := bind_iff.1 h; obtain ⟨ys, b3, h⟩ := h
  have hy : ys.length = xs.length := mapM_len b3
  obtain rfl := (Prod.mk.inj (Option.some.inj h)).1
  refine ⟨_, _, hr, rfl, rfl, by simp [hy], fun n hn => ?_, fun j' ls' hj h => ?_⟩
  · obtain ⟨y, hy'⟩ : ∃ y, ys[n]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    refine ⟨.write .weak (y % 2 ^ (8 * w)), ?_, .inl ⟨rfl, _, rfl⟩⟩
    rw [List.getElem?_map, List.getElem?_zip_eq_some (z := (piece k t.1 (o + w * n) w, y)) |>.2 ⟨by rw [List.getElem?_map, List.getElem?_range hn]; rfl, hy'⟩]; rfl
  · cases j' with
    | zero => exact absurd rfl hj
    | succ j' => simp at h

/-- A load. -/
theorem ld_stg {i w o : Nat} {a : Src Nat} {ds : List Nat} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1))) (hl : line (W.pc t i) = (none, .ld .weak (.sp .shared) w ds a)) (ha : (W.st t i).val (env k t) a = some (sa (rk t) o))
    (h0 : 0 < w) (hm : 0 < ds.length) (ho : o + w * ds.length ≤ smBytes) (h1 : o % (w * ds.length) = 0) (h2 : 1024 % (w * ds.length) = 0) : Stg W t i 0 ds.length w (fun n => o + w * n) false := by
  obtain ⟨v, ls, u, pk, b1, b2, rfl, -⟩ := (W.nx hr).rec_ld hl hv
  rw [ha] at b1; cases b1
  rw [show sa (rk t) o = adr t.1 o by rw [adr_def]; rfl, elems_own W.set h0 ho hm h1 h2] at b2
  cases b2
  refine ⟨_, _, hr, rfl, rfl, by simp, fun n hn => ⟨.read .weak .ret (u n), ?_, .inr ⟨rfl, _, rfl⟩⟩, fun j' ls' hj h => ?_⟩
  · rw [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_map, List.getElem?_range hn]; simp
  · cases j' with
    | zero => exact absurd rfl hj
    | succ j' => simp at h

/-! ## The transposed store -/

theorem mapM_form {α β : Type} {f : α → Option β} {g : α → β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → (∀ a ∈ xs, ∀ z, f a = some z → z = g a) → ys = xs.map g
  | [], ys, h, _ => by simp at h; simp [h]
  | a :: xs, ys, h, hg => by
    rw [List.mapM_cons] at h
    replace h := bind_iff.1 h; obtain ⟨z, h1, h⟩ := h
    replace h := bind_iff.1 h; obtain ⟨zs, h2, h⟩ := h
    cases h
    rw [hg a (.head _) z h1, mapM_form h2 fun b hb => hg b (.tail _ hb)]; rfl
theorem flatMapM_form {α β : Type} {f : α → Option (List β)} {g : α → List β} : ∀ {xs : List α} {ys : List β}, xs.flatMapM f = some ys → (∀ a ∈ xs, ∀ z, f a = some z → z = g a) → ys = xs.flatMap g
  | [], ys, h, _ => by simp at h; simp [h]
  | a :: xs, ys, h, hg => by
    rw [List.flatMapM_cons] at h
    replace h := bind_iff.1 h; obtain ⟨z, h1, h⟩ := h
    replace h := bind_iff.1 h; obtain ⟨zs, h2, h⟩ := h
    cases h
    rw [hg a (.head _) z h1, flatMapM_form h2 fun b hb => hg b (.tail _ hb)]; rfl

/-- A transposed store that has more than its meeting has met well, and stores a number at each of its places. -/
theorem stm_own {e : Env Nat Loc} {ρ : Valuation} {s s' : State} {r : Rec} (N : Nx e ρ s r s') {n : Nat} {tr : Bool} {a : Src Nat} {xs : List (Src Nat)} (hl : line s.pc = (none, .stmatrix n tr a xs)) (hv : Valid e s r s') (hf : ∃ st, r.own[2]? = some st ∧ Ev.fail ∉ st) :
    ∃ (v : Nat) (told : Told) (pick : Pick) (rest : List (List (Ev Loc))) (so : Option State) (ls : List (List Loc)) (ws : List Nat), meetStep e s (.stmatrix n tr a xs) v false told pick rest so (e.matrixOk xs.length told.ins) = some (r, s') ∧
      (∀ q f, told.ins q = some f → f.site = s.pc) ∧ e.matrixCells n tr xs.length told.ins = some ls ∧ ws.length = xs.length * (4 / n) ∧ r = ⟨syncEvs e s full v false told ++ [(ls.zip ws).map fun (fp, y) => .acc ⟨fp, .write .weak y⟩], []⟩ := by
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  simp only [Instr.step] at h
  replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨ys, h1, h⟩ := h
  have hy : ys.length = xs.length := mapM_len h1
  obtain ⟨ws, hw⟩ : ∃ ws, ws = ys.flatMap fun w => (List.range (4 / n)).map fun h => bits w (8 * n * h) (8 * n) := ⟨_, rfl⟩
  rw [← hw] at h
  have hwl : ws.length = xs.length * (4 / n) := by rw [hw, List.length_flatMap, ← hy]; simp
  clear hw
  have good : ∀ {v rest so}, meetStep e s (.stmatrix n tr a xs) v false told pick rest so (e.matrixOk xs.length told.ins) = some (r, s') → (∀ q f, told.ins q = some f → f.site = s.pc) ∧ (so.isSome → r = ⟨syncEvs e s full v false told ++ rest, []⟩) ∧ (so = none → False ∨ rest ≠ []) := by
    intro v rest so h
    obtain ⟨-, h2, -⟩ := meetStep_read h
    dsimp only at h2
    rw [N.whole hl rfl] at h2
    obtain ⟨st, f1, f2⟩ := hf
    cases hm : (MeetOk s told.ins && e.matrixOk xs.length told.ins) with
    | false =>
      exfalso
      rw [hm] at h2
      simp only [Bool.false_eq_true, ite_false, Option.isSome_none, StepOut.fail] at h2
      rw [← h2] at f1; simp at f1
    | true =>
      rw [hm] at h2
      refine ⟨fun q f hq => ?_, fun hs => ?_, fun hn => ?_⟩
      · rw [Bool.and_eq_true] at hm
        have h3 := hm.1
        unfold MeetOk Offers.all at h3
        have := List.all_eq_true.1 h3 q (List.mem_finRange _)
        rw [hq] at this; simpa using this
      · simp only [ite_true, hs] at h2; exact h2.symm
      · right; rintro rfl
        simp only [ite_true, hn, Option.isSome_none, Bool.false_eq_true, ite_false, StepOut.fail] at h2
        rw [← h2] at f1
        simp [syncEvs] at f1
        exact f2 (by rw [← f1]; exact .head _)
  cases hc : e.matrixCells n tr xs.length told.ins with
  | none =>
    exfalso
    rw [hc] at h
    replace h := bind_iff.1 h; obtain ⟨v, -, h⟩ := h
    rcases (good h).2.2 rfl with h | h
    · exact h
    · exact h rfl
  | some ls =>
    rw [hc] at h
    replace h := bind_iff.1 h; obtain ⟨v, -, h⟩ := h
    obtain ⟨g1, g2, -⟩ := good h
    exact ⟨v, told, pick, _, _, ls, ws, h, g1, hc, hwl, g2 rfl⟩

/-- The bytes of access `n` of a transposed store with `n0` bytes to an element: the lane that names its row, and how far on. -/
def crd (l n0 n : Nat) : Nat × Nat := (bif Nat.beq n0 1 then 2 * (l % 4) + n % 2 else 8 * (n / 2) + (2 * (l % 4) + n % 2), bif Nat.beq n0 1 then l / 4 + 8 * (n / 2) else 2 * (l / 4))
theorem crd_ok : (List.finRange 32).all (fun l => (List.range 4).all (fun n => decide (matrixCoord l 1 true (n / 4) (n % 4) = crd l.val 1 n)) && (List.range 8).all fun n => decide (matrixCoord l 2 true (n / 2) (n % 2) = crd l.val 2 n)) = true := by decide +kernel

/-- **A transposed store**, whose lanes' rows are at `ro`. -/
theorem stm_stg {i n0 : Nat} {a : Src Nat} {xs : List (Src Nat)} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1))) (hl : line (W.pc t i) = (none, .stmatrix n0 true a xs)) (hn : n0 = 1 ∧ xs.length = 1 ∨ n0 = 2 ∧ xs.length = 4) {ro : Nat → Nat}
    (ha : ∀ (u : Thread k) (i' : Nat), u.1 = t.1 → wp u = wp t → i' < (W.runs u).length → W.Past u i' → W.pc u i' = W.pc t i → (W.st u i').val (env k u) a = some (adr t.1 (ro (ln u)))) (hro : ∀ q < 32, ro q + 16 ≤ smBytes)
    {e : W.E} {k' : Nat} {x : Ev Loc} (he : W.H.ev e = .own t (t, i) k' x) (h2 : 2 ≤ k') (hx : x ≠ .fail) : Stg W t i 2 (xs.length * (4 / n0)) n0 (fun n => ro (crd (ln t) n0 n).1 + (crd (ln t) n0 n).2) true := by
  have hst : ∃ st, rc.own[2]? = some st ∧ Ev.fail ∉ st := by
    obtain ⟨i', n, rc', c1, c2, c3⟩ := own_pos he
    cases c1
    obtain rfl := Option.some.inj (hr.symm.trans c2)
    obtain ⟨st, c4, c5⟩ := Option.bind_eq_some_iff.1 c3
    obtain ⟨v, ws, told, pick, rest, so, -, d1, d2⟩ := (W.nx hr).rec_stm hl hv
    have hw := (W.nx hr).whole hl rfl
    rcases meet_two d1 with ⟨l2, -, d3⟩ | d3 <;> rw [hw] at d3
    · have hk' : ∀ {st}, Ev.fail ∈ st → st ∈ rc.own → rc.own.length ≤ 3 ∨ True := fun _ _ => .inr trivial
      have fo : ∀ y, rc.own[2]? = some y → Ev.fail ∈ y → (∃ z, rest = [] ∧ l2 = z) := fun y _ _ => by
        rcases d2 with rfl | ⟨ls, -, rfl⟩
        · exact ⟨_, rfl, rfl⟩
        · exfalso
          rename_i h3 h4
          rw [d3] at h3
          simp [syncEvs] at h3
          rw [← h3] at h4
          obtain ⟨_, -, h5⟩ := List.mem_map.1 h4; cases h5
      have hlen : 2 < rc.own.length := by have := (List.getElem?_eq_some_iff.1 c4).1; omega
      refine ⟨_, List.getElem?_eq_getElem hlen, fun hfa => ?_⟩
      obtain ⟨-, rfl, -⟩ := fo _ (List.getElem?_eq_getElem hlen) hfa
      -- then the failure is the only stage from there on
      obtain ⟨-, d1, -⟩ := meetStep_read d1
      dsimp only at d1
      rw [(W.nx hr).whole hl rfl] at d1
      have : rc.own = syncEvs (env k t) (W.st t i) full v false told ∨ rc.own = syncEvs (env k t) (W.st t i) full v false told ++ [[.fail]] ∨ rc.own = [[meetEv (env k t) (W.st t i) full v told.ins]] ∨ rc.own = [[meetEv (env k t) (W.st t i) full v told.ins], [.fail]] := by
        split at d1 <;> split at d1 <;> rw [← d1] <;> simp [StepOut.fail]
      rcases this with h | h | h | h <;> rw [h] at c4
      · have := (List.getElem?_eq_some_iff.1 c4).1; simp [syncEvs] at this; omega
      · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h2
        cases q with
        | zero =>
          simp [syncEvs] at c4; rw [← c4] at c5
          cases n with
          | zero => simp at c5; exact hx c5.symm
          | succ n => simp at c5
        | succ q => have := (List.getElem?_eq_some_iff.1 c4).1; simp [syncEvs] at this; omega
      · have := (List.getElem?_eq_some_iff.1 c4).1; simp at this; omega
      · have := (List.getElem?_eq_some_iff.1 c4).1; simp at this; omega
    · rw [d3] at c4; have := (List.getElem?_eq_some_iff.1 c4).1; simp at this; omega
  obtain ⟨v, told, pick, rest, so, ls, ws, h3, h4, h5, h6, h7⟩ := stm_own (W.nx hr) hl hv hst
  obtain ⟨G, hG⟩ : ∃ G : Nat → Nat → List Loc, G = fun mm y => piece k t.1 (ro (matrixCoord (env k t).lane n0 true mm y).1 + (matrixCoord (env k t).lane n0 true mm y).2) n0 := ⟨_, rfl⟩
  have hform : ls = (List.range xs.length).flatMap fun mm => (List.range (4 / n0)).map (G mm) := by
    unfold Env.matrixCells at h5
    refine flatMapM_form h5 fun mm hmm z hz => mapM_form hz fun y hy fp hfp => ?_
    rw [List.mem_range] at hmm hy
    dsimp only at hfp
    split at hfp
    · rename_i hq
      obtain ⟨f, g1, g2⟩ := Option.bind_eq_some_iff.1 hfp
      obtain ⟨u, i', a1, a2, a3, a4, a5, a6, a7⟩ := stm_offer hr hl h3 he h2 hx g1 (h4 _ _ g1)
      rw [ha u i' a1 a2 a4 a5 a6, a3] at a7
      rw [← Option.some.inj a7] at g2
      have hoff : (matrixCoord (env k t).lane n0 true mm y).2 + n0 ≤ 16 := by
        have := (env k t).lane.isLt
        rcases hn with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp only [matrixCoord, ite_true] <;> omega
      have hr' := hro _ hq
      rw [hG]
      unfold Env.bytes at g2
      replace g2 := bind_iff.1 g2; obtain ⟨_, -, g2⟩ := g2
      refine mapM_form g2 fun j hj z hz => ?_
      rw [List.mem_range] at hj
      rw [adr_add, adr_add, W.set.own t (by omega) (Nat.mod_one _) (Nat.mod_one _)] at hz
      exact (Option.some.inj hz).symm
    · cases hfp
  have hco : ∀ n < xs.length * (4 / n0), G (n / (4 / n0)) (n % (4 / n0)) = piece k t.1 (ro (crd (ln t) n0 n).1 + (crd (ln t) n0 n).2) n0 := fun n hnm => by
    have h8 := List.all_eq_true.1 crd_ok (env k t).lane (List.mem_finRange _)
    rw [Bool.and_eq_true] at h8
    have h9 : matrixCoord (env k t).lane n0 true (n / (4 / n0)) (n % (4 / n0)) = crd (ln t) n0 n := by
      rw [show ln t = (env k t).lane.val from (Setup.lane t).symm]
      rcases hn with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h] at hnm
      · exact of_decide_eq_true (List.all_eq_true.1 h8.1 n (List.mem_range.2 (by omega)))
      · exact of_decide_eq_true (List.all_eq_true.1 h8.2 n (List.mem_range.2 (by omega)))
    rw [hG]; dsimp only; rw [h9]
  have hls : ls.length = xs.length * (4 / n0) ∧ ∀ n < xs.length * (4 / n0), ls[n]? = some (G (n / (4 / n0)) (n % (4 / n0))) := by
    rw [hform]
    rcases hn with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h]
    · refine ⟨rfl, fun n hn => ?_⟩
      have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> rfl
    · refine ⟨rfl, fun n hn => ?_⟩
      have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [h7] at hr
  refine ⟨_, _, hr, rfl, rfl, by rw [List.length_map, List.length_zip, hls.1, h6, Nat.min_self], fun n hnm => ?_, fun j' ls' hj h b hb c o hm => ?_⟩
  · obtain ⟨y, hy⟩ : ∃ y, ws[n]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    refine ⟨.write .weak y, ?_, .inl ⟨rfl, _, rfl⟩⟩
    rw [List.getElem?_map, List.getElem?_zip_eq_some (z := (_, y)) |>.2 ⟨hls.2 n hnm, hy⟩, hco n hnm]; rfl
  · match j', hj, h with
    | 0, _, h =>
      cases h
      simp only [List.mem_cons, List.not_mem_nil, or_false, meetEv, Ev.acc.injEq, reduceCtorEq, false_or] at hb
      rw [hb] at hm; exact ns_far.1 _ _ _ c o (List.mem_singleton.1 hm).symm
    | 1, _, h =>
      cases h
      simp only [List.mem_cons, List.not_mem_nil, or_false, Ev.acc.injEq] at hb
      rw [hb] at hm; exact ns_far.1 _ _ _ c o (List.mem_singleton.1 hm).symm
    | 2, hj, _ => exact hj rfl
    | j' + 3, _, h => simp [syncEvs] at h
end Lachesis.MegaMoeEightGpus.Epi
