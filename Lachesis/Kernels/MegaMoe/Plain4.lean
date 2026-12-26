import Kernels.MegaMoe.Plain3
import Kernels.MegaMoe.RowsV2
import Kernels.MegaMoe.Store

/-! # Where the device's memory is touched

Of the buffer: the common parts (`regs`), and the host's rows, scales, experts and weights, which are only read. Of the other five tensors, the output by its stores, and the matrices and their scales, which are only read. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- A tensor's byte, by its number in the launch. -/
theorem _root_.Lachesis.MegaMoe.Setup.arr_loc (h : Setup k d C) (x : Arr) {j : Nat} (hj : j < x.size k) : k.allocLoc 1 (x.addr k + j) = some (.heap x.nth j) := by
  have ht := congrArg (·[x.nth]?) h.host.tensors
  have hx : ([Arr.buffer, .output, .first, .firstScale, .second, .secondScale].map (Arr.size k))[x.nth]? = some (x.size k) := by cases x <;> rfl
  simp only [hx, List.getElem?_map] at ht
  obtain ⟨A, hA, hs⟩ := Option.map_eq_some_iff.1 ht
  have ha : x.addr k = A.base := by unfold Arr.addr; rw [hA]; rfl
  have hdis := h.admits.apart
  rw [allocLoc_eq k hA (by omega) (by omega) (Nat.mod_one _) Nat.one_pos fun b B hB hne => hdis b x.nth B A hB hA hne, ha, Nat.add_sub_cancel_left]
theorem _root_.Lachesis.MegaMoe.Setup.arr_num (h : Setup k d C) {x : Arr} (hx : x ≠ .output) {j : Nat} (hj : j < x.size k) : ∃ n, (k.prog d).init (.heap x.nth j) = .num n := by
  have h1 := (h.host.written x hx).init h.admits ⟨Nat.le_add_right _ j, by omega⟩ (h.arr_loc x hj)
  change ∃ n, (match (k.allocs[x.nth]?).bind (·.init j) with | some n => Val.num n.val | none => .leftover) = _
  change (match (k.allocs[x.nth]?).bind (·.init j) with | some n => Val.num n.val | none => .leftover) ≠ _ at h1
  split at h1
  · exact ⟨_, rfl⟩
  · exact absurd rfl h1

/-- Where the maps' tiles lie: in the pool and behind it, or in a matrix or its scales. -/
def Host : List Arr := [.first, .firstScale, .second, .secondScale]
theorem placed_where (h : Setup k d C) {n : Nat} {m : Tmap} (hm : (n, m) ∈ placed C.halves (Arr.addr k)) {g : Nat} (h1 : m.base ≤ g) (h2 : g < m.base + m.extent) :
    (∃ o, 192314112 ≤ o ∧ o < 300532992 ∧ g = bufA k + o) ∨ ∃ x ∈ Host, ∃ j < x.size k, g = x.addr k + j := by
  have pool : ∀ {span off box : Nat}, m = poolMap span (bufA k + off) box → off = 192314112 ∨ off = 246465792 → (∃ o, 192314112 ≤ o ∧ o < 300532992 ∧ g = bufA k + o) := fun {span off box} e ho => by
    subst e
    rw [pool_extent] at h2
    change bufA k + off ≤ g at h1; change g < bufA k + off + _ at h2
    exact ⟨g - bufA k, by omega, by omega, by omega⟩
  have scale : ∀ {off : Nat}, m = scaleMap (bufA k + off) 168960 16 256 → off = 235567872 ∨ off = 289719552 → (∃ o, 192314112 ≤ o ∧ o < 300532992 ∧ g = bufA k + o) := fun {off} e ho => by
    subst e
    rw [scale_extent (by decide) (by decide)] at h2
    change bufA k + off ≤ g at h1; change g < bufA k + off + _ at h2
    exact ⟨g - bufA k, by omega, by omega, by omega⟩
  have host : ∀ {x : Arr}, x ∈ Host → m.base = x.addr k → m.extent = x.size k → ∃ x ∈ Host, ∃ j < x.size k, g = x.addr k + j := fun {x} hx e1 e2 => ⟨x, hx, g - x.addr k, by omega, by omega⟩
  unfold placed at hm
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨⟨m', i⟩, h3, h4⟩ := List.mem_map.1 hm
    cases h4
    have h5 : m ∈ nine C.halves (Arr.addr k) := (List.mem_append.1 (List.fst_mem_of_mem_zipIdx h3)).elim id id
    simp only [nine, List.mem_cons, List.not_mem_nil, or_false] at h5
    rcases h5 with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
    · exact .inl (pool h5 (.inl rfl))
    · exact .inl (scale h5 (.inl rfl))
    · exact .inr (host (x := .first) (by simp [Host]) (by rw [h5]; rfl) (by rw [h5, matrix_extent _ (.inl rfl)]; rfl))
    · exact .inr (host (x := .firstScale) (by simp [Host]) (by rw [h5]; rfl) (by rw [h5, scale_extent (by decide) (by decide)]; rfl))
    · exact .inl (pool h5 (.inr rfl))
    · exact .inl (pool h5 (.inr rfl))
    · exact .inl (scale h5 (.inr rfl))
    · exact .inr (host (x := .second) (by simp [Host]) (by rw [h5]; rfl) (by rw [h5, matrix_extent _ (.inr rfl)]; rfl))
    · exact .inr (host (x := .secondScale) (by simp [Host]) (by rw [h5]; rfl) (by rw [h5, scale_extent (by decide) (by decide)]; rfl))
  · obtain ⟨⟨o, m'⟩, h3, h4⟩ := List.mem_map.1 hm
    cases h4
    obtain ⟨⟨off, t⟩, h5, h6⟩ := List.mem_flatMap.1 h3
    obtain ⟨q, -, h7⟩ := List.mem_map.1 h6
    cases h7
    have ho : off = 192314112 ∨ off = 246465792 := by
      have := List.fst_mem_of_mem_zipIdx h5
      simpa using this
    exact .inl (pool rfl ho)

/-- The rows that are copied: from the host's part, or into the pool. -/
def rowRg (x : Nat × Nat × Nat × Term) : Bool := match x with
  | (p, s, _, X) => Nat.ble 118 s && match (line p).2 with
    | .cpBulk .cluster (.sp .global) .. => (rngAt (allAt facts (ranges ++ owed) s) s [] X).any (·.le ⟨1, 155611392, 191000832 - 2048, 16, 0⟩)
    | .cpBulk (.sp .global) (.sp .shared) .. => (rngAt (allAt facts (ranges ++ owed) s) s [] X).any (·.le ⟨1, 192314112, 371309824, 16, 0⟩)
    | _ => false
theorem rowRg_ok : (rowL.all rowRg) = true := by decide +kernel
/-- The copies' forms: of bytes, or a tile of one box through a map that the text names. -/
def copyF (p : Nat) : Bool := match line p with
  | (g, .cpBulk .cluster (.sp .global) _ src sz _ none false) => g.isNone && (match sz with | .bytes _ => copies.any (Nat.beq p) | .tile [_] => (mapv p src).isSome | _ => false)
  | (g, .cpBulk (.sp .global) (.sp .shared) dst _ sz _ none false) => g.isNone && (match sz with | .bytes _ => rowL.any fun x => Nat.beq x.1 p | .tile [_] => (rd (bankAt p) dst).any fun t => sameT (strip t) (.lit 4398048870400) | _ => false)
  | (_, .cpBulk ..) => false
  | _ => true
theorem copyF_ok : ((List.range len).all copyF) = true := by decide +kernel

namespace World
/-- Where a copied row begins, and its length. -/
theorem row_val (GO : ∀ (u : Thread k) (j : Nat), j ≤ (W.runs u).length → W.Past u j → Owed W u j) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) {g : Guard Nat} {dw sw : Win} {dst src n : Src Nat} {mb cm : Option (Src Nat)} {gg : Bool}
    (hl : line (W.pc t i) = (g, .cpBulk dw sw dst src (.bytes n) mb cm gg)) {s q lo hi' : Nat} {X : Term} (hx : (W.pc t i, s, q, X) ∈ rowL) (h118 : 118 ≤ s) (hrg : ((rngAt (allAt facts (ranges ++ owed) s) s [] X).any (·.le ⟨1, lo, hi', 16, 0⟩)) = true) (hh : hi' ≤ 371309824) :
    ∃ y, (W.st t i).val (env k d t) (if dw = .cluster then src else dst) = some (bufA k + y) ∧ (W.st t i).val (env k d t) n = some 2048 ∧ lo ≤ y ∧ y ≤ hi' := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hb2 := buf_room W
  obtain ⟨y, y1, y2, y3, y4⟩ := row_heard2 (P := fun y => lo ≤ y ∧ y ≤ hi') hx (fun u j hj hpj hpc => by
    have K := known_at hj hpj (GO u j hj.le hpj) (by rw [hpc]; exact h118)
    rw [hpc] at K
    obtain ⟨rg, g6, g7⟩ := (Option.any_eq_true _ _).1 hrg
    obtain ⟨y, y1, y2, y3, -⟩ := le_ok (K.at_ (starts_ok W u) (by simp) g6) g7
    exact ⟨y, by rw [y1, starts_one], y2, y3⟩) hi hp rfl
  have hrow := List.all_eq_true.1 rowL_ok _ hx
  simp only [rowOk, Bool.and_eq_true] at hrow
  have hc := hrow.1.2
  unfold copyLine at hc
  rw [hl] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨ta, f1, f2⟩ := (Option.any_eq_true _ _).1 hc.1
  obtain ⟨tb, f3, f4⟩ := (Option.any_eq_true _ _).1 hc.2
  obtain rfl := sameT_eq f2
  obtain rfl := sameT_eq f4
  have f5 := rd_ok N.win N.lt32 N.on.2 f1
  have e : (Term.disp (.binary (.pack 32) (.var (ans s 0)) (.var (ans (s + 1) 0))) 64 0).eval (W.ρ t i) = bufA k + y := by
    rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
    simp only [Term.eval, op_pack, y1, y2]
    rw [halves _ (by omega), Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  rw [e] at f5
  exact ⟨y, f5, rd_ok N.win N.lt32 N.on.2 f3, y3, y4⟩

/-- **Where a bulk copy touches the device's memory**: it writes in the pool or behind it; it reads there, or the host's rows, or a matrix or its scales. -/
theorem bulk_heap (GO : ∀ (u : Thread k) (j : Nat), j ≤ (W.runs u).length → W.Past u j → Owed W u j) {t : Thread k} {i : Nat} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hp : W.Past t i) (hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1)))
    {g : Guard Nat} {dw sw : Win} {dst src : Src Nat} {sz : Span Nat} {mb cm : Option (Src Nat)} {gg : Bool} (hl : line (W.pc t i) = (g, .cpBulk dw sw dst src sz mb cm gg)) {un : List (Access Loc Nat .unit)} (hun : un ∈ rc.unit) {b : Access Loc Nat .unit} (hb : b ∈ un) {a x : Nat} (hlb : Loc.heap a x ∈ b.fp) :
    (∃ o, 192314112 ≤ o ∧ o < 371311872 ∧ k.allocLoc 1 (bufA k + o) = some (.heap a x)) ∨
      (∃ o v, b.op = .read .weak (.feed o) v) ∧ ((∃ o, 155611392 ≤ o ∧ o < 192314112 ∧ k.allocLoc 1 (bufA k + o) = some (.heap a x)) ∨ ∃ y ∈ Host, ∃ j < y.size k, k.allocLoc 1 (y.addr k + j) = some (.heap a x)) := by
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have N := W.nx hr
  have hl' : line (W.st t i).pc = _ := hl
  have hF := List.all_eq_true.1 copyF_ok _ (List.mem_range.2 N.lt)
  change copyF (W.pc t i) = true at hF
  unfold copyF at hF
  rw [hl] at hF
  obtain ⟨rfl, rfl, rfl, hw⟩ : g = none ∧ cm = none ∧ gg = false ∧ (dw = .cluster ∧ sw = .sp .global ∨ dw = .sp .global ∧ sw = .sp .shared) := by
    split at hF
    · rename_i heq; cases heq; rw [Bool.and_eq_true, Option.isNone_iff_eq_none] at hF; exact ⟨hF.1, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
    · rename_i heq; cases heq; rw [Bool.and_eq_true, Option.isNone_iff_eq_none] at hF; exact ⟨hF.1, rfl, rfl, .inr ⟨rfl, rfl⟩⟩
    · cases hF
    · rename_i h1 h2 h3; exact absurd rfl (h3 _ _ _ _ _ _ _ _ _)
  obtain ⟨told, pick, hst⟩ := N.step_of hl' hv
  obtain ⟨vd, vs, vm, h1, h2, hvm, -, M, hM, hu⟩ := Lie.bulk_units hst
  have hb2 := buf_room W
  have H := hu un hun b hb
  rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- into shared memory
    simp only [ite_true, Bool.and_eq_true, Option.isNone_none, true_and] at hF hM H
    have hread : ∃ ps, (env k d t).copies (W.st t i) .cluster (.sp .global) vd vs M sz = some ps ∧ (∃ o v, b.op = .read .weak (.feed o) v) ∧ ∃ p ∈ ps, ∃ g, p.1 = some g ∧ k.allocLoc 1 g = some (.heap a x) := by
      rcases H with ⟨-, hs, hby⟩ | ⟨ps, h3, ⟨h4, h5⟩ | ⟨-, h5⟩⟩ | ⟨m, _, _, -, h3, -⟩
      · exfalso
        cases sz with
        | bytes n => exact hs n rfl
        | im2col _ => cases hF
        | tile bs =>
          rcases bs with _ | ⟨c, _ | _⟩ <;> try cases hF
          obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.1 hF
          obtain ⟨tm, a1, a2⟩ := Option.bind_eq_some_iff.1 hv'
          have a3 := rd_ok N.win N.lt32 N.on.2 a1
          rw [h2] at a3; cases a3
          have := mapT_ok a2 (W.ρ t i)
          exact noglobal W.set this.1 (by decide) hby
      · obtain ⟨p, h6, g, h7, h8⟩ := h5 _ hlb
        exact ⟨ps, h3, h4, p, h6, g, h7, (locGl W.set).1 h8⟩
      · exfalso; obtain ⟨p, -, h6⟩ := h5 _ hlb; exact pair_heap W.set h6
      · exfalso; obtain ⟨j, -, h4⟩ := mem_bytes h3 hlb; exact pair_heap W.set h4
    obtain ⟨ps, h3, h4, p, h5, g, h6, h7⟩ := hread
    cases sz with
    | im2col _ => cases hF
    | bytes n =>
      unfold Env.copies at h3
      obtain ⟨kv, hkv, h3⟩ := bind_iff.1 h3
      obtain ⟨_, -, h3⟩ := bind_iff.1 h3
      cases h3
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h5
      cases h6
      rw [List.mem_range] at hj
      by_cases hx : ∃ y ∈ rowL, y.1 = W.pc t i
      · obtain ⟨⟨p0, s, q, X⟩, g1, rfl⟩ := hx
        have hrg := List.all_eq_true.1 rowRg_ok _ g1
        simp only [rowRg, hl, Bool.and_eq_true, ble_dec, decide_eq_true_eq] at hrg
        obtain ⟨y, f5, f6, y3, y4⟩ := row_val GO hi hp hl g1 hrg.1 hrg.2 (by decide)
        rw [hkv] at f6
        obtain rfl : kv = 2048 := Option.some.inj f6
        rw [ite_eq_left rfl, h2] at f5
        obtain rfl := Option.some.inj f5
        have hj : j < 2048 := hj
        exact .inr ⟨h4, .inl ⟨y + j, by omega, by omega, by rw [← Nat.add_assoc]; exact h7⟩⟩
      · have hc : W.pc t i = 5507 := by
          have hF : copies.any (Nat.beq (W.pc t i)) = true := hF
          simp only [copies, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Nat.beq_eq] at hF
          rcases hF with h | h | h | h | h | h | h | h
          · exact absurd ⟨_, List.mem_of_getElem? (i := 0) rfl, h.symm⟩ hx
          · exact absurd ⟨_, List.mem_of_getElem? (i := 1) rfl, h.symm⟩ hx
          · exact absurd ⟨_, List.mem_of_getElem? (i := 2) rfl, h.symm⟩ hx
          · exact absurd ⟨_, List.mem_of_getElem? (i := 3) rfl, h.symm⟩ hx
          · exact absurd ⟨_, List.mem_of_getElem? (i := 4) rfl, h.symm⟩ hx
          · exact absurd ⟨_, List.mem_of_getElem? (i := 5) rfl, h.symm⟩ hx
          · exact h
          · exact ((late_done i hi.le hp).2.2 (by rw [h]; decide)).elim
        have h := line5507
        rw [← hc, hl] at h
        simp only [Bool.and_eq_true] at h
        obtain ⟨ta, g1, g2⟩ := (Option.any_eq_true _ _).1 h.1
        obtain ⟨tn, g3, g4⟩ := (Option.any_eq_true _ _).1 h.2
        obtain rfl := sameT_eq g2
        obtain rfl := sameT_eq g4
        have f5 := rd_ok N.win N.lt32 N.on.2 g1
        have f6 := rd_ok N.win N.lt32 N.on.2 g3
        rw [hkv] at f6
        obtain rfl : kv = 4096 := Option.some.inj f6
        rw [h2] at f5
        have hrw := row_out hi.le hp (by rw [hc]; decide)
        have hr' := (out_room W).2.2.2
        have h0 := late_place i hi.le hp
        have hbf := buf hi.le hp (by rw [hc]; decide) (by rw [hc]; decide)
        have hj : j < 4096 := hj
        have e : (lateT 161184 160416).eval (W.ρ t i) = bufA k + (4096 * W.ρ t i 160416 + 300532992) := by
          rw [lateT, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
          simp only [Term.eval, op_add, op_wide32, h0, hbf]
          generalize W.ρ t i 160416 = r at *
          generalize bufA k = B at *
          omega
        rw [e] at f5
        obtain rfl := Option.some.inj f5
        exact .inl ⟨4096 * W.ρ t i 160416 + 300532992 + j, by omega, by omega, by rw [← Nat.add_assoc]; exact h7⟩
    | tile bs =>
      rcases bs with _ | ⟨cs, _ | _⟩ <;> try cases hF
      obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.1 hF
      obtain ⟨tm, a1, a2⟩ := Option.bind_eq_some_iff.1 hv'
      have a3 := rd_ok N.win N.lt32 N.on.2 a1
      rw [h2] at a3; cases a3
      have hmt := mapT_ok a2 (W.ρ t i)
      rcases hM with rfl | ⟨-, l, hby⟩
      swap
      · exact (noglobal W.set hmt.1 (by decide) hby).elim
      rw [Env.copies_tile] at h3
      obtain ⟨cs', -, h3⟩ := bind_iff.1 h3
      obtain ⟨m, hm, h3⟩ := bind_iff.1 h3
      obtain ⟨_, -, h3⟩ := bind_iff.1 h3
      rw [ite_eq_left rfl] at h3
      obtain ⟨_, -, h3⟩ := bind_iff.1 h3
      obtain ⟨b1, b2⟩ := tile_ext h3 p h5 g h6
      rcases placed_where W.set (tmap_placed W.set hm) b1 b2 with ⟨o, o1, o2, rfl⟩ | ⟨y, y1, j, y2, rfl⟩
      · exact .inl ⟨o, o1, by omega, h7⟩
      · exact .inr ⟨h4, .inr ⟨y, y1, j, y2, h7⟩⟩
  · -- out of it
    simp only [reduceCtorEq, Win.sp.injEq, ite_false, Bool.and_eq_true, Option.isNone_none, true_and] at hF hM H
    have hmid : ∀ bs, sz = .tile bs → vd = 2 ^ 42 + 2359296 := fun bs e => by
      subst e
      rcases bs with _ | ⟨c, _ | _⟩ <;> try cases hF
      obtain ⟨ta, f1, f2⟩ := (Option.any_eq_true _ _).1 hF
      have f3 := rd_ok N.win N.lt32 N.on.2 f1
      rw [h1, ← strip_eval, sameT_eq f2] at f3
      exact Option.some.inj f3
    have hz : (∀ n, sz ≠ .bytes n) → vd = 2 ^ 42 + 2359296 := fun hs => by
      cases sz with
      | bytes n => exact (hs n rfl).elim
      | im2col _ => cases hF
      | tile bs => exact hmid bs rfl
    have hwrite : ∃ ps, (env k d t).copies (W.st t i) (.sp .global) (.sp .shared) vd vs M sz = some ps ∧ ∃ p ∈ ps, k.allocLoc 1 p.2 = some (.heap a x) := by
      rcases H with ⟨-, hs, hby⟩ | ⟨ps, h3, ⟨h4, h5⟩ | ⟨-, h5⟩⟩ | ⟨m, _, _, h3, -⟩
      · rw [hz hs] at hby; exact (noglobal W.set (.inl (by decide)) (by decide) hby).elim
      · exfalso; obtain ⟨p, -, g, -, h8⟩ := h5 _ hlb; exact shared_heap W.set h8
      · obtain ⟨p, h6, h7⟩ := h5 _ hlb; exact ⟨ps, h3, p, h6, (locGl W.set).1 h7⟩
      · exfalso
        have ho := List.all_eq_true.1 outs_ok' _ (List.mem_range.2 N.lt)
        change outOk (W.pc t i) = true at ho
        unfold outOk at ho
        rw [hl] at ho
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at ho
        rw [ho.1.2] at hvm; cases hvm; cases h3
    obtain ⟨ps, h3, p, h5, h7⟩ := hwrite
    left
    cases sz with
    | im2col _ => cases hF
    | bytes n =>
      unfold Env.copies at h3
      obtain ⟨kv, hkv, h3⟩ := bind_iff.1 h3
      obtain ⟨_, -, h3⟩ := bind_iff.1 h3
      cases h3
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h5
      rw [List.mem_range] at hj
      obtain ⟨⟨p0, s, q, X⟩, g1, g2⟩ := List.any_eq_true.1 (show rowL.any (fun x => Nat.beq x.1 (W.pc t i)) = true from hF)
      obtain rfl := Nat.beq_eq.symm ▸ g2
      have hrg := List.all_eq_true.1 rowRg_ok _ g1
      simp only [rowRg, hl, Bool.and_eq_true, ble_dec, decide_eq_true_eq] at hrg
      obtain ⟨y, f5, f6, y3, y4⟩ := row_val GO hi hp hl g1 hrg.1 hrg.2 le_rfl
      rw [hkv] at f6
      obtain rfl : kv = 2048 := Option.some.inj f6
      rw [ite_eq_right (by simp), h1] at f5
      obtain rfl := Option.some.inj f5
      have hj : j < 2048 := hj
      exact ⟨y + j, by omega, by omega, by rw [← Nat.add_assoc]; exact h7⟩
    | tile bs =>
      have hvd := hmid bs rfl
      rcases bs with _ | ⟨cs, _ | _⟩ <;> try cases hF
      obtain ⟨m, hm, -, -, hmm⟩ := mid_map (k := k) (C := C)
      have htm := Setup.tmap (t := t) W.set hm
      rcases hM with rfl | ⟨-, l, hby⟩
      swap
      · rw [hvd] at hby; exact (noglobal W.set (.inl (by decide)) (by decide) hby).elim
      rw [hvd, htm, Env.copies_tile] at h3
      obtain ⟨cs', -, h3⟩ := bind_iff.1 h3
      simp only [Option.bind_eq_bind, Option.bind_some] at h3
      obtain ⟨_, -, h3⟩ := bind_iff.1 h3
      rw [ite_eq_right (by decide)] at h3
      obtain ⟨_, -, h3⟩ := bind_iff.1 h3
      obtain ⟨bs, h8, h3⟩ := bind_iff.1 h3
      cases h3
      obtain ⟨⟨g0, a0⟩, h9, h10⟩ := List.mem_filterMap.1 h5
      obtain ⟨g1, rfl, rfl⟩ := Option.map_eq_some_iff.1 h10
      have h11 := tile_ext h8 _ h9 _ rfl
      rw [hmm, pool_extent] at h11
      change bufA k + 246465792 ≤ g1 ∧ g1 < bufA k + 246465792 + _ at h11
      exact ⟨g1 - bufA k, by omega, by omega, by rw [Nat.add_sub_cancel' (by omega)]; exact h7⟩
end World
end Lachesis.MegaMoe
