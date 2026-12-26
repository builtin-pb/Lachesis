import Kernels.FA4Causal.CellsWay

/-! # What an access of a cell of Tensor Memory is -/

namespace Lachesis.FA4Causal
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

theorem in_cells {c : Nat} {l : Loc} : l ∈ cells c ↔ ∃ r < 128, ∃ p < 512, l = .cell c r p := by
  unfold cells; simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨fun ⟨r, hr, p, hp, h⟩ => ⟨r, hr, p, hp, h.symm⟩, fun ⟨r, hr, p, hp, h⟩ => ⟨r, hr, p, hp, h.symm⟩⟩
theorem in_plate {c a : Nat} {l : Loc} : l ∈ plate c a ↔ ∃ r < 128, ∃ p < 128, l = .cell c r (a + p) := by
  unfold plate; simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨fun ⟨r, hr, p, hp, h⟩ => ⟨r, hr, p, hp, h.symm⟩, fun ⟨r, hr, p, hp, h⟩ => ⟨r, hr, p, hp, h.symm⟩⟩
theorem mem_prob {c u i : Nat} {l : Loc} : l ∈ probOf c u i ↔ ∃ r < 128, ∃ j < 8, l = .cell c r (64 + 128 * u + 8 * i + j) := by
  unfold probOf; simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨fun ⟨r, hr, p, hp, h⟩ => ⟨r, hr, p, hp, h.symm⟩, fun ⟨r, hr, p, hp, h⟩ => ⟨r, hr, p, hp, h.symm⟩⟩

/-- What a product does with a tile that it adds to: it writes numbers there, or reads what it adds to. -/
def AddsTo {E : Type} (acc : Bool) (o : Op E .unit) : Prop := (∃ v : Nat, o = .write .weak v) ∨ acc = true ∧ ∃ v, o = .read .weak (.feed .acc) v

/-- **The uses of cell `(r, p)` of block `c`**, with their places: the grant and the freeing; a product of scores into its half, or a read of probabilities by a product of sums, or that product's sums; a lane's load of scores, store of probabilities, load and store again of sums, last load of sums. -/
inductive Cel (k : KLaunch) (q : Call) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Item)) (F' : Thread k → List Item) (H : Exec (ids (Thread k) Nat Nat Loc) E) (c r p : Nat) (e : E) : Prop
  | grant {t x i s v b} (D : Do k q runs P ts F' H t x i 3 (.acc ⟨cells c, .rmw .weak (.alloc b 16) none v⟩) e) (hx : x.act = .alloc s) (h0 : ln t = 0) (hc : t.1.val = c)
  | free {t x i s v} (D : Do k q runs P ts F' H t x i 2 (.acc ⟨cells c, .rmw .weak (.dealloc 0 0 16) none v⟩) e) (hx : x.act = .dealloc s) (h0 : ln t = 0) (hc : t.1.val = c)
  | score {t x i i0 b1 t1 j u n st} (D : Do k q runs P ts F' H t x i 0 (.issue (.mma (128 * u) (128, 128))) i0) (he : H.ev e = .unit i0 b1) (hc : t.1.val = c) (hl : Lead runs t) (hx : x.toEntry = ⟨t1 + 1, j, sAt j u + n, .scores u st n⟩)
      (ht : t1 < (world runs c).T) (hj : j < (world runs c).n k q c t1) (hu : u < 2) (hn : n < 8) (hb : AddsTo (decide (n ≠ 0)) b1.op) (hf : b1.fp = plate c (128 * u)) (hp : 128 * u ≤ p ∧ p < 128 * u + 128) : Cel k q runs P ts F' H c r p e
  | prob {t x i i0 b1 t1 j u n st ac v} (D : Do k q runs P ts F' H t x i 0 (.issue (.mma (256 + 128 * u) (128, 128))) i0) (he : H.ev e = .unit i0 b1) (hc : t.1.val = c) (hl : Lead runs t) (hx : x.toEntry = ⟨t1 + 1, j, mAt k q c (world runs c) t1 j u + if n < 6 then 6 + n else 8 + n, .sums u st n ac⟩)
      (ht : t1 < (world runs c).T) (h1 : 1 ≤ j) (hj : j ≤ (world runs c).n k q c t1) (hu : u < 2) (hn : n < 8) (hb : b1.op = .read .weak (.feed .tmem) v) (hf : b1.fp = probOf c u n) (hp : 64 + 128 * u + 8 * n ≤ p ∧ p < 64 + 128 * u + 8 * n + 8) : Cel k q runs P ts F' H c r p e
  | sum {t x i i0 b1 t1 j u n st} (D : Do k q runs P ts F' H t x i 0 (.issue (.mma (256 + 128 * u) (128, 128))) i0) (he : H.ev e = .unit i0 b1) (hc : t.1.val = c) (hl : Lead runs t) (hx : x.toEntry = ⟨t1 + 1, j, mAt k q c (world runs c) t1 j u + if n < 6 then 6 + n else 8 + n, .sums u st n (decide (n ≠ 0) || decide (j ≠ 1))⟩)
      (ht : t1 < (world runs c).T) (h1 : 1 ≤ j) (hj : j ≤ (world runs c).n k q c t1) (hu : u < 2) (hn : n < 8) (hb : AddsTo (decide (n ≠ 0) || decide (j ≠ 1)) b1.op) (hf : b1.fp = plate c (256 + 128 * u)) (hp : 256 + 128 * u ≤ p ∧ p < 256 + 128 * u + 128) : Cel k q runs P ts F' H c r p e
  | ld {t x i i0 t1 j n s v} (D : Do k q runs P ts F' H t x i 0 (.issue .tcLd) i0) (he : H.ev e = .unit i0 ⟨[.cell c r p], .read .weak (.feed .tmem) v⟩) (hc : t.1.val = c) (hw : wp t < 8) (hx : x.toEntry = ⟨t1 + 1, j, 3 + n, .tcld s (128 * (wp t / 4) + 32 * n) 32⟩)
      (ht : t1 < (world runs c).T) (hj : j < (world runs c).n k q c t1) (hn : n < 4) (hr : r = 32 * (wp t % 4) + ln t) (hp : 128 * (wp t / 4) + 32 * n ≤ p ∧ p < 128 * (wp t / 4) + 32 * n + 32) : Cel k q runs P ts F' H c r p e
  | st {t x i i0 t1 j n s} {v : Nat} (D : Do k q runs P ts F' H t x i 0 (.issue .tcSt) i0) (he : H.ev e = .unit i0 ⟨[.cell c r p], .write .weak v⟩) (hc : t.1.val = c) (hw : wp t < 8) (hx : x.toEntry = ⟨t1 + 1, j, if n < 3 then 9 + n else 15, .tcst s (128 * (wp t / 4) + 64 + 16 * n) 16⟩)
      (ht : t1 < (world runs c).T) (hj : j < (world runs c).n k q c t1) (hn : n < 4) (hr : r = 32 * (wp t % 4) + ln t) (hp : 128 * (wp t / 4) + 64 + 16 * n ≤ p ∧ p < 128 * (wp t / 4) + 64 + 16 * n + 16) : Cel k q runs P ts F' H c r p e
  | again {t x i i0 t1 j u n s p2 p3} {w : Bool} {b1 : Access Loc E .unit} (D : Do k q runs P ts F' H t x i 0 (.issue (if w then .tcSt else .tcLd)) i0) (he : H.ev e = .unit i0 b1) (hc : t.1.val = c) (hw : 8 ≤ wp t ∧ wp t < 12)
      (hx : x.toEntry = ⟨t1 + 1, j, 50 * u + 5 + 2 * n + (if w then 1 else 0), if w then .tcst s (256 + 128 * u + 16 * n) 16 else .tcld s (256 + 128 * u + 16 * n) 16⟩)
      (ht : t1 < (world runs c).T) (h1 : 1 ≤ j) (hj : j < (world runs c).n k q c t1) (hu : u < 2) (hn : n < 8)
      (hs : (⟨t1 + 1, j, 50 * u + 4, .fence .tcAfter⟩ : Entry) ∈ prog k q c (world runs c) (wp t) (ln t) ∧ (⟨t1 + 1, j, 50 * u + 25, .tcwait p2 true⟩ : Entry) ∈ prog k q c (world runs c) (wp t) (ln t) ∧ (⟨t1 + 1, j, 50 * u + 26, .tcwait p3 false⟩ : Entry) ∈ prog k q c (world runs c) (wp t) (ln t))
      (hb : if w then ∃ v : Nat, b1.op = .write .weak v else ∃ v, b1.op = .read .weak (.feed .tmem) v) (hf : b1.fp = [.cell c r p]) (hr : r = 32 * (wp t % 4) + ln t) (hp : 256 + 128 * u + 16 * n ≤ p ∧ p < 256 + 128 * u + 16 * n + 16) : Cel k q runs P ts F' H c r p e
  | out {t x i i0 t1 u n s v} (D : Do k q runs P ts F' H t x i 0 (.issue .tcLd) i0) (he : H.ev e = .unit i0 ⟨[.cell c r p], .read .weak (.feed .tmem) v⟩) (hc : t.1.val = c) (hw : 8 ≤ wp t ∧ wp t < 12) (hx : x.toEntry = ⟨t1 + 1, (world runs c).n k q c t1, 50 * u + 7 + 3 * n, .tcld s (256 + 128 * u + 16 * n) 16⟩)
      (ht : t1 < (world runs c).T) (hu : u < 2) (hn : n < 8) (hr : r = 32 * (wp t % 4) + ln t) (hp : 256 + 128 * u + 16 * n ≤ p ∧ p < 256 + 128 * u + 16 * n + 16) : Cel k q runs P ts F' H c r p e

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q pre runs H P Q ts F' z) {t u v : Thread k} {i i' j j' m n p c g r : Nat} {x x' : Item} {rc : Rec} {e e' i0 i1 a b : E} {y y' : Ev Loc} {en en' : Entry} {op op' : AsyncOp} {b1 b2 : Access Loc E .unit}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k q runs P ts F' H

theorem world_at (ht : isTc x.act = true) (D : Doo t x i j y e) : TcU k q t.1 (wld runs t) (wp t) (ln t) x.toEntry := by
  obtain ⟨⟨_, hs⟩, -⟩ := D
  have hm := W.ent hs.came
  by_cases h8 : 8 ≤ wp t ∧ wp t < 12
  · exact tc8 h8 hm ht
  · exact ((tc_else (W.wp_lt t) h8).all _ hm).at_ ht

/-- What an entry of work issues. -/
theorem issue_of (D : Doo t x i 0 (.issue op) i0) : (∀ m p n, x.act = .tcld m p n → op = .tcLd) ∧ (∀ m p n, x.act = .tcst m p n → op = .tcSt) ∧ (∀ u s n, x.act = .scores u s n → op = .mma (128 * u) (128, 128)) ∧ ∀ u s n ac, x.act = .sums u s n ac → op = .mma (256 + 128 * u) (128, 128) := by
  obtain ⟨⟨r1, hs⟩, hev⟩ := D
  obtain ⟨_, _, heq, hr1, j1, hj1⟩ := W.V.of_own hev
  cases heq
  rw [hs.rec_] at hr1; cases hr1
  have hi := hs.is
  unfold Is at hi
  refine ⟨fun m p n h => ?_, fun m p n h => ?_, fun u s n h => ?_, fun u s n ac h => ?_⟩ <;> rw [h] at hi <;> cases hi <;> rcases j1 with _ | j1 <;> simp at hj1 <;> exact hj1.symm

variable (hP : ∀ t, P t = runs t)
include hP

/-- **What an access of a cell is.** -/
theorem cel_at (hi : ¬H.IsInit e) (hl : H.In e (.cell c r p)) : r < 128 ∧ p < 512 ∧ Cel k q runs P ts F' H c r p e := by
  have nb {c' o n : Nat} (h : Loc.cell c r p ∈ by_ c' o n) : False := by obtain ⟨p, h, -⟩ := mem_by.1 h; rw [sm_eq] at h; cases h
  cases hev : H.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r0 k1 y =>
    have hl' : Loc.cell c r p ∈ y.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    cases y with
    | acc b =>
      rcases W.evo hev with ⟨x, i, rfl, D, ha⟩ | ⟨-, -, h⟩ | h | h
      · generalize hx : x.act = a at ha
        have two {l1 l2 : Loc} (h : l1 ∈ [l2]) : l1 = l2 := List.mem_singleton.1 h
        cases ha
        case grant h0 => obtain ⟨r', hr, p', hp, h⟩ := in_cells.1 hl'; cases h; exact ⟨hr, hp, .grant D hx h0 rfl⟩
        case freeCells h0 => obtain ⟨r', hr, p', hp, h⟩ := in_cells.1 hl'; cases h; exact ⟨hr, hp, .free D hx h0 rfl⟩
        case stl hg =>
          exfalso
          obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hl'
          obtain ⟨_, _, -, -, -, h⟩ := allocLoc_byte (hg.2 n _ hn); cases h
        case init | test | wait | arrive | told | handle | ld | st | stv | handleW => exact (nb hl').elim
        all_goals cases two hl'
      · obtain ⟨_, _, _, _, h⟩ := h _ hl'; cases h
      · simp only [Ev.fp] at hl'; rw [h] at hl'; cases hl'
      · obtain ⟨_, _, _, h⟩ := h _ hl'; cases h
    | meet l' o ins =>
      exfalso
      obtain ⟨i, r1, rfl, hr, j, hj⟩ := W.V.of_own hev
      obtain ⟨_, m, -, -, h⟩ := (Warp.later_meets (W.V.later t).choose_spec).2 l' o ins (Warp.meetIn_of_ownAt (rs := runs) (t := t) (i := i) (k := k1) (j := j) (by simp [ownAt, hr, hj]))
      simp only [Ev.fp, List.mem_singleton] at hl'
      rw [← hl'] at h; cases h
    | _ => simp [Ev.fp] at hl'
  | unit i0 b =>
    have hl' : Loc.cell c r p ∈ b.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    rcases W.evu hev with ⟨t, x, i, j, op, b0, hw⟩ | ⟨-, t, i, y, r1, h0, hr, hn⟩
    · have D := hw.issue
      have hop := W.issue_of D
      have hread := hw.read; have hwrite := hw.write
      have hfp := hw.fp
      have ha := hw.acc
      rw [hfp] at hl'
      obtain ⟨fp, o⟩ := b
      simp only at hfp hread hwrite; subst hfp
      have hln : ln t < 32 := Nat.mod_lt _ (by decide)
      have hT := W.world_at (x := x) (t := t) (y := .issue op) (j := 0) (i := i) (e := i0)
      generalize hx : x.act = a at ha
      -- what a product does to its tile
      have adds {tm ac : Bool} {A B : Fp} {a0 : Nat} {U : List (Access Loc Nat .unit)} (hU : Product t.1 a0 A B tm ac U) (hj : U[j]? = some b0) (hA : tm = true ∨ Loc.cell c r p ∉ A) (hB : Loc.cell c r p ∉ B) :
          (tm = true ∧ b0.fp = A ∧ ∃ v, o = .read .weak (.feed .tmem) v) ∨ b0.fp = plate t.1 a0 ∧ AddsTo ac o := by
        obtain ⟨vA, vB, vC, ws, f, -, rfl, -⟩ := hU
        rcases List.mem_append.1 (List.mem_of_getElem? hj) with h | h
        · rcases List.mem_append.1 h with h | h
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl
            · rcases hA with rfl | hA
              · exact .inl ⟨rfl, rfl, _, hread _ _ _ rfl⟩
              · exact (hA hl').elim
            · exact (hB hl').elim
          · cases ac with
            | false => cases h
            | true => obtain rfl := List.mem_singleton.1 h; exact .inr ⟨rfl, .inr ⟨rfl, _, hread _ _ _ rfl⟩⟩
        · obtain rfl := List.mem_singleton.1 h; exact .inr ⟨rfl, .inl ⟨_, hwrite _ _ rfl⟩⟩
      have nr {o i : Nat} : Loc.cell c r p ∉ rowsOf t.1 o i := fun h => by
        unfold rowsOf at h; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
        obtain ⟨_, -, _, -, _, -, h⟩ := h; rw [sm_eq] at h; cases h
      have nc {o i : Nat} : Loc.cell c r p ∉ colsOf t.1 o i := fun h => by
        unfold colsOf at h; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
        obtain ⟨_, -, _, -, _, -, h⟩ := h; rw [sm_eq] at h; cases h
      cases ha
      case tcld s a n i' v hi' =>
        obtain rfl := hop.1 _ _ _ hx
        obtain rfl := hread _ _ _ rfl
        cases List.mem_singleton.1 hl'
        have hT := hT (by rw [hx]; rfl) D
        obtain ⟨⟨t1, j1, s1, act⟩, m1⟩ := x
        simp only at hx hT; subst hx
        cases hT with
        | ld hw1 ht hj hi => exact ⟨by omega, by omega, .ld D hev rfl hw1 rfl ht hj hi rfl (by omega)⟩
        | ald hw1 ht h1 hj hu hi hs => exact ⟨by omega, by omega, .again (w := false) D hev rfl hw1 rfl ht h1 hj hu hi hs ⟨_, rfl⟩ rfl rfl (by omega)⟩
        | out hw1 ht hu hi => exact ⟨by omega, by omega, .out D hev rfl hw1 rfl ht hu hi rfl (by omega)⟩
      case tcst s a n i' v hi' =>
        obtain rfl := hop.2.1 _ _ _ hx
        obtain rfl := hwrite _ _ rfl
        cases List.mem_singleton.1 hl'
        have hT := hT (by rw [hx]; rfl) D
        obtain ⟨⟨t1, j1, s1, act⟩, m1⟩ := x
        simp only at hx hT; subst hx
        cases hT with
        | st hw1 ht hj hi => exact ⟨by omega, by omega, .st D hev rfl hw1 rfl ht hj hi rfl (by omega)⟩
        | ast hw1 ht h1 hj hu hi hs => exact ⟨by omega, by omega, .again (w := true) D hev rfl hw1 rfl ht h1 hj hu hi hs ⟨_, rfl⟩ rfl rfl (by omega)⟩
      case scores u s n U hU hj =>
        obtain rfl := hop.2.2.1 _ _ _ hx
        have hT := hT (by rw [hx]; rfl) D
        obtain ⟨⟨t1, j1, s1, act⟩, m1⟩ := x
        simp only at hx hT; subst hx
        rcases adds hU hj (.inr nr) nr with ⟨h, -⟩ | ⟨h, hb⟩
        · cases h
        · have hl2 := hl'
          rw [h] at hl2
          obtain ⟨r', hr, p', hp, h'⟩ := in_plate.1 hl2; cases h'
          cases hT with
          | scores hw1 hl1 ht hj hu hi => exact ⟨hr, by omega, .score D hev rfl ⟨hw1, hl1⟩ rfl ht hj hu hi hb h (by omega)⟩
      case sums u s n ac U hU hj =>
        obtain rfl := hop.2.2.2 _ _ _ _ hx
        have hT := hT (by rw [hx]; rfl) D
        obtain ⟨⟨t1, j1, s1, act⟩, m1⟩ := x
        simp only at hx hT; subst hx
        rcases adds hU hj (.inl rfl) nc with ⟨-, h, v, rfl⟩ | ⟨h, hb⟩
        · have hl2 := hl'
          rw [h] at hl2
          obtain ⟨r', hr, p', hp, h'⟩ := mem_prob.1 hl2; cases h'
          cases hT with
          | sums hw1 hl1 ht h1 hj hu hi => exact ⟨hr, by omega, .prob D hev rfl ⟨hw1, hl1⟩ rfl ht h1 hj hu hi rfl h (by omega)⟩
        · have hl2 := hl'
          rw [h] at hl2
          obtain ⟨r', hr, p', hp, h'⟩ := in_plate.1 hl2; cases h'
          cases hT with
          | sums hw1 hl1 ht h1 hj hu hi => exact ⟨hr, by omega, .sum D hev rfl ⟨hw1, hl1⟩ rfl ht h1 hj hu hi hb h (by omega)⟩
      case loadS | commit | askS | askW => exact (nb hl').elim
      case loadW hm => exact (nb ((hm.whole _).1 (.inl hl'))).elim
      case loadZ hm _ => exact (nb ((hm.whole _).1 (.inr hl'))).elim
      case storeR hm => exact (nb (hm.source _ hl')).elim
      case loadR hm =>
        exfalso
        obtain ⟨_, _, _, h⟩ := hm.source _ hl'
        obtain ⟨_, _, -, -, -, h⟩ := allocLoc_byte h.2.2.2.2; cases h
      case storeW hm =>
        exfalso
        obtain ⟨_, _, _, -, -, -, h⟩ := (hm.place _).1 hl'
        obtain ⟨_, _, -, -, -, h⟩ := allocLoc_byte h.2.2.2; cases h
    · exfalso
      rcases W.seen_or hP hr with hq | hs
      · obtain ⟨t', i', n, j, r2, y', b0, h0', hr', -, hb, -⟩ := W.V.of_unit hev
        rw [h0] at h0'; cases h0'
        rw [hr] at hr'; cases hr'
        rw [hq.1] at hb; cases hb
      · exact hn hs
end Play
end Lachesis.FA4Causal
