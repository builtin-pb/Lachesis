import Kernels.MoeGemmSecond.Words

/-! # The cells of Tensor Memory

A block's cells are granted before the loops and freed after them. In them, one lane copies the scales and has the products added; the warps that store read a tile's sums when its products are committed, and the next products into those columns wait until they have.
-/

namespace Lachesis.MoeGemmSecond
open Front Exec GemmListener.Ring
open Flow (State)

variable {k : KLaunch} {d : KDecoded}

namespace Play
variable {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}

/-- The columns of a copy of scales of kind `β`. -/
def colOfB (β : Nat) : Nat := 248 + 4 * β

/-- What an access of block `c`'s cell in column `q` is: a grant, a free, a product's write, its read of the sum, its read of scales, a copy of scales, a load; the last five with their step and place in it. -/
inductive Cel (k : KLaunch) (d : KDecoded) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Entry)) (H : Exec (ids (Thread k) Nat Nat Loc) E) (c r q : Nat) (e : E) : Prop
  | grant {t x i j n v p} (D : Do k d runs P ts H t x i j (.acc ⟨cells (ld c) ++ cells (ld c + 1), .rmw .weak (.alloc n 16) none v⟩) e) (hq : x.act = .alloc p) (hj : 1 < j) (h0 : ln t = 0) (hc : t.1.val = ld c)
  | free {t x i v p} (D : Do k d runs P ts H t x i 2 (.acc ⟨cells c, .rmw .weak (.dealloc (c % 2) 0 16) none v⟩) e) (hq : x.act = .dealloc p) (h0 : ln t = 0) (hc : t.1.val = c)
  | sum {t x i i0 g j} {b : Access Loc E .unit} (D : Do k d runs P ts H t x i 0 (.issue (.mma (128 * (g / 16 % 2)) (256, 128))) i0) (hw : wp t = 1) (hl : Lead t) (hc : t.1.val = ld c) (hg : g < 16 * its k c) (hn : x.ph = 1 ∧ x.n = 64 * g + 13 + j ∧ j < 4) (he : H.ev e = .unit i0 b)
      (hq : 128 * (g / 16 % 2) ≤ q ∧ q < 128 * (g / 16 % 2) + 128) (hb : (∃ n, b.op = .write .weak n) ∨ (0 < j ∨ g % 16 ≠ 0) ∧ ∃ v, b.op = .read .weak (.feed .acc) v) (hf : ∀ l, l ∈ b.fp ↔ ∃ r < 128, ∃ q < 128, l = .cell c r (128 * (g / 16 % 2) + q)) : Cel k d runs P ts H c r q e
  | scale {t x i i0 g j} {b : Access Loc E .unit} (D : Do k d runs P ts H t x i 0 (.issue (.mma (128 * (g / 16 % 2)) (256, 128))) i0) (hw : wp t = 1) (hl : Lead t) (hc : t.1.val = ld c) (hg : g < 16 * its k c) (hn : x.ph = 1 ∧ x.n = 64 * g + 13 + j ∧ j < 4) (he : H.ev e = .unit i0 b)
      (hq : 256 ≤ q) (hb : ∃ v, b.op = .read .weak (.feed .tmem) v) (hf : b.fp = scaleA c ∨ b.fp = scaleB c) : Cel k d runs P ts H c r q e
  | cp {t x i i0 g β w} {b : Access Loc E .unit} (D : Do k d runs P ts H t x i 0 (.issue (.tcCp true)) i0) (hw : wp t = 1) (hl : Lead t) (hc : t.1.val = ld c) (hg : g < 16 * its k c ∧ g % 4 = 0) (hβ : β = 2 ∨ β = 3) (hn : x.ph = 1 ∧ x.n = 64 * g + 7 + β) (he : H.ev e = .unit i0 b)
      (hq : colOfB β ≤ q ∧ q < colOfB β + 4) (hb : ∃ a, b.op = .copy a) (hw4 : w < 4 ∧ 32 * w ≤ r ∧ r < 32 * w + 32) (hf : b.fp = (List.range 32).flatMap fun r => (List.range 4).map fun j => .cell c (32 * w + r) (colOfB β + j)) : Cel k d runs P ts H c r q e
  | load {t x i i0 g b h v} (D : Do k d runs P ts H t x i 0 (.issue .tcLd) i0) (hw : 3 < wp t) (hc : t.1.val = c) (hg : g < 8 * its k c) (hn : x.ph = 1 ∧ x.n = 64 * g + 6 + b + 4 * h ∧ b < 2 ∧ h < 2) (he : H.ev e = .unit i0 ⟨[.cell c r q], .read .weak (.feed .tmem) v⟩)
      (hq : 128 * (g / 8 % 2) ≤ q ∧ q < 128 * (g / 8 % 2) + 128) : Cel k d runs P ts H c r q e

variable (W : Play k d pre runs H P Q ts F' z) {t u v : Thread k} {i i' j j' k' c o m n p g β κ κ' q r : Nat} {x x' : Entry} {e e' a b f i0 i1 : E} {y y' : Ev Loc} {l : Loc}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H

variable (hP : ∀ t, P t = runs t)
include hP

/-- **What an access of a cell is.** -/
theorem cel_at (hi : ¬H.IsInit e) (hl : H.In e (.cell c r q)) : c < 148 ∧ r < 128 ∧ q < 512 ∧ Cel k d runs P ts H c r q e := by
  have nb {c' o n : Nat} (h : Loc.cell c r q ∈ by_ c' o n) : False := by obtain ⟨p, h, -⟩ := mem_by.1 h; rw [sm_eq] at h; cases h
  cases hev : H.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r0 k1 y =>
    obtain ⟨i, _, _, rfl, -, -⟩ := W.he.own_at hev
    have hl' : Loc.cell c r q ∈ y.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    have hct := W.set.cta t
    cases y with
    | acc b =>
      rcases W.evo hev with ⟨x, rc, j, hs, hj, ha⟩ | ⟨-, -, h⟩ | ⟨_, -, -, _, h⟩
      · have D : Doo t x i k1 (.acc b) e := ⟨⟨_, hs⟩, hev⟩
        generalize hx : x.act = a at ha
        cases ha
        case cells p v b h0 hc2 hb hj1 =>
          have h2 : ld t.1 = t.1 := by unfold ld; omega
          rcases List.mem_append.1 hl' with h | h <;> obtain ⟨r', hr, q', hq, h⟩ := mem_cells.1 h <;> cases h
          · exact ⟨hct, hr, hq, .grant (by rw [h2]; exact D) hx hj1 h0 h2.symm⟩
          · have h3 : ld (t.1 + 1) = t.1 := by unfold ld; omega
            exact ⟨by omega, hr, hq, .grant (by rw [h3]; exact D) hx hj1 h0 h3.symm⟩
        case freeCells p v h0 => obtain ⟨r', hr, q', hq, h⟩ := mem_cells.1 hl'; cases h; exact ⟨hct, hr, hq, .free D hx h0 rfl⟩
        case mat hf => obtain ⟨_, _, _, _, rfl⟩ := mem_stFps hf; exact (nb hl').elim
        case init | test | wait | arrive | ld | stv | ptr | ptrPut => exact (nb hl').elim
        all_goals cases List.mem_singleton.1 hl'
      · rcases (h _ hl').kinds with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      · subst h; cases List.mem_singleton.1 hl'
    | meet l' o ins =>
      exfalso
      obtain ⟨_, m, -, -, h⟩ := (Warp.later_meets (W.later t).choose_spec).2 l' o ins (by
        obtain ⟨r, j, hr, hj, -⟩ := W.own hev
        exact Warp.meetIn_of_ownAt (rs := runs) (t := t) (i := i) (k := k1) (j := j) (by simp [ownAt, hr, hj]))
      simp only [Ev.fp, List.mem_singleton] at hl'
      rw [← hl'] at h; cases h
    | _ => simp [Ev.fp] at hl'
  | unit i0 b =>
    have hl' : Loc.cell c r q ∈ b.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    rcases W.evu hev with ⟨t, i, x, rc, u, j, c1, b0, hw⟩ | ⟨t, _, _, v, h, -, rc, hrc⟩
    · have hop := hw.op
      have hread := hw.read; have hcopy := hw.copy; have hwrite := hw.write
      have hfp := hw.fp
      have hct := W.set.cta t
      have hst := stands _ _ _ _ hw.seen.mem
      have ha := hw.acc
      have D : Doo t x i 0 (.issue c1) i0 := ⟨⟨_, hw.seen⟩, hw.issue⟩
      rw [hfp] at hl'
      generalize hx : x.act = a at ha hop
      cases ha
      case tcld p A q' v hq' =>
        obtain ⟨hw1, hph, g, hg, b1, hb1, h1, hh1, hn, rfl⟩ := at_tcld hst hx
        have hwt : wp t < 8 := W.wp_lt t
        have hln : ln t < 32 := Nat.mod_lt _ (by decide)
        have e1 := hread _ _ _ rfl
        cases hop
        have e2 := List.mem_singleton.1 hl'; subst e2
        unfold ldCells at hq'
        obtain ⟨j1, hj1, h⟩ := List.mem_map.1 hq'
        rw [List.mem_range] at hj1
        simp only [Loc.cell.injEq] at h
        obtain ⟨rfl, h2, h3⟩ := h
        obtain ⟨fp, op⟩ := b
        simp only at hfp e1; subst hfp e1
        have hA : ((wp t - 4) * 2 ^ 21 + 128 * (g / 8 % 2) + 16 * (g % 8) + 8 * h1 + 2 ^ 20 * b1) / 2 ^ 16 = 32 * (wp t - 4) + 16 * b1 ∧ ((wp t - 4) * 2 ^ 21 + 128 * (g / 8 % 2) + 16 * (g % 8) + 8 * h1 + 2 ^ 20 * b1) % 2 ^ 16 = 128 * (g / 8 % 2) + 16 * (g % 8) + 8 * h1 := by omega
        rw [hA.1] at h2; rw [hA.2] at h3
        exact ⟨hct, by omega, by omega, .load D hw1 rfl hg ⟨hph, hn, hb1, hh1⟩ hev (by omega)⟩
      case loadS hs => obtain ⟨_, _, h⟩ := (hs.2 _ hl').heap; cases h
      case loadW hg => exact (nb ((hg _).1 hl')).elim
      case loadE | commit => exact (nb hl').elim
      case storeS hs => exact (nb ((hs _).1 hl')).elim
      case storeW hg => obtain ⟨_, _, h⟩ := ((hg _).1 hl').heap; cases h
      case cpS _ _ _ hs => exact (nb (hs _ hl')).elim
      case cpW o col h w hh hq =>
        obtain ⟨hw1, hc2, he, hph, g, hg, h4, β, hβ, hn, rfl, rfl⟩ := at_cp hst hx
        obtain ⟨a1, e1, -⟩ := hcopy _ rfl
        simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hl'
        obtain ⟨r1, hr1, j1, hj1, h1⟩ := hl'
        cases h1
        cases hop
        have h2 : ld (ld t.1 + h) = t.1 := by unfold ld; omega
        have hc148 : ld t.1 + h < 148 := by unfold ld; omega
        exact ⟨hc148, by omega, by omega, .cp (w := w) D hw1 he h2.symm ⟨by rw [W.its_ld (c := ld t.1 + h) (o := t.1) (by rw [h2]; unfold ld; omega)]; exact hg, h4⟩ hβ ⟨hph, hn⟩ hev (by unfold colOfB; omega) ⟨a1, e1⟩ ⟨hq, by omega, by omega⟩ hfp⟩
      case mma s A acc U hh hU hj =>
        obtain ⟨rs, ds, n, rfl, -, hds, hrs, -⟩ := hU.parts
        obtain ⟨hw1, hc2, he, hph, g, hg, rfl, rfl, j1, hj1, hn, hacc⟩ := at_mma hst hx
        cases hop
        have h2 : ld (ld t.1 + u) = t.1 := by unfold ld; omega
        have hc148 : ld t.1 + u < 148 := by unfold ld; omega
        have hits : its k (ld t.1 + u) = its k t.1 := W.its_ld (by rw [h2]; unfold ld; omega)
        have scal (hs : b0.fp = scaleA (ld t.1 + u) ∨ b0.fp = scaleB (ld t.1 + u)) : c = ld t.1 + u ∧ r < 128 ∧ 256 ≤ q ∧ q < 264 := by
          rcases hs with hs | hs <;> rw [hs] at hl'
          · unfold scaleA at hl'; obtain ⟨r1, h1, h⟩ := List.mem_map.1 hl'; rw [List.mem_range] at h1; cases h; exact ⟨rfl, by omega, by omega, by omega⟩
          · unfold scaleB at hl'; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hl'; obtain ⟨_, _, _, _, h⟩ := hl'; cases h; exact ⟨rfl, by omega, by omega, by omega⟩
        rcases List.mem_append.1 (List.mem_of_getElem? hj) with hj | hj
        · obtain ⟨op, v, hopr, hne, h7⟩ := hrs _ hj
          have e1 := hread _ _ _ hopr
          rcases h7 with ⟨-, b1, hb1, h⟩ | ⟨rfl, hac, h⟩ | ⟨rfl, h⟩
          · obtain ⟨o, h6, h'⟩ := h _ hl'; rw [sm_eq] at h6; cases h6
          · obtain ⟨r1, hr1, q1, hq1, h8⟩ := (hds _).1 ((h _).1 hl')
            cases h8
            refine ⟨hc148, hr1, by omega, .sum D hw1 he h2.symm (by rw [hits]; exact hg) ⟨hph, hn, hj1⟩ hev ⟨by omega, by omega⟩ (.inr ⟨?_, v, e1⟩) fun l => by rw [hfp, h, hds]⟩
            by_contra hh
            have := hacc.2 (by omega); rw [this] at hac; cases hac
          · obtain ⟨rfl, h3, h4, h5⟩ := scal h
            exact ⟨hc148, h3, by omega, .scale D hw1 he h2.symm (by rw [hits]; exact hg) ⟨hph, hn, hj1⟩ hev h4 ⟨v, e1⟩ (by rw [hfp]; exact h)⟩
        · obtain rfl := List.mem_singleton.1 hj
          obtain ⟨r1, hr1, q1, hq1, h8⟩ := (hds _).1 hl'
          cases h8
          exact ⟨hc148, hr1, by omega, .sum D hw1 he h2.symm (by rw [hits]; exact hg) ⟨hph, hn, hj1⟩ hev ⟨by omega, by omega⟩ (.inl ⟨n, hwrite _ _ rfl⟩) fun l => by rw [hfp, hds]⟩
    · exfalso
      rw [hP] at hrc
      have := (List.getElem?_eq_some_iff.1 hrc).1; omega
end Play
end Lachesis.MoeGemmSecond
