import Kernels.MoeGemmSecond.Shared
import Kernels.MoeGemmSecond.Loads

/-! # The host's memory

What the kernel reads of it nobody writes; and no two stores of the product write one byte.
-/

namespace Lachesis.MoeGemmSecond
open Front Exec GemmListener.Ring
open Flow (State)

section
variable {k : KLaunch} {d : KDecoded}

theorem exists_here {i : Nat} : ∀ n, i < 56 * pre k n → n ≤ 32 → ∃ G, Here k i G
  | 0, h, _ => by simp [pre] at h
  | n + 1, h, hn => by
    by_cases h' : i < 56 * pre k n
    · exact exists_here n h' (by omega)
    · exact ⟨n, by omega, by omega, h⟩

/-- A block's tiles are tiles. -/
theorem tile_here {c it : Nat} (hc : it < its k c) : ∃ G, Here k (c + 148 * it) G := by
  refine exists_here 32 ?_ (Nat.le_refl _)
  unfold its tiles ld at hc; omega

/-- **A tile is told by its place in the output.** -/
theorem tile_inj (h : Setup k d) {i i' G G' : Nat} (hG : Here k i G) (hG' : Here k i' G') {j j' : Nat} (hj : j < 128) (hj' : j' < 128) (hx : tileX k i = tileX k i') (hy : tileY k i + j = tileY k i' + j') : i = i' ∧ j = j' := by
  obtain ⟨m, r, ω, X, Y, hT⟩ := hG.tile h
  obtain ⟨m', r', ω', X', Y', hT'⟩ := hG'.tile h
  rw [hT.x, hT'.x] at hx; rw [hT.y, hT'.y] at hy; subst hx
  have hM := (roomM h).1
  have h1 := hT.low.2.2.1; have h1' := hT'.low.2.2.1
  have h2 := hT.eY; have h2' := hT'.eY
  have hGG : G = G' := by
    have e1 : (Y + j) / M k = G := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul]; omega)
    have e2 : (Y' + j') / M k = G' := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul]; omega)
    rw [← e1, ← e2, hy]
  subst hGG
  obtain rfl : m = m' := hT.em.trans hT'.em.symm
  have hr1 := hT.er; have hr2 := hT'.er
  have hx1 := hT.eX; have hx2 := hT'.eX
  have l1 := hG.lo; have l2 := hG'.lo
  have hp := hT.pos
  have hw := hT.wide; have hw' := hT'.wide; have hc := hT.col; have hc' := hT'.col
  have q0 : r / (16 * m) = r' / (16 * m) ∧ r % (16 * m) % ω = r' % (16 * m) % ω' := by
    generalize r % (16 * m) % ω = A at *; generalize r' % (16 * m) % ω' = A' at *
    generalize r / (16 * m) = B at *; generalize r' / (16 * m) = B' at *
    omega
  obtain rfl : ω = ω' := by rw [hT.width, hT'.width, q0.1]
  have q1 : r % (16 * m) / ω = r' % (16 * m) / ω ∧ j = j' := by omega
  have hr : r = r' := by
    rw [← Nat.div_add_mod r (16 * m), ← Nat.div_add_mod r' (16 * m), q0.1, ← Nat.div_add_mod (r % (16 * m)) ω, ← Nat.div_add_mod (r' % (16 * m)) ω, q1.1, q0.2]
  exact ⟨by omega, q1.2⟩

theorem fixed_init (h : Setup k d) {l : Loc} (hl : Fixed k l) : ∃ n, k.init d l = .num n := by
  rcases hl with ⟨v, hv, j, hj, rfl⟩ | ⟨j, hj, hl⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hv
    exact ⟨_, KLaunch.init_arg h.admits (by rw [h.params]; exact h.par_names) (i := i) (by rw [h.params]; exact hi) j⟩
  · have := h.wordHolds (p := k.arg 0 + 4 * (j / 4)) h.host.counts.2 (by omega) (by omega)
    exact ⟨_, KLaunch.Holds.init h.admits this (j := j % 4) (by omega) (by rw [show k.arg 0 + 4 * (j / 4) + j % 4 = k.arg 0 + j by omega]; exact hl)⟩

/-- A byte of the output. -/
def Out (k : KLaunch) (l : Loc) : Prop := ∃ j < Mat.out.size k, k.allocLoc 1 (Mat.out.base k + j) = some l
theorem out_fixed (h : Setup k d) {l : Loc} (h1 : Out k l) (h2 : Fixed k l) : False := by
  obtain ⟨j, hj, hl⟩ := h1
  rcases h2 with ⟨v, -, j', -, rfl⟩ | ⟨j', hj', hl'⟩
  · obtain ⟨_, _, -, -, -, h⟩ := allocLoc_byte hl; cases h
  · have := KLaunch.allocLoc_inj hl hl'
    have := h.host.apart.1; unfold Apart at this; omega
theorem out_given {l : Loc} (h1 : Out k l) (h2 : Given k d l) : False := by
  obtain ⟨j, hj, hl⟩ := h1; exact h2.2.2 j hj hl
end

namespace Play
variable {k : KLaunch} {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t u : Thread k} {i i' j j' k' c o m n p g β κ κ' : Nat} {x x' : Entry} {r r' : Nat} {e e' a b q f i0 i1 : E} {y y' : Ev Loc} {l : Loc}

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H

/-- Event `e` writes byte `l` of the output: half `b` of round `r` of a block's tile. -/
def Puts (k : KLaunch) (d : KDecoded) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Entry)) (H : Exec (ids (Thread k) Nat Nat Loc) E) (l : Loc) (e : E) : Prop :=
  ∃ (t : Thread k) (x : Entry) (i : Nat) (i0 : E) (fp : Fp) (q : E) (r b : Nat) (rc : Rec) (b1 : Access Loc E .unit), Do k d runs P ts H t x i 0 (.issue .bulkGroup) i0 ∧ Seen k d runs P ts t i x rc ∧ wp t = 4 ∧ Lead t ∧ x.ph = 1 ∧ x.n = 64 * r + 19 + b ∧ r < 8 * its k t.1 ∧ b < 2 ∧ H.ev e = .unit i0 ⟨fp, .copy q⟩ ∧
    OutBox k (tileX k (t.1 + 148 * (r / 8)) + 64 * b) (tileY k (t.1 + 148 * (r / 8)) + 16 * (r % 8)) l ∧ rc.own = [[.issue .bulkGroup]] ∧ H.ev q = .unit i0 b1 ∧ (∀ l ∈ b1.fp, ∃ p < 8192, l = sm t.1 p) ∧ ∃ v, b1.op = .read .weak (.feed .src) v

include W
theorem init_val (hi : H.IsInit e) (hl : H.In e l) : H.wv e = k.init d l := by
  obtain ⟨z, v, hz⟩ := hi
  obtain rfl : l = z := by simpa [Exec.In, Exec.fp, hz] using hl
  rw [Exec.wv, hz, W.he.initial_value hz]; rfl

/-- **What an access of the host's memory is.** -/
theorem heap_at (hi : ¬H.IsInit e) (hl : H.In e l) (hk : (∃ i o, l = .heap i o) ∨ ∃ n j, l = .byte n none j) : (¬H.Writes e ∧ H.Data e ∧ (Fixed k l ∨ Given k d l)) ∨ Puts k d runs P ts H l e := by
  have nsm {c o : Nat} (h : l = sm c o) : False := by rw [sm_eq] at h; rcases hk with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ <;> rw [h'] at h <;> cases h
  have ncell {c r q : Nat} (h : l = .cell c r q) : False := by rcases hk with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ <;> rw [h'] at h <;> cases h
  have nb {c o n : Nat} (h : l ∈ by_ c o n) : False := by obtain ⟨p, h, -⟩ := mem_by.1 h; exact nsm h
  cases hev : H.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r0 k1 y =>
    obtain ⟨i, _, _, rfl, -, -⟩ := W.he.own_at hev
    have hl' : l ∈ y.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    cases y with
    | acc b =>
      rcases W.evo hev with ⟨x, r, j, hs, hj, ha⟩ | ⟨⟨v, hv⟩, -, h⟩ | ⟨_, -, -, _, h⟩
      · exfalso
        have hf := ha.word hl' (fun c o h => nsm h) (fun c r q h => ncell h)
        have h1 : ∀ l', b.fp = [l'] → l' = l := fun l' h => by rw [hf] at h; exact (List.cons.inj h).1.symm
        generalize x.act = a at ha
        cases ha
        case mat hf' => obtain ⟨_, _, _, _, h⟩ := mem_stFps hf'; subst h; exact nb hl'
        case cells => rcases List.mem_append.1 hl' with h | h <;> obtain ⟨_, _, _, _, h⟩ := mem_cells.1 h <;> exact ncell h
        case freeCells => obtain ⟨_, _, _, _, h⟩ := mem_cells.1 hl'; exact ncell h
        case init | test | wait | arrive | ld | stv | ptr | ptrPut => exact nb hl'
        all_goals (rcases hk with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ <;> rw [List.mem_singleton.1 hl'] at h' <;> cases h')
      · obtain ⟨fp, op⟩ := b
        simp only at hv; subst hv
        exact .inl ⟨by simp [Exec.Writes, acc?, hev, Op.writes], .read hev, .inl (h _ hl')⟩
      · subst h; rw [List.mem_singleton.1 hl'] at hk; rcases hk with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ <;> cases h'
    | meet l' o ins =>
      exfalso
      obtain ⟨_, m, -, -, h⟩ := (Warp.later_meets (W.later t).choose_spec).2 l' o ins (by
        obtain ⟨r, j, hr, hj, -⟩ := W.own hev
        exact Warp.meetIn_of_ownAt (rs := runs) (t := t) (i := i) (k := k1) (j := j) (by simp [ownAt, hr, hj]))
      rw [List.mem_singleton.1 hl', h] at hk; rcases hk with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ <;> cases h'
    | _ => simp [Ev.fp] at hl'
  | unit i0 b =>
    have hl' : l ∈ b.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    rcases W.evu hev with ⟨t, i, x, r, u, j, c1, b0, hw⟩ | ⟨t, r, q, v, h, -⟩
    · have hop := hw.op
      have hread := hw.read
      have hcopy := hw.copy
      have hfp := hw.fp
      rw [hw.fp] at hl'
      have hst := stands _ _ _ _ hw.seen.mem
      have ha := hw.acc
      have hd := hw.seen.is
      have D : Doo t x i 0 (.issue c1) i0 := ⟨⟨_, hw.seen⟩, hw.issue⟩
      obtain ⟨fp', op'⟩ := b
      simp only at hfp; subst hfp
      unfold Is at hd
      generalize hx : x.act = a at ha hop hd
      cases ha
      case tcld hq => unfold ldCells at hq; obtain ⟨_, -, rfl⟩ := List.mem_map.1 hq; exact (ncell (List.mem_singleton.1 hl')).elim
      case loadS hs =>
        have h5 := hread _ _ _ rfl
        simp only at h5; subst h5
        exact .inl ⟨by simp [Exec.Writes, acc?, hev, Op.writes], .unit_read hev, .inr (hs.2 _ hl')⟩
      case loadW hg => exact (nb ((hg _).1 hl')).elim
      case loadE | commit => exact (nb hl').elim
      case storeS hs => exact (nb ((hs _).1 hl')).elim
      case storeW o X Y hg =>
        obtain ⟨hw4, he, hph, r1, hr, b1, hb, hn, rfl, rfl, rfl⟩ := at_store hst hx
        obtain ⟨e1, h5, b2, b2', h6, h7, h8, h9⟩ := hcopy _ rfl
        simp only at h5; subst h5
        cases hop
        cases hd with
        | store hs hg' =>
          simp at h6; subst h6
          exact .inr ⟨t, x, i, i0, _, e1, r1, b1, _, b2', D, hw.seen, hw4, he, hph, hn, hr, hb, hev, (hg _).1 hl', rfl, h7, fun l hl => by
            rw [h8] at hl; obtain ⟨p, h, h1, h2⟩ := mem_by.1 ((hs _).1 hl); exact ⟨p, by omega, h⟩, _, h9 _ _ _ rfl⟩
      case cpS _ _ _ hs => exact (nb (hs _ hl')).elim
      case cpW => simp only [List.mem_flatMap, List.mem_map] at hl'; obtain ⟨_, -, _, -, h⟩ := hl'; exact (ncell h.symm).elim
      case mma hh hU hj =>
        obtain ⟨rs, ds, n, rfl, -, hds, hrs, -⟩ := hU.parts
        have cell (h : l ∈ ds) : False := by obtain ⟨_, -, _, -, h⟩ := (hds _).1 h; exact ncell h
        rcases List.mem_append.1 (List.mem_of_getElem? hj) with hj | hj
        · obtain ⟨op, v, hopr, hne, h⟩ := hrs _ hj
          rcases h with ⟨rfl, b1, hb1, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
          · obtain ⟨o, h6, h'⟩ := h _ hl'; exact (nsm h6).elim
          · exact (cell ((h _).1 hl')).elim
          · rcases h with h | h <;> rw [h] at hl'
            · unfold scaleA at hl'; obtain ⟨_, -, h⟩ := List.mem_map.1 hl'; exact (ncell h.symm).elim
            · unfold scaleB at hl'; simp only [List.mem_flatMap, List.mem_map] at hl'; obtain ⟨_, -, _, -, h⟩ := hl'; exact (ncell h.symm).elim
        · obtain rfl := List.mem_singleton.1 hj; exact (cell hl').elim
    · rw [h] at hl'; exact (ncell (List.mem_singleton.1 hl')).elim

theorem Puts.out (h : Puts k d runs P ts H l e) : Out k l := by
  obtain ⟨t, x, i, i0, fp, q, r, b, rc, b1, -, -, -, -, -, -, hr, hb, -, ⟨i1, hi1, j1, hj1, hl⟩, -⟩ := h
  obtain ⟨G, hG⟩ := tile_here (c := t.1) (it := r / 8) (k := k) (by omega)
  obtain ⟨m, r2, ω, X, Y, hT⟩ := hG.tile W.set
  obtain ⟨h1, h2, h3, h4⟩ := hT.low; have h5 := hT.yb; have h7 := hT.eY
  rw [hT.x, hT.y] at hl
  refine ⟨(Y + 16 * (r % 8) + i1) * 14336 + 2 * (X + 64 * b) + j1, ?_, by rw [← hl]; congr 1; omega⟩
  change _ < 32 * M k * (2 * 7168)
  omega

/-- What a given byte is read from is the host's. -/
theorem given_src (hg : Given k d l) (hw : H.Writes e) (hl : H.In e l) : (∃ n, H.wv e = .num n) ∨ H.wv e = .leftover := by
  by_cases hi : H.IsInit e
  · rw [W.init_val hi hl]; exact hg.2.1
  rcases W.heap_at hi hl (.inl hg.1) with h | h
  · exact (h.1 hw).elim
  · exact (out_given (Puts.out W h) hg).elim

/-- **No two stores write one byte of the output.** -/
theorem Puts.one (h : Puts k d runs P ts H l a) (h' : Puts k d runs P ts H l b) : a = b ∨ H.SameUnit a b ∧ H.operand? b = none := by
  obtain ⟨t, x, i, i0, fp, q, r, b0, rc, b1, D, hs, hw, hl, hph, hn, hr, hb, he, ⟨i1, hi1, j1, hj1, hl1⟩, ho, -⟩ := h
  obtain ⟨t', x', i', i0', fp', q', r', b0', rc', b1', D', hs', hw', hl', hph', hn', hr', hb', he', ⟨i1', hi1', j1', hj1', hl1'⟩, ho', -⟩ := h'
  obtain ⟨G, hG⟩ := tile_here (c := t.1) (it := r / 8) (k := k) (by omega)
  obtain ⟨G', hG'⟩ := tile_here (c := t'.1) (it := r' / 8) (k := k) (by omega)
  have e1 := KLaunch.allocLoc_inj hl1 hl1'
  obtain ⟨m, r2, ω, X, Y, hT⟩ := id (hG.tile W.set)
  obtain ⟨m', r2', ω', X', Y', hT'⟩ := id (hG'.tile W.set)
  have k1 := hT.low; have k2 := hT'.low
  have ex : tileX k (t.1 + 148 * (r / 8)) = tileX k (t'.1 + 148 * (r' / 8)) ∧ b0 = b0' ∧ tileY k (t.1 + 148 * (r / 8)) + (16 * (r % 8) + i1) = tileY k (t'.1 + 148 * (r' / 8)) + (16 * (r' % 8) + i1') := by
    rw [hT.x, hT.y, hT'.x, hT'.y] at *
    omega
  obtain ⟨e2, e3⟩ := tile_inj W.set hG hG' (by omega) (by omega) ex.1 ex.2.2
  have c1 := W.set.cta t; have c2 := W.set.cta t'
  have h1 : t.1.val = t'.1.val := by omega
  have h2 : r = r' := by omega
  have h3 : t = t' := W.lead_ext hl hl' h1 (hw.trans hw'.symm)
  subst h3
  obtain ⟨rfl, rfl, rfl⟩ := W.once hs hs' (by unfold Entry.key; rw [hph, hph', hn, hn', h2, ex.2.1])
  have := W.only hs (by rw [ho]; rfl) D.ev D'.ev
  subst this
  exact .inr ⟨⟨i0, by simp [issueOf, he], by simp [issueOf, he']⟩, by simp [operand?, acc?, he', Op.operand?]⟩
end Play
end Lachesis.MoeGemmSecond
