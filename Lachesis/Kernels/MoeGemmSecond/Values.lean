import Kernels.MoeGemmSecond.Sources

/-! # What the copies bring: the host's numbers, each at its place in a stage -/

namespace Lachesis.MoeGemmSecond
open Front Exec GemmListener.Ring
open Flow (State)

variable {k : KLaunch} {d : KDecoded}

/-- A byte's first number is the one that the host wrote at its address. -/
theorem byte_init (h : Setup k d) {a n : Nat} {l : Loc} (hl : k.allocLoc 1 a = some l) (hi : k.init d l = .num n) : byteAt k a = n ∧ n < 256 := by
  obtain ⟨κ, A, hA, h1, h2, rfl⟩ := allocLoc_byte hl
  simp only [KLaunch.init, Loc.init, hA, Option.bind_some] at hi
  cases hv : A.init (a - A.base) with
  | none => rw [hv] at hi; cases hi
  | some v =>
    rw [hv] at hi; cases hi
    refine ⟨?_, v.isLt⟩
    unfold byteAt
    obtain ⟨A', hf⟩ : ∃ A', k.allocs.find? (fun A => decide (A.base ≤ a ∧ a < A.base + A.size)) = some A' := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨A, List.mem_of_getElem? hA, by simp [h1, h2]⟩)
    rw [hf]
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    obtain ⟨κ', hA'⟩ := List.mem_iff_getElem?.1 hm
    obtain rfl : κ' = κ := by
      by_contra hne
      rcases h.admits.apart κ' κ A' A hA' hA hne with h | h <;> omega
    rw [hA] at hA'; cases hA'
    simp [hv]

/-- The matrix that a kind of bytes comes from. -/
def matOf (β : Nat) : Mat := if β = 2 then .tokenScales else if β = 3 then .weightScales else if β = 5 then .tokens else .weights

namespace Over
variable {runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (O : Over k d runs H P Q ts F' z) {t u : Thread k} {i i' j j' k' c o m n p q g g' β κ κ' : Nat} {x x' : Entry} {e e' a b w r f i0 i1 : E} {src : E} {y y' : Ev Loc} {l : Loc}
include O

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H

/-- An entry is the plan's at its place. -/
theorem entry (D : Doo t x i j y e) (hx : x' ∈ plan t) (h1 : x.ph = x'.ph) (h2 : x.n = x'.n) : x = x' := by
  obtain ⟨⟨r, hs⟩, -⟩ := D
  obtain ⟨i', r', hs'⟩ := O.W.seen_all O.done O.X hx
  exact (O.W.once hs hs' (by unfold Entry.key; rw [h1, h2])).2.1

/-- The record of a unit's event. -/
theorem work (D : Doo t x i 0 (.issue c') i0) {b1 : Access Loc E .unit} (he : H.ev e = .unit i0 b1) : ∃ r u j b, Play.Work k d runs P ts H t i x r e i0 u j c' b b1 := by
  rcases O.W.evu he with ⟨t', i', x', r, u, j, c1, b0, hw⟩ | ⟨t, r, q, v, h, h', rc, hrc⟩
  · obtain ⟨⟨r1, hs⟩, hev⟩ := D
    have h1 := hw.issue
    rw [hev] at h1
    simp only [Event.own.injEq, Prod.mk.injEq, Ev.issue.injEq] at h1
    obtain ⟨rfl, ⟨-, rfl⟩, -, rfl⟩ := h1
    have := hs.tag.symm.trans hw.seen.tag; cases this
    exact ⟨r, u, j, b0, hw⟩
  · rw [O.whole] at hrc
    have := (List.getElem?_eq_some_iff.1 hrc).1; omega

/-- A copy into a stage reads its tile of a matrix. -/
theorem copied {fp : Fp} {n o c1 o1 X Y : Nat} {m : Mat} (D : Doo t x i 0 (.issue c') i0) (ha : x.act = .load n o c1 o1 (m, X, Y)) (he : H.ev e = .unit i0 ⟨fp, .copy src⟩) :
    ∃ s v, H.ev src = .unit i0 ⟨s, .read .weak (.feed .src) v⟩ ∧ (∀ l ∈ s, Given k d l) ∧ Moved k m X Y t.1 o s fp := by
  obtain ⟨r, u, j, b, hw⟩ := O.work D he
  have hd := hw.seen.is
  unfold Is at hd
  have hac := hw.acc; have hr := hw.read; have hr2 := hw.rmw; have hcp := hw.copy; have hfp := hw.fp
  rw [ha] at hd hac
  have hat := hw.at_
  cases hac with
  | loadS => have := hr _ _ _ rfl; cases this
  | loadE => have := hr2 _ _ _ _ rfl; cases this
  | loadW hg =>
    obtain ⟨e1, h5, b2, b2', h6, h7, h8, h9⟩ := hcp _ rfl
    simp only [Op.copy.injEq] at h5; subst h5
    cases hd with
    | load hs' hg' hf' =>
      simp at h6 hat; subst h6
      obtain ⟨fp2, op2⟩ := b2'
      have h10 := h9 _ _ _ rfl
      simp only at h8 h10 hfp; subst h8 h10 hfp hat
      exact ⟨_, _, h7, hs'.2, hf'⟩

/-- A store's copy reads its half of the buffer. -/
theorem stored {fp : Fp} {o X Y : Nat} (D : Doo t x i 0 (.issue c') i0) (ha : x.act = .store o X Y) (he : H.ev e = .unit i0 ⟨fp, .copy src⟩) :
    ∃ s v, H.ev src = .unit i0 ⟨s, .read .weak (.feed .src) v⟩ ∧ Moved k .out X Y t.1 o fp s ∧ fp.length = 2048 ∧ ∀ l, l ∈ s ↔ l ∈ by_ t.1 o 2048 := by
  obtain ⟨r, u, j, b, hw⟩ := O.work D he
  have hd := hw.seen.is
  unfold Is at hd
  have hac := hw.acc; have hr := hw.read; have hcp := hw.copy; have hfp := hw.fp; have hat := hw.at_
  rw [ha] at hd hac
  cases hac with
  | storeS => have := hr _ _ _ rfl; cases this
  | storeW hg =>
    obtain ⟨e1, h5, b2, b2', h6, h7, h8, h9⟩ := hcp _ rfl
    simp only [Op.copy.injEq] at h5; subst h5
    cases hd with
    | store hs' hg' hf' hn' =>
      simp at h6 hat; subst h6
      obtain ⟨fp2, op2⟩ := b2'
      have h10 := h9 _ _ _ rfl
      simp only at h8 h10 hfp; subst h8 h10 hfp hat
      exact ⟨_, _, h7, hf', hn', hs'⟩

/-- A copy into cells reads 16 bytes for each row. -/
theorem scaled {fp : Fp} {o col R : Nat} (D : Doo t x i 0 (.issue c') i0) (ha : x.act = .cp o col) (he : H.ev e = .unit i0 ⟨fp, .copy src⟩) (hl : .cell c R q ∈ fp) :
    ∃ s v h, h < 2 ∧ c = ld t.1 + h ∧ R < 128 ∧ col ≤ q ∧ q < col + 4 ∧ H.ev src = .unit i0 ⟨s, .read .weak (.feed .src) v⟩ ∧ (∀ p < 512, s[p]? = some (sm c (o + p))) ∧ fp = (List.range 32).flatMap fun r => (List.range 4).map fun j => .cell c (32 * (R / 32) + r) (col + j) := by
  obtain ⟨r, u, j, b, hw⟩ := O.work D he
  have hd := hw.seen.is
  unfold Is at hd
  have hac := hw.acc; have hr := hw.read; have hcp := hw.copy; have hfp := hw.fp; have hat := hw.at_
  rw [ha] at hd hac
  cases hac with
  | cpS => have := hr _ _ _ rfl; cases this
  | @cpW _ _ h w hh hw4 =>
    obtain ⟨e1, h5, b2, b2', h6, h7, h8, h9⟩ := hcp _ rfl
    simp only [Op.copy.injEq] at h5; subst h5
    simp only at hfp; subst hfp
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hl
    obtain ⟨r1, hr1, j1, hj1, hl⟩ := hl
    cases hl
    cases hd with
    | cp hl' hu =>
      obtain ⟨v, s, g1, -, -, g2⟩ := hu h hh w hw4
      rw [g1] at h6; simp [cpUnit] at h6; subst h6
      obtain ⟨fp2, op2⟩ := b2'
      have h10 := h9 _ _ _ rfl
      simp only at h8 h10; subst h8 h10
      exact ⟨_, _, h, hh, rfl, by omega, by omega, by omega, h7, g2, by rw [show (32 * w + r1) / 32 = w by omega]⟩

/-! ## A stage as the copies fill it -/

omit O in
/-- Every weight is written. For a token or its scale only the counted rows are required. -/
theorem written_input (h : Setup k d) (hg : g < 16 * its k c) (hβ : β = 2 ∨ β = 3 ∨ β = 5 ∨ β = 6) {q1 q0 b : Nat} (h1 : q1 < (matOf β).box.2.1) (h0 : q0 < (matOf β).box.1) (hb : b < (matOf β).elem)
    (hsf : β = 2 → 128 * rowOf k (c + 148 * (g / 16)) + q0 < count k (expertOf k (c + 148 * (g / 16))))
    (htok : β = 5 → 128 * rowOf k (c + 148 * (g / 16)) + 64 * (c % 2) + q1 < count k (expertOf k (c + 148 * (g / 16))))
    (hl : k.allocLoc 1 ((matOf β).addr k ((srcOf k c g (matOf β)).2.2 + q1) ((srcOf k c g (matOf β)).2.1 + q0) b) = some l) : k.init d l ≠ .leftover := by
  obtain ⟨G, hG⟩ := tile_here (c := c) (it := g / 16) (k := k) (by omega)
  obtain ⟨m, r, ω, X, Y, hT⟩ := hG.tile h
  rcases hβ with rfl | rfl | rfl | rfl
  · specialize hsf rfl
    change q1 < 1 at h1
    change b < 4 at hb
    obtain rfl : q1 = 0 := by omega
    simp only [matOf, ↓reduceIte, srcOf, Nat.add_zero, hG.expert] at hl
    rw [hG.expert] at hsf
    refine KLaunch.Written.init h.admits (h.host.tokenScales G hG.lt (g % 16 / 4) (by omega)) ?_ hl
    simp only [Mat.addr, Mat.pitch, Mat.elem, Mat.cols]
    omega
  · simp only [show matOf 3 = .weightScales from rfl, srcOf, hG.expert, hT.x] at hl
    refine KLaunch.Written.init h.admits (h.host.weights .weightScales (by simp)) ?_ hl
    rw [← Mat.from_addr]
    exact (within_sfb hG hT (j := g % 16 / 4) (by omega)).byte h0 h1 hb
  · specialize htok rfl
    change q0 < 128 at h0
    change b < 1 at hb
    simp only [show matOf 5 = .tokens from rfl, srcOf, tileY, hG.expert] at hl
    rw [hG.expert] at htok
    refine KLaunch.Written.init h.admits (h.host.tokens G hG.lt) ?_ hl
    simp only [Mat.addr, Mat.pitch, Mat.elem, Mat.cols, Nat.one_mul]
    omega
  · simp only [show matOf 6 = .weights from rfl, srcOf, hG.expert, hT.x] at hl
    refine KLaunch.Written.init h.admits (h.host.weights .weights (by simp)) ?_ hl
    rw [← Mat.from_addr]
    exact (within_weights hG hT (j := g % 16) (by omega)).byte h0 h1 hb

theorem leaves_byte {x0 : Nat} (hg : Given k d l) (hn : k.init d l ≠ .leftover) (hl : k.allocLoc 1 x0 = some l) (hs : (H.fp src)[p]? = some l) (hr : H.Reads src) (ho : H.obj src = false) : (H.rv src).part 8 p = some (byteAt k x0) := by
  obtain ⟨w, hrf⟩ := O.ha.wf.rf_total src l hr (List.mem_of_getElem? hs)
  obtain ⟨n, h1, h2, h3⟩ := O.from_host hg hn hrf
  obtain ⟨e1, e2⟩ := byte_init O.W.set hl h2
  obtain ⟨⟨i, o, rfl⟩, -⟩ := id hg
  have := O.gets hrf ⟨0, by rw [h3]; rfl, by rw [h1, O.bits_heap]; rfl⟩ hs ho
  rw [O.bits_heap] at this
  rw [this, e1]; simp [bits]; omega

/-- **A step's copy places the host's number in the stage at each requested byte.** -/
theorem fill (h : Play.Stg k d runs P ts H c g β 0 w) (hc : c < 148) (hg : g < 16 * its k c) (hβ : β = 2 ∨ β = 3 ∨ β = 5 ∨ β = 6) {q1 q0 b : Nat} (h1 : q1 < (matOf β).box.2.1) (h0 : q0 < (matOf β).box.1) (hb : b < (matOf β).elem)
    (hsf : β = 2 → 128 * rowOf k (c + 148 * (g / 16)) + q0 < count k (expertOf k (c + 148 * (g / 16))))
    (htok : β = 5 → 128 * rowOf k (c + 148 * (g / 16)) + 64 * (c % 2) + q1 < count k (expertOf k (c + 148 * (g / 16)))) :
    Leaves H w (sm c (offB β (g % 8) + (matOf β).spot q1 q0 b)) ((matOf β).byte k ((srcOf k c g (matOf β)).2.2 + q1) ((srcOf k c g (matOf β)).2.1 + q0) b) := by
  cases h with
  | @copy t x i i0 _ fp src D hc' hw hl hn h4 he hf =>
    subst hc'
    obtain ⟨X, Y, hs, n, c1, o1, hx⟩ : ∃ X Y, srcOf k t.1 g (matOf β) = (matOf β, X, Y) ∧ ∃ n c1 o1, x.act = .load n (offB β (g % 8)) c1 o1 (matOf β, X, Y) := by
      have key (y : Entry) (hy : y ∈ step0 k t.1 g) (h1 : y.ph = 1) (h2 : y.n = 64 * g + 3 + β) : x = y :=
        O.entry D (in0 k t.1 (wp t) (ln t = Elected k t.1 (wp t)) hw hl hg hy) (hn.1.trans h1.symm) (hn.2.trans h2.symm)
      rcases hβ with rfl | rfl | rfl | rfl
      · rw [key ⟨1, 64 * g + 5, 6, .load 512 (sfaAt (g % 8)) t.1 (sfAt (g % 8)) (srcOf k t.1 g .tokenScales)⟩ (by unfold step0; simp [h4]) rfl rfl]
        exact ⟨_, _, rfl, _, _, _, rfl⟩
      · rw [key ⟨1, 64 * g + 6, 6, .load 512 (sfbAt (g % 8)) t.1 (sfAt (g % 8)) (srcOf k t.1 g .weightScales)⟩ (by unfold step0; simp [h4]) rfl rfl]
        exact ⟨_, _, rfl, _, _, _, rfl⟩
      · rw [key ⟨1, 64 * g + 8, 6, .load 8192 (tokAt (g % 8)) t.1 (fullAt (g % 8)) (srcOf k t.1 g .tokens)⟩ (by unfold step0; simp) rfl rfl]
        exact ⟨_, _, rfl, _, _, _, rfl⟩
      · rw [key ⟨1, 64 * g + 9, 6, .load 16384 (wtAt (g % 8)) t.1 (fullAt (g % 8)) (srcOf k t.1 g .weights)⟩ (by unfold step0; simp) rfl rfl]
        exact ⟨_, _, rfl, _, _, _, rfl⟩
    rw [hs]
    obtain ⟨s, v, hq, hgv, hm⟩ := O.copied D hx he
    obtain ⟨p, l, m1, m2, m3⟩ := hm q1 h1 q0 h0 b hb
    refine ⟨p, by simpa [Exec.fp, he] using m2, ?_⟩
    rw [O.bits_sm, show H.wv w = H.rv src by simp [Exec.wv, he, acc?]]
    have hknown := written_input O.W.set hg hβ h1 h0 hb hsf htok (l := l) (by rw [hs]; exact m3)
    exact O.leaves_byte (hgv l (List.mem_of_getElem? m1)) hknown m3 (by simpa [Exec.fp, hq] using m1) (by simp [Exec.Reads, acc?, hq, Op.reads]) (by simp [Exec.obj, acc?, hq, Op.obj])
end Over
end Lachesis.MoeGemmSecond
