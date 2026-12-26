import Kernels.Llama4Routing.Walk3

/-! # The places without a token, for tiles of a power of two -/

namespace Lachesis.Llama4Routing
open Front Flow

attribute [local irreducible] par bits toInt tokens experts log tile start locals places tilesMost blocks flag up ident

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

/-- Place `p` of tile `z`, with nothing but unused places from it to the tile's end `e`. -/
structure Pads (k : KLaunch) (c x off i z e p : Nat) : Prop where
  one : Tile k c x off i z
  given : Arr.tokenAt.addr k ≠ 0
  e_eq : e = (z + 1) * tile k
  lo : z * tile k ≤ p
  hi : p ≤ e
  from_ : padFrom k x off z ≤ p

/-- The places from `a` to `p` have their -1 in the words `D`, which has the words `D0`. -/
def Padded (k : KLaunch) (D0 : Words) (a p : Nat) (D : Words) : Prop := (∀ f n, D0 f n → D f n) ∧ ∀ r, a ≤ r → r < p → D (word k .tokenAt r) (2 ^ 32 - 1)

theorem Padded.to {D0 D : Words} {a p q : Nat} (h : Padded k D0 a p D) (hq : q ≤ p) : Padded k D0 a q D := ⟨h.1, fun r h1 h2 => h.2 r h1 (h2.trans_le hq)⟩

theorem Pads.word {c x off i z e p : Nat} (h : Pads k c x off i z e p) {q u : Nat} (h1 : p ≤ q) (h2 : q < e) : TileRegion k c u x off (word k .tokenAt q) (2 ^ 32 - 1) :=
  ⟨i, z, h.one, .inr (.inr ⟨q, h.from_.trans h1, h.e_eq ▸ h2, ⟨h.given, rfl⟩, rfl⟩)⟩

theorem Pads.up {c x off i z e p : Nat} (h : Pads k c x off i z e p) {q : Nat} (h1 : p ≤ q) (h2 : q ≤ e) : Pads k c x off i z e q :=
  ⟨h.one, h.given, h.e_eq, h.lo.trans h1, h2, h.from_.trans h1⟩

theorem Pads.le (h : Setup k d) {c x off i z e p : Nat} (hp : Pads k c x off i z e p) : e ≤ places k ∧ places k < 2 ^ 31 ∧ Arr.tokenAt.addr k + 4 * places k ≤ 2 ^ 64 :=
  ⟨hp.e_eq ▸ h.host.most_mul ▸ Nat.mul_le_mul_right _ hp.one.most, h.host.places_lt, h.addr_le hp.given⟩

/-- Store one unused place, the next: `q` is at `a`'s base and offset. -/
theorem Go.pad (h : Setup k d) {n pc m : Nat} {b : Regs} {T : Tree} {x off i z e p a0 addr v : Nat} {D0 D : Words} (hP : Pads k t.1.val x off i z e p) (q : Nat) {a y : Src Reg}
    (hp : Nat.blt pc PC.size = true) (hc : line pc = (none, .st .weak (.sp .global) 4 a [y])) (ha : opd 0 b a = some addr) (hv : opd 0 b y = some v) (hm : v % 2 ^ 32 = 2 ^ 32 - 1)
    (haddr : Arr.tokenAt.addr k + 4 * q < 2 ^ 64 → addr = Arr.tokenAt.addr k + 4 * q) (hD : Padded k D0 a0 q D) (hq : p ≤ q ∧ q < e)
    (cont : ∀ D, Padded k D0 a0 (q + 1) D → Go k d t n (pc + 1) m b (.free 14 (TileRegion k t.1.val t.2.val x off) D T)) : Go k d t (n + 1) pc m b (.free 14 (TileRegion k t.1.val t.2.val x off) D T) := by
  have := hP.le h
  have hl : Arr.tokenAt.len k = places k := rfl
  refine .stWord h .tokenAt q hp hc ha hv hP.given (by omega) haddr hm (hP.word hq.1 hq.2) (cont _ ⟨fun f n h => .inl (hD.1 f n h), fun r h1 h2 => ?_⟩)
  rcases (Nat.lt_succ_iff.1 h2).lt_or_eq with h2 | rfl
  · exact .inl (hD.2 r h1 h2)
  · exact .inr ⟨rfl, rfl⟩

/-- The registers of one tile's padding. -/
def keepP (k : KLaunch) (t : Thread k) (x off y L : Nat) : Regs := (167, y) :: (166, L) :: (133, log k) :: keepT k t x off

section
variable (h : Setup k d) {x off L m N y i z e a0 : Nat} {T : Tree} {D0 : Words}
  (fin : ∀ D, Padded k D0 a0 e D → Go k d t N 433 m (keepP k t x off y L) (.free 14 (TileRegion k t.1.val t.2.val x off) D T))
include h fin

/-- The last one, two or three. -/
theorem pad421 {p r : Nat} (hP : Pads k t.1.val x off i z e p) (hr : p + r = e) (h0 : 0 < r) (h4 : r < 4) {D : Words} (hD : Padded k D0 a0 p D) :
    Go k d t (N + 14) 421 m ((175, p) :: (280, r) :: keepP k t x off y L) (.free 14 (TileRegion k t.1.val t.2.val x off) D T) := by
  have := hP.le h
  go to 4 * p by
    exact a_wides (by omega)
  go to Arr.tokenAt.addr k + 4 * p by
    exact a_add4 (by omega)
  go
  refine Go.pad h hP p rfl rfl rfl rfl rfl (fun _ => ofInt_add (by omega) (by omega)) hD (by omega) fun D hD => ?_
  go
  refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
  · rw [ind_ne] at hq; exact (fin _ (hD.to (by omega))).close (by omega) (by stay)
  rw [ind_eq] at hq
  go
  refine Go.pad h hP (p + 1) rfl rfl rfl rfl rfl (fun _ => ofInt_add (by omega) (by omega)) hD (by omega) fun D hD => ?_
  go
  refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq' => ?_)
  · rw [ind_ne] at hq; exact (fin _ (hD.to (by omega))).close (by omega) (by stay)
  rw [ind_eq] at hq'
  go
  refine Go.pad h hP (p + 2) rfl rfl rfl rfl rfl (fun _ => ofInt_add (by omega) (by omega)) hD (by omega) fun D hD => ?_
  exact (fin _ (hD.to (by omega))).close (by omega) (by stay)

/-- Fewer than eight. -/
theorem pad408 {p n r : Nat} (hP : Pads k t.1.val x off i z e p) (hr : p + r = e) (h0 : 0 < r) (h8 : r < 8) (hn : n % 8 = r) {D : Words} (hD : Padded k D0 a0 p D) :
    Go k d t (N + 30) 408 m ((175, p) :: (263, n) :: (274, r) :: keepP k t x off y L) (.free 14 (TileRegion k t.1.val t.2.val x off) D T) := by
  have := hP.le h
  go to n % 4 by
    exact and_pow n 2 (by decide)
  go
  refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
  · rw [ind_ne] at hq
    go
    refine Go.bra (h.text t) rfl rfl rfl (fun he => ?_) (fun _ => ?_)
    · rw [ind_ne] at he; omega
    exact (pad421 h fin hP hr h0 (by omega) hD).close (by omega) (by rw [show n % 4 = r by omega]; stay)
  rw [ind_eq] at hq
  go to 4 * p by
    exact a_wides (by omega)
  go to Arr.tokenAt.addr k + 4 * p by
    exact a_add4 (by omega)
  go
  refine Go.pad h hP p rfl rfl rfl rfl rfl (fun _ => ofInt_add (by omega) (by omega)) hD (by omega) fun D hD => ?_
  refine Go.pad h hP (p + 1) rfl rfl rfl rfl rfl (fun _ => ofInt_add (by omega) (by omega)) hD (by omega) fun D hD => ?_
  refine Go.pad h hP (p + 2) rfl rfl rfl rfl rfl (fun _ => ofInt_add (by omega) (by omega)) hD (by omega) fun D hD => ?_
  refine Go.pad h hP (p + 3) rfl rfl rfl rfl rfl (fun _ => ofInt_add (by omega) (by omega)) hD (by omega) fun D hD => ?_
  go to p + 4 by
    rw [a_add]; omega
  go
  refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq' => ?_)
  · rw [ind_ne] at hq; exact (fin _ (hD.to (by omega))).close (by omega) (by stay)
  rw [ind_eq] at hq'
  exact (pad421 h fin (hP.up (q := p + 4) (by omega) (by omega)) (r := n % 4) (by omega) (by omega) (by omega) hD).close (by omega) (by stay)

/-- Fewer than sixteen. -/
theorem pad391 {p n r : Nat} (hP : Pads k t.1.val x off i z e p) (hr : p + r = e) (h0 : 0 < r) (h16 : r < 16) (hn : n % 16 = r) {D : Words} (hD : Padded k D0 a0 p D) :
    Go k d t (N + 60) 391 m ((175, p) :: (263, n) :: (264, r) :: keepP k t x off y L) (.free 14 (TileRegion k t.1.val t.2.val x off) D T) := by
  have := hP.le h
  go to n % 8 by
    exact and_pow n 3 (by decide)
  go
  refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
  · rw [ind_ne] at hq
    go
    refine Go.bra (h.text t) rfl rfl rfl (fun he => ?_) (fun _ => ?_)
    · rw [ind_ne] at he; omega
    exact (pad408 h fin hP (r := n % 8) (by omega) (by omega) (by omega) rfl hD).close (by omega) (by stay)
  rw [ind_eq] at hq
  go to 4 * p by
    exact a_wides (by omega)
  go to Arr.tokenAt.addr k + 4 * p by
    exact a_add4 (by omega)
  go
  refine Go.pad h hP p rfl rfl rfl rfl rfl (fun _ => ofInt_add (by omega) (by omega)) hD (by omega) fun D hD => ?_
  refine Go.pad h hP (p + 1) rfl rfl rfl rfl rfl (fun _ => ofInt_add (by omega) (by omega)) hD (by omega) fun D hD => ?_
  refine Go.pad h hP (p + 2) rfl rfl rfl rfl rfl (fun _ => ofInt_add (by omega) (by omega)) hD (by omega) fun D hD => ?_
  refine Go.pad h hP (p + 3) rfl rfl rfl rfl rfl (fun _ => ofInt_add (by omega) (by omega)) hD (by omega) fun D hD => ?_
  refine Go.pad h hP (p + 4) rfl rfl rfl rfl rfl (fun _ => ofInt_add (by omega) (by omega)) hD (by omega) fun D hD => ?_
  refine Go.pad h hP (p + 5) rfl rfl rfl rfl rfl (fun _ => ofInt_add (by omega) (by omega)) hD (by omega) fun D hD => ?_
  refine Go.pad h hP (p + 6) rfl rfl rfl rfl rfl (fun _ => ofInt_add (by omega) (by omega)) hD (by omega) fun D hD => ?_
  refine Go.pad h hP (p + 7) rfl rfl rfl rfl rfl (fun _ => ofInt_add (by omega) (by omega)) hD (by omega) fun D hD => ?_
  go to p + 8 by
    rw [a_add]; omega
  go
  refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq' => ?_)
  · rw [ind_ne] at hq; exact (fin _ (hD.to (by omega))).close (by omega) (by stay)
  rw [ind_eq] at hq'
  exact (pad408 h fin (hP.up (q := p + 8) (by omega) (by omega)) (r := n % 8) (by omega) (by omega) (by omega) rfl hD).close (by omega) (by stay)

/-- Sixteen at a time: `16 * j` are stored, of `16 * q`. -/
theorem pad366 {n : Nat} (hn : n < 2 ^ 31) : ∀ (l : Nat) {p j q : Nat}, Pads k t.1.val x off i z e p → l + j = q → 0 < l → q = n / 16 → p + 16 * l + n % 16 = e → ∀ {D : Words}, Padded k D0 a0 p D →
    Go k d t (N + 60 + 40 * l) 366 m ((175, p) :: (263, n) :: (264, n % 16) :: (267, 16 * q) :: (268, 16 * j) :: keepP k t x off y L) (.free 14 (TileRegion k t.1.val t.2.val x off) D T) := by
  intro l
  induction l with
  | zero => intro p j q _ _ h0; omega
  | succ l ih =>
    intro p j q hP hl _ hq he D hD
    have := hP.le h
    obtain ⟨N', hN⟩ : ∃ N', N' = N + 60 + 40 * l := ⟨_, rfl⟩
    refine Go.mono (n := N' + 30) ?_ (by omega)
    go to 4 * p by
      exact a_wides (by omega)
    go to Arr.tokenAt.addr k + 4 * p by
      exact a_add4 (by omega)
    go
    refine Go.pad h hP p rfl rfl rfl rfl rfl (fun _ => ofInt_add (by omega) (by omega)) hD ⟨by omega, by omega⟩ fun D hD => ?_
    refine Go.pad h hP (p + 1) rfl rfl rfl rfl rfl (fun _ => ofInt_add (by omega) (by omega)) hD ⟨by omega, by omega⟩ fun D hD => ?_
    refine Go.pad h hP (p + 2) rfl rfl rfl rfl rfl (fun _ => ofInt_add (by omega) (by omega)) hD ⟨by omega, by omega⟩ fun D hD => ?_
    refine Go.pad h hP (p + 3) rfl rfl rfl rfl rfl (fun _ => ofInt_add (by omega) (by omega)) hD ⟨by omega, by omega⟩ fun D hD => ?_
    refine Go.pad h hP (p + 4) rfl rfl rfl rfl rfl (fun _ => ofInt_add (by omega) (by omega)) hD ⟨by omega, by omega⟩ fun D hD => ?_
    refine Go.pad h hP (p + 5) rfl rfl rfl rfl rfl (fun _ => ofInt_add (by omega) (by omega)) hD ⟨by omega, by omega⟩ fun D hD => ?_
    refine Go.pad h hP (p + 6) rfl rfl rfl rfl rfl (fun _ => ofInt_add (by omega) (by omega)) hD ⟨by omega, by omega⟩ fun D hD => ?_
    refine Go.pad h hP (p + 7) rfl rfl rfl rfl rfl (fun _ => ofInt_add (by omega) (by omega)) hD ⟨by omega, by omega⟩ fun D hD => ?_
    refine Go.pad h hP (p + 8) rfl rfl rfl rfl rfl (fun _ => ofInt_add (by omega) (by omega)) hD ⟨by omega, by omega⟩ fun D hD => ?_
    refine Go.pad h hP (p + 9) rfl rfl rfl rfl rfl (fun _ => ofInt_add (by omega) (by omega)) hD ⟨by omega, by omega⟩ fun D hD => ?_
    refine Go.pad h hP (p + 10) rfl rfl rfl rfl rfl (fun _ => ofInt_add (by omega) (by omega)) hD ⟨by omega, by omega⟩ fun D hD => ?_
    refine Go.pad h hP (p + 11) rfl rfl rfl rfl rfl (fun _ => ofInt_add (by omega) (by omega)) hD ⟨by omega, by omega⟩ fun D hD => ?_
    refine Go.pad h hP (p + 12) rfl rfl rfl rfl rfl (fun _ => ofInt_add (by omega) (by omega)) hD ⟨by omega, by omega⟩ fun D hD => ?_
    refine Go.pad h hP (p + 13) rfl rfl rfl rfl rfl (fun _ => ofInt_add (by omega) (by omega)) hD ⟨by omega, by omega⟩ fun D hD => ?_
    refine Go.pad h hP (p + 14) rfl rfl rfl rfl rfl (fun _ => ofInt_add (by omega) (by omega)) hD ⟨by omega, by omega⟩ fun D hD => ?_
    refine Go.pad h hP (p + 15) rfl rfl rfl rfl rfl (fun _ => ofInt_add (by omega) (by omega)) hD ⟨by omega, by omega⟩ fun D hD => ?_
    go to p + 16 by
      rw [a_add]; omega
    go to 16 * (j + 1) by
      rw [a_add]; omega
    go
    have hP' := hP.up (q := p + 16) (by omega) (by omega)
    refine Go.bra (h.text t) rfl rfl rfl (fun hq' => ?_) (fun hq' => ?_)
    · rw [ind_ne] at hq'
      exact (ih hP' (j := j + 1) (q := q) (by omega) (by omega) hq (by omega) hD).close (by omega) (by stay)
    rw [ind_eq] at hq'
    have l0 : l = 0 := by omega
    go
    refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq' => ?_)
    · rw [ind_ne] at hq; exact (fin _ (hD.to (by omega))).close (by omega) (by stay)
    rw [ind_eq] at hq'
    exact (pad391 h fin hP' (n := n) (r := n % 16) (by omega) (by omega) (by omega) rfl hD).close (by omega) (by stay)

/-- Any number of them. -/
theorem pad357 {p : Nat} (hP : Pads k t.1.val x off i z e p) {D : Words} (hD : Padded k D0 a0 p D) :
    Go k d t (N + 100 + 40 * (e - p)) 357 m ((171, e) :: (175, p) :: keepP k t x off y L) (.free 14 (TileRegion k t.1.val t.2.val x off) D T) := by
  have := hP.le h
  have hi := hP.hi
  obtain ⟨N', hN⟩ : ∃ N', N' = N + 60 + 40 * (e - p) := ⟨_, rfl⟩
  refine Go.mono (n := N' + 12) ?_ (by omega)
  go to ind (e ≤ p) by
    exact a_ges' (by omega) (by omega)
  refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
  · rw [ind_ne] at hq; exact (fin _ (hD.to (by omega))).close (by omega) (by stay)
  rw [ind_eq] at hq
  go to e - p by
    rw [a_sub]; unfold ofInt; omega
  go to (e - p) % 16 by
    exact and_pow (e - p) 4 (by decide)
  go to 2 ^ 32 - (e - p) by
    rw [a_sub]; unfold ofInt; omega
  go
  refine Go.bra (h.text t) rfl rfl rfl (fun hq' => ?_) (fun hq' => ?_)
  · rw [ind_ne] at hq'
    go
    refine Go.bra (h.text t) rfl rfl rfl (fun he => ?_) (fun _ => ?_)
    · rw [ind_ne] at he; omega
    exact (pad391 h fin hP (n := e - p) (r := (e - p) % 16) (by omega) (by omega) (by omega) rfl hD).close (by omega) (by stay)
  rw [ind_eq] at hq'
  go to 16 * ((e - p) / 16) by
    exact and_high (by omega)
  go to 16 * 0 by
    rfl
  exact (pad366 h fin (n := e - p) (by omega) ((e - p) / 16) hP (j := 0) (Nat.add_zero _) (by omega) rfl (by omega) hD).close (by omega) (by stay)

/-- Four at a time, once the address is a multiple of sixteen bytes. -/
theorem pad1862 : ∀ (r : Nat) {p : Nat}, Pads k t.1.val x off i z e p → (Arr.tokenAt.addr k + 4 * p) % 16 = 0 → p + 4 ≤ e → e - p ≤ r → ∀ {D : Words}, Padded k D0 a0 p D →
    Go k d t (N + 110 + 40 * r) 1862 m ((171, e) :: (175, p) :: keepP k t x off y L) (.free 14 (TileRegion k t.1.val t.2.val x off) D T) := by
  intro r
  induction r with
  | zero => intro p _ _ h4 h0; omega
  | succ r ih =>
    intro p hP h16 h4 hr D hD
    have := hP.le h
    have hl : Arr.tokenAt.len k = places k := rfl
    obtain ⟨N', hN⟩ : ∃ N', N' = N + 110 + 40 * r := ⟨_, rfl⟩
    refine Go.mono (n := N' + 12) ?_ (by omega)
    go to 4 * p by
      exact a_wides (by omega)
    go to Arr.tokenAt.addr k + 4 * p by
      exact a_add4 (by omega)
    go
    refine Go.stFree h rfl rfl rfl rfl (h.quadAt t hP.given (i := p) (by omega) (fun _ => ofInt_add (b := Arr.tokenAt.addr k + 4 * p) (by omega) (by omega)) (by change ofInt 64 _ % 16 = 0; rw [ofInt_add (b := Arr.tokenAt.addr k + 4 * p) (by omega) (by omega)]; exact h16)) ?_ (D' := fun f n => D f n ∨ ∃ r, p ≤ r ∧ r < p + 4 ∧ f = word k .tokenAt r ∧ n = 2 ^ 32 - 1) ?_ ?_
    · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false]
      rintro z (rfl | rfl | rfl | rfl)
      · exact hP.word (le_refl _) (by omega)
      · exact hP.word (by omega) (by omega)
      · exact hP.word (by omega) (by omega)
      · exact hP.word (by omega) (by omega)
    · rintro f n (h | ⟨r, h1, h2, rfl, rfl⟩)
      · exact .inl h
      · right
        have : r = p ∨ r = p + 1 ∨ r = p + 2 ∨ r = p + 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> simp
    have hD : Padded k D0 a0 (p + 4) (fun f n => D f n ∨ ∃ r, p ≤ r ∧ r < p + 4 ∧ f = word k .tokenAt r ∧ n = 2 ^ 32 - 1) :=
      ⟨fun f n h => .inl (hD.1 f n h), fun r h1 h2 => (Nat.lt_or_ge r p).elim (fun h => .inl (hD.2 r h1 h)) fun h => .inr ⟨r, h, h2, rfl, rfl⟩⟩
    have hP' := hP.up (q := p + 4) (by omega) (by omega)
    go to p + 4 by
      rw [a_add]; omega
    go to e - (p + 4) by
      rw [a_sub]; unfold ofInt; omega
    go
    refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne, toInt_lt (by omega), toInt_lt (by omega)] at hq
      exact (ih hP' (by omega) (by omega) (by omega) hD).close (by omega) (by stay)
    · refine Go.jump (h.text t) rfl rfl ?_
      exact (pad357 h fin hP' hD).close (by omega) (by stay)

theorem pad353 {p : Nat} (hP : Pads k t.1.val x off i z e p) (ha : (Arr.tokenAt.addr k + 4 * p) % 16 = 0 ∨ p = e) {D : Words} (hD : Padded k D0 a0 p D) :
    Go k d t (N + 120 + 40 * (e - p)) 353 m ((171, e) :: (175, p) :: keepP k t x off y L) (.free 14 (TileRegion k t.1.val t.2.val x off) D T) := by
  have := hP.le h
  have hi := hP.hi
  obtain ⟨N', hN⟩ : ∃ N', N' = N + 110 + 40 * (e - p) := ⟨_, rfl⟩
  refine Go.mono (n := N' + 6) ?_ (by omega)
  go to e - p by
    rw [a_sub]; unfold ofInt; omega
  go
  refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
  · exact (pad357 h fin hP hD).close (by omega) (by stay)
  rw [ind_eq, toInt_lt (by omega), toInt_lt (by omega)] at hq
  refine Go.jump (h.text t) rfl rfl ?_
  exact (pad1862 h fin (e - p) hP (by omega) (by omega) le_rfl hD).close (by omega) (by stay)

/-- One at a time, until the address is a multiple of sixteen bytes. -/
theorem pad200 : ∀ (r : Nat) {p : Nat}, Pads k t.1.val x off i z e p → p < e → e - p ≤ r → ∀ {D : Words}, Padded k D0 a0 p D →
    Go k d t (N + 170 + 40 * r) 200 m ((171, e) :: (177, p) :: keepP k t x off y L) (.free 14 (TileRegion k t.1.val t.2.val x off) D T) := by
  intro r
  induction r with
  | zero => intro p _ _ h0; omega
  | succ r ih =>
    intro p hP hlt hr D hD
    have := hP.le h
    obtain ⟨N', hN⟩ : ∃ N', N' = N + 170 + 40 * r := ⟨_, rfl⟩
    refine Go.mono (n := N' + 20) ?_ (by omega)
    go to p by
      exact a_cvts (by omega)
    go to 4 * p by
      exact a_wides (by omega)
    go to Arr.tokenAt.addr k + 4 * p by
      exact a_add4 (by omega)
    go to (Arr.tokenAt.addr k + 4 * p) % 16 by
      exact and_pow _ 4 (by decide)
    go 2
    refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq
      exact (pad353 h fin hP (.inl (by omega)) hD).close (by omega) (by stay)
    go to 4 * p by
      exact a_shl64 (by omega)
    go to Arr.tokenAt.addr k + 4 * p by
      exact a_add4 (by omega)
    go
    refine Go.pad h hP p rfl rfl rfl rfl rfl (fun _ => ofInt_add (by omega) (by omega)) hD ⟨le_refl _, hlt⟩ fun D hD => ?_
    have hP' := hP.up (q := p + 1) (by omega) (by omega)
    go to p + 1 by
      rw [a_add]; omega
    go 2
    refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq
      exact (ih hP' (by omega) (by omega) hD).close (by omega) (by stay)
    · rw [ind_eq] at hq
      refine Go.jump (h.text t) rfl rfl ?_
      exact (pad353 h fin (hP.up (q := e) hP.hi le_rfl) (.inr rfl) (hD.to (by omega))).close (by omega) (by stay)

end

end Lachesis.Llama4Routing
