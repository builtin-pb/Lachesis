import Kernels.MegaMhc.Uses

/-! # Who touches which byte of the shared array

Offsets are from the array's first byte, that is at address 1024. By offset the array holds: four boxes of 32768 for the residuals of the four hidden blocks of a split, of 8192 from 131072 for x, two pairs of 12288 from 163840 for the weights, two slots each for the coefficients (1024 for pre from 212992 and for post from 215040, 4096 for the combination from 217088), the rows' sums of squares from 225280 and of X1 from 225792, 256 for each group of Post, the barriers from 226304 to 226584, the first column of the Tensor Memory, and the tickets.

`SharedUse` names what the lines do with them, and `Ways.shared` says that they do nothing else. -/

namespace Lachesis.MegaMhc
open Front Flow

/-- The first slot of a coefficient, for the split's phase. -/
def Buf.slots : Buf → Nat
  | .pre => 212992
  | .post => 215040
  | _ => 217088

/-- **What a leg `t` of the thread `u` does with byte `o` of its block's shared array**: `wr` says that it writes. The place `p` is the item's. -/
inductive SharedUse (u : Who) (t : Tag) (p : Place) (wr : Bool) (o : Nat) : Prop
  /-- Warp 0 brings hidden block `k` of the residuals, and of x, and signals barrier `k`. -/
  | residual {q : Nat} {last : Bool} {k v : Nat} (ht : t = .res q last) (hk : k < 4) (hp : p = .fill .residual (32768 * k) (226304 + 8 * k) (.big k true)) (hw : wr = true) (hv : v < 32768) (ho : o = put .residual (32768 * k) v)
  | x {q : Nat} {last : Bool} {k v : Nat} (ht : t = .res q last) (hk : k < 4) (hp : p = .fill .x (131072 + 8192 * k) (226304 + 8 * k) (.big k false)) (hw : wr = true) (hv : v < 8192) (ho : o = put .x (131072 + 8192 * k) v)
  /-- Warp 1 brings half `h` of hidden block `k` of the weights, to the pair of boxes `k % 2`. -/
  | fn {last : Bool} {k h v : Nat} (ht : t = .fn last) (hk : k < 4 ∧ h < 2) (hp : p = .fill .fn (163840 + 24576 * (k % 2) + 12288 * h) (226400 + 8 * (k % 2)) (.wt k h)) (hw : wr = true) (hv : v < 12288) (ho : o = put .fn (163840 + 24576 * (k % 2) + 12288 * h) v)
  /-- Warp 3 brings coefficients to slot `z`: before its loop the first tile's to slot 0, and in split `q` the next split's to the other. -/
  | coef {b : Buf} {z v : Nat} {a : Box} (ht : (∃ i, t = .go 3 i) ∧ z = 0 ∧ a = .first ∨ ∃ q last, t = .coef true last q ∧ z = (q + 1) % 2 ∧ a = .next) (hb : b = .pre ∨ b = .post ∨ b = .comb) (hp : p = .fill b (b.slots + b.box * z) (226528 + 8 * z) a) (hw : wr = true) (hv : v < b.box) (ho : o = put b (b.slots + b.box * z) v)
  /-- Warp 3 copies the new residuals and y of a split to their buffers. -/
  | newResidual {q : Nat} {last : Bool} {k v : Nat} (ht : t = .coef true last q) (hk : k < 4) (hp : p = .save .newResidual (32768 * k) (.big k true)) (hw : wr = false) (hv : v < 32768) (ho : o = put .newResidual (32768 * k) v)
  | y {q : Nat} {last : Bool} {k v : Nat} (ht : t = .coef true last q) (hk : k < 4) (hp : p = .save .y (131072 + 8192 * k) (.big k false)) (hw : wr = false) (hv : v < 8192) (ho : o = put .y (131072 + 8192 * k) v)
  /-- Warp 2 multiplies by the weights of hidden block `k`: those of input stream `s` and of the eight positions `32 * h + 8 * i`, all 24 rows of B (`m`). -/
  | mul {q k h i s m j : Nat} {acc : Bool} (ht : t = .mulK true q k) (hk : k < 4 ∧ h < 2 ∧ i < 4 ∧ s < 4) (hp : p = .mma q (4 * i + s) (163840 + 24576 * (k % 2) + 12288 * h) (32 * i + 3072 * s) acc) (hw : wr = false) (hm : m < 24 ∧ j < 32) (ho : o = put .fn (163840 + 24576 * (k % 2) + 12288 * h) (32 * i + 3072 * s + 128 * m + j))
  /-- Post's lanes read and write the residual `r`, and x, that they put X1 in the place of, at hidden block `k`: in turn `c`, for the lane's first row (`h = 0`) or its second. -/
  | row {g q k r h c v : Nat} {el : Bool} (ht : t = .postK g el q k) (hk : k < 4 ∧ r < 4 ∧ h < 2 ∧ c < 4) (hp : p = .sm wr 4 (32768 * k + 8192 * r + 1024 * h) (.row (2 * c + g))) (hv : v < 4) (ho : o = 32768 * k + 8192 * r + 1024 * h + (Rel.row (2 * c + g)).at u.w u.l + v)
  | rowX {g q k h c v : Nat} {el : Bool} (ht : t = .postK g el q k) (hk : k < 4 ∧ h < 2 ∧ c < 4) (hp : p = .sm wr 4 (131072 + 8192 * k + 1024 * h) (.row (2 * c + g))) (hv : v < 4) (ho : o = 131072 + 8192 * k + 1024 * h + (Rel.row (2 * c + g)).at u.w u.l + v)
  /-- Post's lanes read their rows' coefficients in the slot of the split's phase. -/
  | prePost {b : Buf} {g q h v : Nat} {el : Bool} (ht : t = .postP g el q) (hb : b = .pre ∨ b = .post) (hh : h < 2) (hp : p = .sm false 16 (b.slots + 1024 * (q % 2) + 128 * h) .coef) (hw : wr = false) (hv : v < 16) (ho : o = b.slots + 1024 * (q % 2) + 128 * h + Rel.coef.at u.w u.l + v)
  | comb {g q h j v : Nat} {el : Bool} (ht : t = .postP g el q) (hh : h < 2 ∧ j < 4) (hp : p = .sm false 16 (217088 + 4096 * (q % 2) + 512 * h) (.comb j)) (hw : wr = false) (hv : v < 16) (ho : o = 217088 + 4096 * (q % 2) + 512 * h + (Rel.comb j).at u.w u.l + v)
  /-- The lanes of Post with `lane % 4 = 0` write their rows' sums: `n = 0` of the residuals, `n = 1` of X1. -/
  | sum {g q n h v : Nat} {el last : Bool} (ht : t = .postE g el q false last) (hh : n < 2 ∧ h < 2) (hp : p = .sm true 4 (225280 + 512 * n + 256 * g + 32 * h) .sum) (hw : wr = true) (hv : v < 4) (ho : o = 225280 + 512 * n + 256 * g + 32 * h + Rel.sum.at u.w u.l + v)
  /-- The first sixteen lanes of a draining warp read the residuals' sums of both groups. -/
  | drain {w12 el last : Bool} {q g v : Nat} (ht : t = .drain w12 el q false last) (hh : g < 2) (hp : p = .sm false 4 (225280 + 256 * g) .drain) (hw : wr = false) (hv : v < 4) (ho : o = 225280 + 256 * g + Rel.drain.at u.w u.l + v)
  /-- Warp 3 reads X1's sums: for the rows `32 * (i % 2) + lane` of group `i / 2`. -/
  | lane {q i v : Nat} {el last : Bool} (ht : t = .coef el last q) (hh : i < 4) (hp : p = .sm false 4 (225792 + 128 * i) .lane) (hw : wr = false) (hv : v < 4) (ho : o = 225792 + 128 * i + Rel.lane.at u.w u.l + v)
  /-- Synchronizing lines and copies' signals, at the barriers. -/
  | barrier (hp : (∃ a, p = .sm a 8 (o - o % 8) .none) ∨ wr = true ∧ ∃ b o0 a, p = .fill b o0 (o - o % 8) a) (ho : 226304 ≤ o ∧ o < 226584)
  /-- The word of the first column: the allocation writes it, every thread reads it. -/
  | setBase {el : Bool} {v : Nat} (ht : t = .first 3 el) (hp : p = .alloc) (hw : wr = true) (hv : v < 4) (ho : o = 226584 + v)
  | getBase {r i v : Nat} (ht : t = .go r i) (hp : p = .sm false 4 226584 .none) (hw : wr = false) (hv : v < 4) (ho : o = 226584 + v)
  /-- The word of the tickets: warp 0's elected lane zeroes it, Norm's draws add to it. -/
  | setTicket {v : Nat} (ht : t = .first 0 true) (hp : p = .sm true 4 226588 .none) (hw : wr = true) (hv : v < 4) (ho : o = 226588 + v)
  | ticket {v : Nat} (ht : (∃ i c, t = .tick i c) ∨ ∃ z, t = .tickEnd z) (hp : p = .sm true 4 226588 .none) (hw : wr = true) (hv : v < 4) (ho : o = 226588 + v)

/-- The check: which places in the shared array a leg may have. -/
def sharedOk : Tag → Place → Bool
  | _, .sm _ 8 o .none => decide (226304 ≤ o ∧ o + 8 ≤ 226584 ∧ o % 8 = 0)
  | .res _ _, .fill .residual o q (.big k true) => decide (k < 4 ∧ o = 32768 * k ∧ q = 226304 + 8 * k)
  | .res _ _, .fill .x o q (.big k false) => decide (k < 4 ∧ o = 131072 + 8192 * k ∧ q = 226304 + 8 * k)
  | .fn _, .fill .fn o q (.wt k h) => decide (k < 4 ∧ h < 2 ∧ o = 163840 + 24576 * (k % 2) + 12288 * h ∧ q = 226400 + 8 * (k % 2))
  | .go 3 _, .fill b o q .first => decide ((b = .pre ∨ b = .post ∨ b = .comb) ∧ o = b.slots ∧ q = 226528)
  | .coef true _ i, .fill b o q .next => decide ((b = .pre ∨ b = .post ∨ b = .comb) ∧ o = b.slots + b.box * ((i + 1) % 2) ∧ q = 226528 + 8 * ((i + 1) % 2))
  | .coef true _ _, .save .newResidual o (.big k true) => decide (k < 4 ∧ o = 32768 * k)
  | .coef true _ _, .save .y o (.big k false) => decide (k < 4 ∧ o = 131072 + 8192 * k)
  | .mulK true q k, .mma q' r o x _ => decide (q' = q ∧ k < 4 ∧ r = 4 * (x % 3072 / 32) + x / 3072 ∧ (o = 163840 + 24576 * (k % 2) ∨ o = 163840 + 24576 * (k % 2) + 12288) ∧ x = 32 * (x % 3072 / 32) + 3072 * (x / 3072) ∧ x % 3072 < 128 ∧ x < 12288)
  | .postK g _ _ k, .sm _ 4 o (.row a) => decide (k < 4 ∧ a % 2 = g ∧ a < 8 ∧ o % 8192 / 1024 < 2 ∧ o % 1024 = 0 ∧ (o / 32768 = k ∧ o < 131072 ∨ 131072 ≤ o ∧ (o - 131072) / 8192 = k))
  | .postP _ _ q, .sm false 16 o .coef => decide ((o - o % 256 = 212992 + 1024 * (q % 2) ∨ o - o % 256 = 215040 + 1024 * (q % 2)) ∧ o % 256 = 128 * (o % 256 / 128))
  | .postP _ _ q, .sm false 16 o (.comb j) => decide ((o = 217088 + 4096 * (q % 2) ∨ o = 217088 + 4096 * (q % 2) + 512) ∧ j < 4)
  | .postE g _ _ false _, .sm true 4 o .sum => decide (g < 2 ∧ o = 225280 + 512 * ((o - 225280) / 512) + 256 * g + 32 * ((o - 225280) % 256 / 32) ∧ (o - 225280) / 512 < 2 ∧ (o - 225280) % 256 / 32 < 2 ∧ 225280 ≤ o)
  | .drain _ _ _ false _, .sm false 4 o .drain => decide (o = 225280 ∨ o = 225536)
  | .coef _ _ _, .sm false 4 o .lane => decide (o = 225792 + 128 * ((o - 225792) / 128) ∧ (o - 225792) / 128 < 4)
  | .first 3 _, .alloc => true
  | .go _ _, .sm false 4 226584 .none => true
  | .first 0 true, .sm true 4 226588 .none => true
  | .tick _ _, .sm true 4 226588 .none => true
  | .tickEnd _, .sm true 4 226588 .none => true
  | _, .quiet | _, .gl .. | _, .scale | _, .tcSt _ | _, .tcLd .. | _, .dealloc => true
  | _, _ => false

set_option maxRecDepth 100000 in
private theorem shared_ok : (Tag.all.all fun t => t.log.items.all fun it => match it.place with | some p => sharedOk t p | none => false) = true := by decide +kernel

theorem shared_use {u : Who} {t : Tag} {p : Place} (h : sharedOk t p = true) {k : Job} {ρ : Valuation} {c d B o : Nat} {wr : Bool} (H : p.Hits k ρ c u.w u.l d B wr (sm k c o)) : SharedUse u t p wr o := by
  have sm_eq : ∀ {o o' : Nat}, sm k c o = sm k c o' → o = o' := fun h => (sm_inj.1 h).2.2
  have ne_gl : ∀ {b o o'}, sm k c o ≠ gl k b o' := by simp [sm, gl]
  have ne_cl : ∀ {o q j}, sm k c o ≠ cl k c q j := by simp [sm]
  have ne_plain : ∀ {o}, ¬Plain k (sm k c o) := fun h => have ⟨_, e, _, _, h⟩ := h.apart; h _ _ _ (Prod.mk.inj e).2.symm
  unfold sharedOk at h
  have fill_ : ∀ {b : Buf} {o' q : Nat} {a : Box}, (Place.fill b o' q a).Hits k ρ c u.w u.l d B wr (sm k c o) → wr = true ∧ ((∃ v < b.box, o = put b o' v) ∨ q ≤ o ∧ o < q + 8) := by
    intro b o' q a H
    obtain ⟨h1, ⟨v, hv, e⟩ | ⟨v, hv, e⟩⟩ | ⟨-, v, -, g, -, e⟩ := H
    · exact ⟨h1, .inl ⟨v, hv, sm_eq e⟩⟩
    · have := sm_eq e; exact ⟨h1, .inr (by omega)⟩
    · exact (ne_gl e).elim
  have save_ : ∀ {b : Buf} {o' : Nat} {a : Box}, (Place.save b o' a).Hits k ρ c u.w u.l d B wr (sm k c o) → wr = false ∧ ∃ v < b.box, o = put b o' v := by
    intro b o' a H
    obtain ⟨v, hv, g, -, ⟨h1, e⟩ | ⟨-, e⟩⟩ := H
    · exact ⟨h1, v, hv, sm_eq e⟩
    · exact (ne_gl e).elim
  have sm_ : ∀ {st : Bool} {n o' : Nat} {r : Rel}, (Place.sm st n o' r).Hits k ρ c u.w u.l d B wr (sm k c o) → wr = st ∧ ∃ v < n, o = o' + r.at u.w u.l + v := by
    intro st n o' r H
    obtain ⟨h1, v, hv, e⟩ := H
    exact ⟨h1, v, hv, sm_eq e⟩
  have sig : ∀ {b o' q a}, p = .fill b o' q a → wr = true → 226304 ≤ q ∧ q + 8 ≤ 226584 ∧ q % 8 = 0 → q ≤ o ∧ o < q + 8 → SharedUse u t p wr o := by
    intro b o' q a hp hw hq ho
    exact .barrier (.inr ⟨hw, b, o', a, by rw [show o - o % 8 = q by omega]; exact hp⟩) (by omega)
  split at h <;> simp only [decide_eq_true_eq, Bool.false_eq_true] at h
  · obtain ⟨-, v, hv, e⟩ := sm_ H
    simp only [Rel.at] at e
    rename_i st o' 
    exact .barrier (.inl ⟨_, by rw [show o - o % 8 = o' by omega]⟩) (by omega)
  · obtain ⟨hk, rfl, rfl⟩ := h
    obtain ⟨hw, ⟨v, hv, e⟩ | e⟩ := fill_ H
    · exact .residual rfl hk rfl hw hv e
    · exact sig rfl hw (by omega) e
  · obtain ⟨hk, rfl, rfl⟩ := h
    obtain ⟨hw, ⟨v, hv, e⟩ | e⟩ := fill_ H
    · exact .x rfl hk rfl hw hv e
    · exact sig rfl hw (by omega) e
  · obtain ⟨hk, hh, rfl, rfl⟩ := h
    obtain ⟨hw, ⟨v, hv, e⟩ | e⟩ := fill_ H
    · exact .fn rfl ⟨hk, hh⟩ rfl hw hv e
    · exact sig rfl hw (by omega) e
  · obtain ⟨hb, rfl, rfl⟩ := h
    obtain ⟨hw, ⟨v, hv, e⟩ | e⟩ := fill_ H
    · exact .coef (z := 0) (.inl ⟨⟨_, rfl⟩, rfl, rfl⟩) hb rfl hw hv e
    · exact sig rfl hw (by omega) e
  · obtain ⟨hb, rfl, rfl⟩ := h
    obtain ⟨hw, ⟨v, hv, e⟩ | e⟩ := fill_ H
    · exact .coef (.inr ⟨_, _, rfl, rfl, rfl⟩) hb rfl hw hv e
    · exact sig rfl hw (by omega) e
  · obtain ⟨hk, rfl⟩ := h
    obtain ⟨hw, v, hv, e⟩ := save_ H
    exact .newResidual rfl hk rfl hw hv e
  · obtain ⟨hk, rfl⟩ := h
    obtain ⟨hw, v, hv, e⟩ := save_ H
    exact .y rfl hk rfl hw hv e
  · rename_i q k q' r o' x acc
    obtain ⟨rfl, hk, hr, ho, hx, hx1, hx2⟩ := h
    obtain ⟨v, -, ⟨-, j, -, e⟩ | ⟨hw, m, hm, j, hj, e⟩ | ⟨-, j, -, e⟩⟩ := H
    · exact (ne_cl e).elim
    · have e := sm_eq e
      obtain ⟨h, hh, ho⟩ : ∃ h < 2, o' = 163840 + 24576 * (k % 2) + 12288 * h := by
        rcases ho with h | h
        exacts [⟨0, by omega, h⟩, ⟨1, by omega, h⟩]
      rw [ho, hx] at e
      exact .mul rfl ⟨hk, hh, by omega, by omega⟩ (by rw [← ho, ← hx, ← hr]) hw ⟨hm, hj⟩ e
    · exact (ne_cl e).elim
  · rename_i g el q k st o' a
    obtain ⟨hw, v, hv, e⟩ := sm_ H
    obtain ⟨hk, ha, ha', h1, h2, h3⟩ := h
    subst hw
    have ea : a = 2 * (a / 2) + g := by omega
    rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have eo : o' = 32768 * k + 8192 * (o' % 32768 / 8192) + 1024 * (o' % 8192 / 1024) := by omega
      exact .row (c := a / 2) (r := o' % 32768 / 8192) (h := o' % 8192 / 1024) rfl ⟨hk, by omega, h1, by omega⟩ (by rw [← eo, ← ea]) hv (by rw [← eo, ← ea]; exact e)
    · have eo : o' = 131072 + 8192 * k + 1024 * (o' % 8192 / 1024) := by omega
      exact .rowX (c := a / 2) (h := o' % 8192 / 1024) rfl ⟨hk, h1, by omega⟩ (by rw [← eo, ← ea]) hv (by rw [← eo, ← ea]; exact e)
  · rename_i g el q o'
    obtain ⟨hw, v, hv, e⟩ := sm_ H
    rcases h with ⟨h1 | h1, h2⟩
    · have eo : o' = Buf.pre.slots + 1024 * (q % 2) + 128 * (o' % 256 / 128) := by simp only [Buf.slots]; omega
      exact .prePost (h := o' % 256 / 128) rfl (.inl rfl) (by omega) (by rw [← eo]) hw hv (by rw [← eo]; exact e)
    · have eo : o' = Buf.post.slots + 1024 * (q % 2) + 128 * (o' % 256 / 128) := by simp only [Buf.slots]; omega
      exact .prePost (h := o' % 256 / 128) rfl (.inr rfl) (by omega) (by rw [← eo]) hw hv (by rw [← eo]; exact e)
  · obtain ⟨hw, v, hv, e⟩ := sm_ H
    rcases h with ⟨rfl | rfl, hj⟩
    · exact .comb (h := 0) rfl ⟨by omega, hj⟩ rfl hw hv e
    · exact .comb (h := 1) rfl ⟨by omega, hj⟩ rfl hw hv e
  · rename_i g el q last o'
    obtain ⟨hw, v, hv, e⟩ := sm_ H
    obtain ⟨hg, eo, h1, h2, -⟩ := h
    exact .sum rfl ⟨h1, h2⟩ (by rw [← eo]) hw hv (by rw [← eo]; exact e)
  · obtain ⟨hw, v, hv, e⟩ := sm_ H
    rcases h with rfl | rfl
    · exact .drain (g := 0) rfl (by omega) rfl hw hv e
    · exact .drain (g := 1) rfl (by omega) rfl hw hv e
  · obtain ⟨hw, v, hv, e⟩ := sm_ H
    obtain ⟨eo, h1⟩ := h
    exact .lane rfl h1 (by rw [← eo]) hw hv (by rw [← eo]; exact e)
  · obtain h | ⟨hw, ⟨v, hv, e⟩ | ⟨_, _, _, _, _, _, e⟩⟩ := H
    · exact (ne_plain h).elim
    · exact .setBase rfl rfl hw hv (sm_eq e)
    · exact (ne_cl e).elim
  · obtain ⟨hw, v, hv, e⟩ := sm_ H
    exact .getBase rfl rfl hw hv e
  · obtain ⟨hw, v, hv, e⟩ := sm_ H
    exact .setTicket rfl rfl hw hv e
  · obtain ⟨hw, v, hv, e⟩ := sm_ H
    exact .ticket (.inl ⟨_, _, rfl⟩) rfl hw hv e
  · obtain ⟨hw, v, hv, e⟩ := sm_ H
    exact .ticket (.inr ⟨_, rfl⟩) rfl hw hv e
  · obtain h' | ⟨_, _, _, e⟩ := H; exacts [(ne_plain h').elim, by simp [sm] at e]
  · obtain ⟨-, _, -, _, _, -, -, e⟩ := H; exact (ne_gl e).elim
  · obtain ⟨-, _, -, e⟩ := H; exact (ne_gl e).elim
  · obtain h | ⟨-, _, -, e⟩ := H; exacts [(ne_plain h).elim, (ne_cl e).elim]
  · obtain h | ⟨-, _, -, e⟩ := H; exacts [(ne_plain h).elim, (ne_cl e).elim]
  · obtain h | ⟨-, -, _, -, _, -, e⟩ := H; exacts [(ne_plain h).elim, (ne_cl e).elim]

section
variable {S : Launches} {X : Run S} (W : Ways X)

/-- **Who touches byte `o` of the shared array of block `c` of launch `κ`**: a thread of the block, by an item of a leg, and what for; -/
theorem Ways.shared_all {e : X.E} (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) {κ : Fin S.launches.length} {c o : Nat} (hl : X.H.In e (sm ⟨S, κ⟩ c o)) :
    ∃ (t : Thread ⟨S, κ⟩) (j : Nat) (x : Tag × Spot) (it : Item) (p : Place) (wr : Bool), t.1.val = c ∧ W.Use e ⟨κ, t⟩ j x it p wr ∧ SharedUse (W.who ⟨κ, t⟩) x.1 p wr o ∧
      ∀ l, X.H.In e l → ∃ l', (sid S).byte l' = l ∧ p.Hits ⟨S, κ⟩ (W.val ⟨κ, t⟩ j) t.1.val (t.2.val / 32) (t.2.val % 32) x.2.d (W.who ⟨κ, t⟩).base wr l' := by
  obtain ⟨⟨κ', t⟩, j, x, it, p, wr, U, h⟩ := W.touches hi hm
  obtain ⟨l', h1, h2⟩ := h _ hl
  obtain ⟨rfl, rfl, rfl⟩ := sm_of X h2 h1
  refine ⟨t, j, x, it, p, wr, rfl, U, ?_, h⟩
  have hp := List.all_eq_true.1 (List.all_eq_true.1 shared_ok x.1 (Tag.mem_all _ (Who.okay (W.fits _) U.tag))) it U.item
  rw [U.place] at hp
  rw [← W.isW, ← W.isL] at h2
  exact shared_use hp h2
/-- the same alone. -/
theorem Ways.shared {e : X.E} (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) {κ : Fin S.launches.length} {c o : Nat} (hl : X.H.In e (sm ⟨S, κ⟩ c o)) :
    ∃ (t : Thread ⟨S, κ⟩) (j : Nat) (x : Tag × Spot) (it : Item) (p : Place) (wr : Bool), t.1.val = c ∧ W.Use e ⟨κ, t⟩ j x it p wr ∧ SharedUse (W.who ⟨κ, t⟩) x.1 p wr o :=
  let ⟨t, j, x, it, p, wr, h1, h2, h3, _⟩ := W.shared_all hi hm hl; ⟨t, j, x, it, p, wr, h1, h2, h3⟩
end
end Lachesis.MegaMhc
