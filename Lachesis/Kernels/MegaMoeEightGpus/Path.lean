import Kernels.MegaMoeEightGpus.Base

/-!
# What a thread has passed since the last head

Between heads a term of the bank keeps its value (`Way.still`), the branches passed were not taken (`Way.passed`), and what a line of arithmetic or a `mapa` gave is still so (`expand`). `tryAt p t P` tries `P` on a term's value for all threads that may be at line `p`, with all of this. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec

set_option maxRecDepth 100000

/-- The address of place `a` in the window of rank `r`, as a term. -/
def peerT (a r : Term) : Term := .binary (.add 64) (.binary (.mulLo 64) r (.lit (2 ^ 24))) (.binary (.and 64) a (.lit (2 ^ 24 - 1)))

/-- A line of the text that since the last head gave a number that nothing changed. -/
def since (p q : Nat) : Bool := Nat.ble (headOf p) q && Nat.blt q p

/-- What a number stands for that a line since the last head gave. -/
def meant (ks : List Nat) (p v : Nat) : Option Term :=
  let q := (v - 100) / 8
  bif Nat.ble 100 v && Nat.beq ((v - 100) % 8) 0 && since p q then
    (match line q with
    | (none, .mapa _ a b) => bif ks.any (Nat.beq q) then (match rd (bankAt q) a, rd (bankAt q) b with
      | some a, some b => some (peerT a b)
      | _, _ => none) else none
    | _ => raw q).bind fun t => bif t.avoids (ans q 0) (ans p 8) then some t else none
  else none

def expand (ks : List Nat) (p : Nat) : Nat → Term → Term
  | 0, t => t
  | n + 1, .var v => match meant ks p v with | some t => expand ks p n t | none => .var v
  | n + 1, .unary o x => .unary o (expand ks p n x)
  | n + 1, .part x a b => .part (expand ks p n x) a b
  | n + 1, .disp x a b => .disp (expand ks p n x) a b
  | n + 1, .binary o x y => .binary o (expand ks p n x) (expand ks p n y)
  | n + 1, .ternary o x y z => .ternary o (expand ks p n x) (expand ks p n y) (expand ks p n z)
  | _, t => t

/-- The lines since the last head. -/
def lines (p : Nat) : List Nat := (List.range (p - headOf p)).map (headOf p + ·)

/-- The conditions of the branches passed since the last head. -/
def conds (p : Nat) : List Term := (lines p).filterMap fun q => match line q with
  | (some (c, true), .bra _) => (look (bankAt q) c).bind fun t => bif (bounds smallOf (varsOf t [])).isSome && t.avoids (ans q 0) (ans p 8) then some t else none
  | _ => none

/-- The `mapa` lines since the last head that a term rests on. -/
def maps (p : Nat) (t : Term) : List Nat := let vs := varsOf t []; (lines p).filter fun q => vs.any (Nat.beq (ans q 0)) && (match line q with | (none, .mapa ..) => true | _ => false)

/-- What they were asked. -/
def asked (ks : List Nat) (p : Nat) : List (Term × Term) := ks.filterMap fun q => bif Nat.ble len q then some (.lit (2 ^ 25), .lit 2) else match line q with
  | (none, .mapa _ a b) => match rd (bankAt q) a, rd (bankAt q) b with
    | some a, some b => bif a.avoids (ans q 0) (ans p 8) && b.avoids (ans q 0) (ans p 8) then some (a, b) else some (.lit (2 ^ 25), .lit 2)
    | _, _ => some (.lit (2 ^ 25), .lit 2)
  | _ => none

/-- A term's numbers that are not small. -/
def wild : Term → Bool
  | .lit _ => false
  | .var v => !(isBase v || (smallOf v).isSome)
  | .unary _ x | .part x _ _ | .disp x _ _ => wild x
  | .binary _ x y => wild x || wild y
  | .ternary _ x y z => wild x || wild y || wild z

def lowT : Term → Bool
  | .lit _ => true
  | .var v => Nat.blt v 1000000
  | .unary _ x | .part x _ _ | .disp x _ _ => lowT x
  | .binary _ x y => lowT x && lowT y
  | .ternary _ x y z => lowT x && lowT y && lowT z

/-- The parts that take few values though their numbers are not small, each as a number of its own, with their bounds. -/
def loosen : Term → List Nat → Term × List Nat
  | .unary o x, bs => let (x, bs) := loosen x bs; (.unary o x, bs)
  | .part x a b, bs => let (x, bs) := loosen x bs; (.part x a b, bs)
  | .disp x a b, bs => let (x, bs) := loosen x bs; (.disp x a b, bs)
  | .binary o x y, bs =>
    match bif wild x || wild y then (match o, y with
      | .setp .., _ => some 1
      | .and _, .lit m => bif Nat.blt m 64 then some m else none
      | _, _ => none) else none with
    | some m => (.var (1000000 + bs.length), bs ++ [m])
    | none => let (x, bs) := loosen x bs; let (y, bs) := loosen y bs; (.binary o x y, bs)
  | .ternary o x y z, bs => let (x, bs) := loosen x bs; let (y, bs) := loosen y bs; let (z, bs) := loosen z bs; (.ternary o x y z, bs)
  | t, bs => (t, bs)

def few (bs : List Nat) (v : Nat) : Option Nat := bif Nat.blt v 1000000 then smallOf v else bs[v - 1000000]?

def tryAt (p : Nat) (t : Term) (P : (w r l : Nat) → (Nat → Nat) → Nat → Bool) : Bool :=
  let ks := maps p t
  let e := expand ks p 40 t
  let (t', bs) := loosen e []
  let cs := conds p
  let ps := asked ks p
  match bounds (few bs) (ps.foldr (fun x a => varsOf x.1 (varsOf x.2 a)) (cs.foldr varsOf (varsOf t' []))) with
  | some vs => (lowT e && cs.all lowT && ps.all fun x => lowT x.1 && lowT x.2) && (rolesAt p).all fun j => (List.range 32).all fun l => allOver (fun σ => cs.any (fun c => !(Nat.beq (c.eval σ) 0)) ||
      (ps.all (fun x => Nat.blt (x.1.eval σ) (2 ^ 25) && Nat.blt (x.2.eval σ) 2) && P (j / 2) (j % 2) l σ (t'.eval σ))) vs (laneNums (j / 2) (j % 2) l)
  | none => false

/-- A valuation with values for the numbers from 1000000 on. -/
def wide (ρ : Valuation) (vs : List Nat) : Valuation := fun v => if v < 1000000 then ρ v else vs.getD (v - 1000000) 0

theorem wide_low {ρ : Valuation} {vs : List Nat} : ∀ {t : Term}, lowT t = true → t.eval (wide ρ vs) = t.eval ρ
  | .lit _, _ => rfl
  | .var v, h => by simp only [lowT, blt_dec, decide_eq_true_eq] at h; simp only [Term.eval, wide, h, ite_true]
  | .unary _ x, h => by simp only [Term.eval]; rw [wide_low (t := x) h]
  | .part x _ _, h => by simp only [Term.eval]; rw [wide_low (t := x) h]
  | .disp x _ _, h => by simp only [Term.eval]; rw [wide_low (t := x) h]
  | .binary _ x y, h => by simp only [lowT, Bool.and_eq_true] at h; simp only [Term.eval]; rw [wide_low h.1, wide_low h.2]
  | .ternary _ x y z, h => by simp only [lowT, Bool.and_eq_true] at h; simp only [Term.eval]; rw [wide_low h.1.1, wide_low h.1.2, wide_low h.2]

/-- The loosened term has the value of the term, for some values in the bounds. -/
theorem loosen_ok (ρ : Valuation) : ∀ {t : Term} {bs : List Nat} {t' : Term} {bs' : List Nat}, lowT t = true → loosen t bs = (t', bs') → ∃ cs us, bs' = bs ++ cs ∧ us.length = cs.length ∧ (∀ i b, cs[i]? = some b → us.getD i 0 ≤ b) ∧ ∀ vs ws, vs.length = bs.length → t'.eval (wide ρ (vs ++ us ++ ws)) = t.eval ρ := by
  have two : ∀ {bs cs cs2 us us2 : List Nat}, us.length = cs.length → (∀ i b, cs[i]? = some b → us.getD i 0 ≤ b) → (∀ i b, cs2[i]? = some b → us2.getD i 0 ≤ b) → ∀ i b, (cs ++ cs2)[i]? = some b → (us ++ us2).getD i 0 ≤ b := fun hl h1 h2 i b h => by
    rw [List.getElem?_append] at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_append, hl]
    split at h
    · rename_i hi; simp only [hi, ite_true]; have := h1 i b h; rwa [List.getD_eq_getElem?_getD] at this
    · rename_i hi; simp only [hi, ite_false]; have := h2 _ b h; rwa [List.getD_eq_getElem?_getD] at this
  intro t
  induction t with
  | lit n => intro bs t' bs' _ h; cases h; exact ⟨[], [], by simp, rfl, by simp, fun _ _ _ => rfl⟩
  | var v => intro bs t' bs' hl h; cases h; exact ⟨[], [], by simp, rfl, by simp, fun _ _ _ => wide_low hl⟩
  | unary o x ih =>
    intro bs t' bs' hl h
    simp only [loosen] at h; cases h
    obtain ⟨cs, us, h1, h2, h3, h4⟩ := ih (bs := bs) hl rfl
    exact ⟨cs, us, h1, h2, h3, fun vs ws hv => by simp only [Term.eval, h4 vs ws hv]⟩
  | part x a b ih =>
    intro bs t' bs' hl h
    simp only [loosen] at h; cases h
    obtain ⟨cs, us, h1, h2, h3, h4⟩ := ih (bs := bs) hl rfl
    exact ⟨cs, us, h1, h2, h3, fun vs ws hv => by simp only [Term.eval, h4 vs ws hv]⟩
  | disp x a b ih =>
    intro bs t' bs' hl h
    simp only [loosen] at h; cases h
    obtain ⟨cs, us, h1, h2, h3, h4⟩ := ih (bs := bs) hl rfl
    exact ⟨cs, us, h1, h2, h3, fun vs ws hv => by simp only [Term.eval, h4 vs ws hv]⟩
  | binary o x y ihx ihy =>
    intro bs t' bs' hl h
    simp only [lowT, Bool.and_eq_true] at hl
    simp only [loosen] at h
    split at h
    · rename_i m hm
      cases h
      have hb : (Term.binary o x y).eval ρ ≤ m := by
        rw [Bool.cond_eq_ite] at hm
        split at hm
        · split at hm
          · cases hm; simp only [Term.eval, AluOp.apply]; split <;> omega
          · rename_i w n _
            rw [Bool.cond_eq_ite] at hm
            split at hm <;> cases hm
            simp only [Term.eval, AluOp.apply]
            exact (Nat.mod_le ..).trans Nat.and_le_right
          · cases hm
        · cases hm
      refine ⟨[m], [(Term.binary o x y).eval ρ], rfl, rfl, ?_, fun vs ws hv => ?_⟩
      · intro i b h
        cases i with
        | zero => cases h; exact hb
        | succ i => simp at h
      · simp only [Term.eval, wide, show ¬(1000000 + bs.length < 1000000) by omega, ite_false, show 1000000 + bs.length - 1000000 = bs.length by omega]
        rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hv]
        simp
    · cases h
      obtain ⟨cs, us, h1, h2, h3, h4⟩ := ihx (bs := bs) hl.1 rfl
      obtain ⟨cs2, us2, g1, g2, g3, g4⟩ := ihy (bs := (loosen x bs).2) hl.2 rfl
      refine ⟨cs ++ cs2, us ++ us2, by rw [g1, h1, List.append_assoc], by simp [h2, g2], two (bs := bs) h2 h3 g3, fun vs ws hv => ?_⟩
      simp only [Term.eval]
      rw [show vs ++ (us ++ us2) ++ ws = vs ++ us ++ (us2 ++ ws) by simp, h4 vs _ hv, show vs ++ us ++ (us2 ++ ws) = (vs ++ us) ++ us2 ++ ws by simp, g4 (vs ++ us) ws (by rw [h1]; simp [hv, h2])]
  | ternary o x y z ihx ihy ihz =>
    intro bs t' bs' hl h
    simp only [lowT, Bool.and_eq_true] at hl
    simp only [loosen] at h; cases h
    obtain ⟨cs, us, h1, h2, h3, h4⟩ := ihx (bs := bs) hl.1.1 rfl
    obtain ⟨cs2, us2, g1, g2, g3, g4⟩ := ihy (bs := (loosen x bs).2) hl.1.2 rfl
    obtain ⟨cs3, us3, k1, k2, k3, k4⟩ := ihz (bs := (loosen y (loosen x bs).2).2) hl.2 rfl
    refine ⟨cs ++ cs2 ++ cs3, us ++ us2 ++ us3, by rw [k1, g1, h1]; simp, by simp [h2, g2, k2], two (bs := bs) (by simp [h2, g2]) (two (bs := bs) h2 h3 g3) k3, fun vs ws hv => ?_⟩
    simp only [Term.eval]
    rw [show vs ++ (us ++ us2 ++ us3) ++ ws = vs ++ us ++ (us2 ++ us3 ++ ws) by simp, h4 vs _ hv, show vs ++ us ++ (us2 ++ us3 ++ ws) = (vs ++ us) ++ us2 ++ (us3 ++ ws) by simp, g4 (vs ++ us) _ (by rw [h1]; simp [hv, h2]),
      show (vs ++ us) ++ us2 ++ (us3 ++ ws) = (vs ++ us ++ us2) ++ us3 ++ ws by simp, k4 (vs ++ us ++ us2) ws (by rw [g1, h1]; simp [hv, h2, g2])]

variable {e : Env Nat Loc} {rs : List Rec} {z : State} {st : Nat → State} {ρ : Nat → Valuation}

theorem targets : ((List.range len).all fun p => match (line p).2 with | .bra t => (cutOf t).isSome | _ => true) = true := by decide +kernel

theorem no_head : ∀ {p q : Nat}, headOf p < q → q ≤ p → cutOf q = none
  | 0, q, h1, h2 => by omega
  | p + 1, q, h1, h2 => by
    unfold headOf at h1
    cases h : cutOf (p + 1) with
    | some _ => rw [h] at h1; simp only at h1; omega
    | none =>
      rw [h] at h1
      rcases Nat.lt_or_ge q (p + 1) with h3 | h3
      · exact no_head h1 (by omega)
      · obtain rfl : q = p + 1 := by omega
        exact h

namespace Way
variable (T : Way e rs z st ρ) {i m p q : Nat}
include T

/-- Since the last head, what the bank held then keeps its value. -/
theorem still (hi : i ≤ rs.length) (hp : (st i).pc = p) (hl : p < len) (hm : m ≤ p - headOf p) {t : Term} (ht : t.avoids (ans (p - m) 0) (ans p 8) = true) : t.eval (ρ i) = t.eval (ρ (i - m)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    obtain ⟨h1, h2⟩ := T.stretch hi hp hl
    have a1 := h2 (m + 1) hm
    have a0 := h2 m (by omega)
    have hav : t.avoids (ans (p - m) 0) (ans p 8) = true := by
      clear ih
      induction t with
      | lit => rfl
      | var v => simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq] at ht ⊢; unfold ans at *; omega
      | unary o x ih => exact ih ht
      | part x a b ih => exact ih ht
      | disp x a b ih => exact ih ht
      | binary o x y i1 i2 => simp only [Term.avoids, Bool.and_eq_true] at ht ⊢; exact ⟨i1 ht.1, i2 ht.2⟩
      | ternary o x y z i1 i2 i3 => simp only [Term.avoids, Bool.and_eq_true] at ht ⊢; exact ⟨⟨i1 ht.1.1, i2 ht.1.2⟩, i3 ht.2⟩
    rw [ih (by omega) hav]
    have hstep : i - m = (i - (m + 1)) + 1 := by omega
    refine eval_avoids (lo := ans (p - (m + 1)) 0) (hi := ans p 8) (fun v hv => ?_) t ht
    rw [hstep]
    refine T.keep (by omega) ?_ ?_
    · rw [a1]; unfold ans at *; omega
    · rw [← hstep, a0]
      have hn : cutOf (p - m) = none := no_head (p := p) (by omega) (by omega)
      unfold ownBy; rw [hn]

/-- A line since the last head, where the thread was at it. -/
theorem at_ (hi : i ≤ rs.length) (hp : (st i).pc = p) (hl : p < len) (h1 : headOf p ≤ q) (h2 : q < p) : p - q ≤ i ∧ (st (i - (p - q))).pc = q ∧ i - (p - q) < rs.length ∧ (st (i - (p - q) + 1)).pc = q + 1 := by
  obtain ⟨h3, h4⟩ := T.stretch hi hp hl
  have h5 := h4 (p - q) (by omega)
  have h6 := h4 (p - q - 1) (by omega)
  refine ⟨by omega, by rw [h5]; omega, by omega, ?_⟩
  rw [show i - (p - q) + 1 = i - (p - q - 1) by omega, h6]; omega

theorem still' (hi : i ≤ rs.length) (hp : (st i).pc = p) (hl : p < len) (h1 : headOf p ≤ q) (h2 : q ≤ p) {t : Term} (ht : t.avoids (ans q 0) (ans p 8) = true) : t.eval (ρ i) = t.eval (ρ (i - (p - q))) :=
  T.still hi hp hl (by omega) (by rwa [show p - (p - q) = q by omega])

/-- A branch passed was not taken. -/
theorem passed (hi : i ≤ rs.length) (hp : (st i).pc = p) (hl : p < len) : ∀ c ∈ conds p, c.eval (ρ i) = 0 := by
  intro c hc
  unfold conds lines at hc
  simp only [List.mem_filterMap, List.mem_map, List.mem_range] at hc
  obtain ⟨q, ⟨j, hj, rfl⟩, hc⟩ := hc
  obtain ⟨h1, h2, h3, h4⟩ := T.at_ hi hp hl (q := headOf p + j) (by omega) (by omega)
  split at hc
  · rename_i r t hq
    obtain ⟨u, hu, hc⟩ := Option.bind_eq_some_iff.1 hc
    rw [Bool.cond_eq_ite] at hc
    split at hc
    · rename_i hb
      cases hc
      rw [Bool.and_eq_true] at hb
      have N := T.nx h3
      rw [T.still' hi hp hl (by omega) (by omega) hb.2]
      obtain ⟨v, h5, h6, -⟩ := N.branch (by rw [h2]; exact hq)
      have h7 := N.on.2 (by rw [h2]; exact hu)
      rw [h5] at h7
      rw [← Option.some.inj h7]
      by_contra hv
      rw [h4, ite_eq_left hv] at h6
      have h8 := List.all_eq_true.1 targets _ (List.mem_range.2 (by omega : headOf p + j < len))
      rw [hq] at h8
      simp only at h8
      rw [← h6] at h8
      exact absurd (no_head (p := p) (q := headOf p + j + 1) (by omega) (by omega)) (by intro hn; rw [hn] at h8; cases h8)
    · cases hc
  · cases hc

/-- What a line of arithmetic since the last head computed. -/
theorem gave_raw (hi : i ≤ rs.length) (hp : (st i).pc = p) (hl : p < len) (h1 : headOf p ≤ q) (h2 : q < p) {t : Term} (hr : raw q = some t) (ha : t.avoids (ans q 0) (ans p 8) = true) : ρ i (ans q 0) = t.eval (ρ i) := by
  obtain ⟨h3, h4, h5, h6⟩ := T.at_ hi hp hl h1 h2
  have N := T.nx h5
  have h7 := raw_ok N (by rw [h4]; exact hr)
  rw [T.still' hi hp hl h1 h2.le ha]
  have h8 : (Term.var (ans q 0)).eval (ρ i) = (Term.var (ans q 0)).eval (ρ (i - (p - (q + 1)))) := T.still' hi hp hl (by omega) (by omega) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega)
  change ρ i (ans q 0) = ρ _ (ans q 0) at h8
  rw [h8, show i - (p - (q + 1)) = i - (p - q) + 1 by omega, ← h7, h4]
  unfold raw at hr
  split at hr
  · rename_i o d xs hq
    have h9 := T.gave h5 (k := 0) (r := d) (by rw [h4, hq]; rfl) (by decide)
    rw [h4] at h9
    rw [h9, hq]; rfl
  · cases hr

/-- What a `mapa` since the last head gave, asked of a place in the pair's windows. -/
theorem gave_mapa (hmap : ∀ a r, a < 2 ^ 25 → r < 2 → e.mapa a r = some (r * 2 ^ 24 + a % 2 ^ 24)) (hi : i ≤ rs.length) (hp : (st i).pc = p) (hl : p < len) (h1 : headOf p ≤ q) (h2 : q < p) {x : Nat} {a b : Src Nat} (hq : line q = (none, .mapa x a b)) {ta tb : Term} (hta : rd (bankAt q) a = some ta) (htb : rd (bankAt q) b = some tb)
    (haa : ta.avoids (ans q 0) (ans p 8) = true) (hab : tb.avoids (ans q 0) (ans p 8) = true) (ha : ta.eval (ρ i) < 2 ^ 25) (hb : tb.eval (ρ i) < 2) : ρ i (ans q 0) = tb.eval (ρ i) * 2 ^ 24 + ta.eval (ρ i) % 2 ^ 24 := by
  obtain ⟨h3, h4, h5, h6⟩ := T.at_ hi hp hl h1 h2
  have N := T.nx h5
  have ea := T.still' hi hp hl h1 h2.le haa
  have eb := T.still' hi hp hl h1 h2.le hab
  have va := rd_ok N.win N.lt32 N.on.2 (by rw [h4]; exact hta)
  have vb := rd_ok N.win N.lt32 N.on.2 (by rw [h4]; exact htb)
  rw [← ea] at va; rw [← eb] at vb
  have hl' : line (st (i - (p - q))).pc = (none, .mapa x a b) := by rw [h4]; exact hq
  have hs : ∀ told pick, (Instr.mapa x a b).step e (st (i - (p - q))) told pick = some (⟨[], []⟩, ((st (i - (p - q))).set x (tb.eval (ρ i) * 2 ^ 24 + ta.eval (ρ i) % 2 ^ 24)).adv) := fun told pick => by
    simp only [Instr.step, va, vb, hmap _ _ ha hb, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  obtain ⟨told, pick, h7⟩ := Flow.took (by rw [N.fetch, hl']) rfl (N.takes (N.valid_of hl' (hs ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all)))
  rw [hs, Option.some.injEq, Prod.mk.injEq] at h7
  have h8 : (Term.var (ans q 0)).eval (ρ i) = (Term.var (ans q 0)).eval (ρ (i - (p - (q + 1)))) := T.still' hi hp hl (by omega) (by omega) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega)
  change ρ i (ans q 0) = ρ _ (ans q 0) at h8
  rw [h8, show i - (p - (q + 1)) = i - (p - q) + 1 by omega]
  have h9 := T.gave h5 (k := 0) (r := x) (by rw [h4, hq]; rfl) (by decide)
  rw [h4] at h9
  rw [h9, ← h7.2]
  simp [TState.adv, TState.set]
end Way

theorem peerT_eval {ρ : Valuation} {a b : Term} (hb : b.eval ρ < 2) : (peerT a b).eval ρ = b.eval ρ * 2 ^ 24 + a.eval ρ % 2 ^ 24 := by
  simp only [peerT, Term.eval, AluOp.apply]
  rw [Nat.and_two_pow_sub_one_eq_mod]
  have : a.eval ρ % 2 ^ 24 < 2 ^ 24 := Nat.mod_lt _ (by decide)
  omega

namespace Way
variable (T : Way e rs z st ρ) {i m p q : Nat}
include T

theorem meant_ok (hmap : ∀ a r, a < 2 ^ 25 → r < 2 → e.mapa a r = some (r * 2 ^ 24 + a % 2 ^ 24)) (hi : i ≤ rs.length) (hp : (st i).pc = p) (hl : p < len) {ks : List Nat} (hask : ∀ x ∈ asked ks p, x.1.eval (ρ i) < 2 ^ 25 ∧ x.2.eval (ρ i) < 2) {v : Nat} {t : Term} (h : meant ks p v = some t) : ρ i v = t.eval (ρ i) := by
  unfold meant at h
  simp only [Bool.cond_eq_ite] at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, since, ble_dec, blt_dec, beq_dec, decide_eq_true_eq] at hc
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hc
    have hv : v = ans ((v - 100) / 8) 0 := by unfold ans; omega
    generalize (v - 100) / 8 = q at h h3 h4 hv
    subst hv
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · rename_i hav
      cases h
      split at hu
      · rename_i x a b hq
        split at hu
        swap
        · cases hu
        rename_i hks
        split at hu
        · rename_i ta tb hta htb
          cases hu
          have hav' : ta.avoids (ans q 0) (ans p 8) = true ∧ tb.avoids (ans q 0) (ans p 8) = true := by
            simp only [peerT, Term.avoids, Bool.and_eq_true, Bool.and_true] at hav; exact ⟨hav.2, hav.1⟩
          have := hask (ta, tb) (by
            unfold asked
            obtain ⟨q', h5, h6⟩ := List.any_eq_true.1 hks
            rw [Nat.beq_eq] at h6; subst h6
            refine List.mem_filterMap.2 ⟨q, h5, ?_⟩
            rw [ble_dec, decide_eq_false (by omega), Bool.cond_false, hq]; simp only [hta, htb, hav'.1, hav'.2, Bool.and_self, Bool.cond_true])
          rw [peerT_eval this.2]
          exact T.gave_mapa hmap hi hp hl h3 h4 hq hta htb hav'.1 hav'.2 this.1 this.2
        · cases hu
      · exact T.gave_raw hi hp hl h3 h4 hu hav
    · cases h
  · cases h

theorem expand_ok (hmap : ∀ a r, a < 2 ^ 25 → r < 2 → e.mapa a r = some (r * 2 ^ 24 + a % 2 ^ 24)) (hi : i ≤ rs.length) (hp : (st i).pc = p) (hl : p < len) {ks : List Nat} (hask : ∀ x ∈ asked ks p, x.1.eval (ρ i) < 2 ^ 25 ∧ x.2.eval (ρ i) < 2) : ∀ (n : Nat) (t : Term), (expand ks p n t).eval (ρ i) = t.eval (ρ i)
  | 0, t => by unfold expand; rfl
  | n + 1, t => by
    cases t with
    | lit => rfl
    | var v =>
      unfold expand
      cases h : meant ks p v with
      | none => rfl
      | some u => simp only [expand_ok hmap hi hp hl hask n u]; exact (T.meant_ok hmap hi hp hl hask h).symm
    | unary o x => simp only [expand, Term.eval, expand_ok hmap hi hp hl hask n x]
    | part x a b => simp only [expand, Term.eval, expand_ok hmap hi hp hl hask n x]
    | disp x a b => simp only [expand, Term.eval, expand_ok hmap hi hp hl hask n x]
    | binary o x y => simp only [expand, Term.eval, expand_ok hmap hi hp hl hask n x, expand_ok hmap hi hp hl hask n y]
    | ternary o x y w => simp only [expand, Term.eval, expand_ok hmap hi hp hl hask n x, expand_ok hmap hi hp hl hask n y, expand_ok hmap hi hp hl hask n w]

/-- **What is tried at a line holds there.** -/
theorem tried (hmap : ∀ a r, a < 2 ^ 25 → r < 2 → e.mapa a r = some (r * 2 ^ 24 + a % 2 ^ 24)) (hi : i ≤ rs.length) (hp : (st i).pc = p) (hl : p < len) {w r l : Nat} (hf : Fit w r l (ρ i)) (hr : (roleAt p).testBit (2 * w + r) = true) (h2 : r < 2) (hw : w < 16) (hl32 : l < 32)
    {t : Term} {P : (w r l : Nat) → (Nat → Nat) → Nat → Bool} (h : tryAt p t P = true) : ∃ σ, P w r l σ (t.eval (ρ i)) = true ∧ ∀ u, u ∈ varsOf (loosen (expand (maps p t) p 40 t) []).1 [] → u < 1000000 → σ u = ρ i u := by
  unfold tryAt at h
  generalize maps p t = ks at h ⊢
  cases hlo : loosen (expand ks p 40 t) [] with
  | mk t' bs =>
  simp only [hlo] at h ⊢
  split at h
  · rename_i vs hb
    rw [Bool.and_eq_true] at h
    obtain ⟨hlow, h⟩ := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at hlow
    obtain ⟨⟨hlow, hlowc⟩, hlowp⟩ := hlow
    obtain ⟨cs0, us, hbs, hus, hle, hev⟩ := loosen_ok (ρ i) hlow hlo
    rw [List.nil_append] at hbs; subst hbs
    have hev := hev [] [] rfl
    rw [List.nil_append, List.append_nil] at hev
    generalize hρ : wide (ρ i) us = ρ' at hev
    have hsm : ∀ v n, few bs v = some n → ρ' v ≤ n := fun v n hv => by
      unfold few at hv
      rw [← hρ]; unfold wide
      by_cases h1 : v < 1000000
      · rw [blt_dec, decide_eq_true h1, Bool.cond_true] at hv; simp only [h1, ite_true]; exact hf.small v n hv
      · rw [blt_dec, decide_eq_false h1, Bool.cond_false] at hv; simp only [h1, ite_false]; exact hle _ _ hv
    have hbase : ∀ u, isBase u = true → ρ' u = laneNums w r l u := fun u hu => by
      have : u < 1000000 := by simp only [isBase, Bool.or_eq_true, blt_dec, beq_dec, decide_eq_true_eq] at hu; omega
      rw [← hρ]; simp only [wide, this, ite_true]; exact hf.base u hu
    obtain ⟨h3, h4⟩ := bounds_ok hsm hb
    have h5 := List.all_eq_true.1 (List.all_eq_true.1 h (2 * w + r) (List.mem_filter.2 ⟨List.mem_range.2 (by omega), hr⟩)) l (List.mem_range.2 hl32)
    rw [show (2 * w + r) / 2 = w by omega, show (2 * w + r) % 2 = r by omega] at h5
    obtain ⟨σ, h6, h7, h8⟩ := allOver_ok h5 h4
    rw [h3] at h7 h8
    have mono : ∀ (t : Term) (a : List Nat) u, u ∈ a → u ∈ varsOf t a := eval_on.mem_varsOf
    have foldc : ∀ (cs : List Term) (a : List Nat) u, u ∈ a → u ∈ cs.foldr varsOf a := fun cs a => by
      induction cs with
      | nil => exact fun _ h => h
      | cons c cs ih => exact fun u h => mono c _ u (ih u h)
    have foldp : ∀ (ps : List (Term × Term)) (a : List Nat) u, u ∈ a → u ∈ ps.foldr (fun x a => varsOf x.1 (varsOf x.2 a)) a := fun ps a => by
      induction ps with
      | nil => exact fun _ h => h
      | cons c cs ih => exact fun u h => mono _ _ u (mono _ _ u (ih u h))
    generalize hA : varsOf t' [] = A at *
    have same : ∀ u, (isBase u = true ∨ u ∈ (asked ks p).foldr (fun x a => varsOf x.1 (varsOf x.2 a)) ((conds p).foldr varsOf A)) → ρ' u = σ u := fun u hu => by
      by_cases hv : u ∈ (asked ks p).foldr (fun x a => varsOf x.1 (varsOf x.2 a)) ((conds p).foldr varsOf A)
      · exact (h7 u hv).symm
      · rw [h8 u hv, hbase u (hu.resolve_right hv)]
    have hcs : ∀ c ∈ conds p, c.eval (ρ i) = c.eval σ := fun c hc => by
      have key : ∀ (cs : List Term) (B : List Nat), c ∈ cs → ∃ D, ∀ u, u ∈ varsOf c D → u ∈ cs.foldr varsOf B := fun cs B => by
        induction cs with
        | nil => exact fun h => by cases h
        | cons a cs ih =>
          intro h
          rcases List.mem_cons.1 h with rfl | h
          · exact ⟨_, fun u h => h⟩
          · obtain ⟨D, hD⟩ := ih h; exact ⟨D, fun u h => mono a _ u (hD u h)⟩
      obtain ⟨D, hD⟩ := key (conds p) A hc
      have hlc : lowT c = true := List.all_eq_true.1 hlowc c hc
      rw [← wide_low (vs := us) hlc, hρ]
      exact eval_on (a := D) fun u hu => same u (hu.imp_right fun h => foldp _ _ u (hD u h))
    have hpass := T.passed hi hp hl
    rw [Bool.or_eq_true, Bool.and_eq_true] at h6
    obtain ⟨h9, h10⟩ := h6.resolve_left (by
      intro h
      obtain ⟨c, hc, h⟩ := List.any_eq_true.1 h
      rw [← hcs c hc, hpass c hc] at h; cases h)
    have hask : ∀ x ∈ asked ks p, x.1.eval (ρ i) < 2 ^ 25 ∧ x.2.eval (ρ i) < 2 := fun x hx => by
      have := List.all_eq_true.1 h9 x hx
      rw [Bool.and_eq_true, blt_dec, blt_dec, decide_eq_true_eq, decide_eq_true_eq] at this
      have key : ∀ (ps : List (Term × Term)) (B : List Nat), x ∈ ps → ∃ D, ∀ u, u ∈ varsOf x.1 (varsOf x.2 D) → u ∈ ps.foldr (fun x a => varsOf x.1 (varsOf x.2 a)) B := fun ps B => by
        induction ps with
        | nil => exact fun h => by cases h
        | cons a cs ih =>
          intro h
          rcases List.mem_cons.1 h with rfl | h
          · exact ⟨_, fun u h => h⟩
          · obtain ⟨D, hD⟩ := ih h; exact ⟨D, fun u h => mono _ _ u (mono _ _ u (hD u h))⟩
      obtain ⟨D, hD⟩ := key (asked ks p) ((conds p).foldr varsOf A) hx
      have hlx : lowT x.1 = true ∧ lowT x.2 = true := by simpa only [Bool.and_eq_true] using List.all_eq_true.1 hlowp x hx
      rw [← wide_low (vs := us) hlx.1, ← wide_low (vs := us) hlx.2, hρ]
      rw [eval_on (ρ' := σ) (a := varsOf x.2 D) fun u hu => same u (hu.imp_right (hD u)), eval_on (ρ' := σ) (t := x.2) (a := D) fun u hu => same u (hu.imp_right fun h => hD u (mono _ _ u h))]
      exact this
    refine ⟨σ, ?_, fun u hu hu6 => ?_⟩
    · rw [← T.expand_ok hmap hi hp hl hask 40 t, ← hev, eval_on (ρ' := σ) (a := []) fun u hu => same u (hu.imp_right fun h => foldp _ _ u (foldc _ _ u (hA ▸ h)))]
      exact h10
    · rw [← same u (.inr (foldp _ _ u (foldc _ _ u hu))), ← hρ]; simp only [wide, hu6, ite_true]
  · cases h
end Way
end Lachesis.MegaMoeEightGpus
