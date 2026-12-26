import Kernels.Llama4RoutingNext.Walk5

/-! # The experts of a block's tokens -/

namespace Lachesis.Llama4RoutingNext
open Front

theorem ident_eq (v : Nat) : AluOp.apply (.cvt 32 16 true) [v] = ident v := by exact id rfl
theorem ident_lt (v : Nat) : ident v < 2 ^ 32 := by unfold ident ofInt; omega

/-- The kernel's test for a foreign expert. -/
theorem foreign {k : KLaunch} (h : Contract k) {e : Nat} (he : e < 2 ^ 32) :
    ((toInt 32 (ofInt 32 ((e : Int) - start k)) < toInt 32 0 ∨ toInt 32 (locals k) ≤ toInt 32 (ofInt 32 ((e : Int) - start k))) ∨
      ¬AluOp.apply (.and 32) [ofInt 32 ((e : Int) - start k), 0] % 2 ^ 32 = 0 % 2 ^ 32) ↔ ¬Local k e := by
  have h0 : AluOp.apply (.and 32) [ofInt 32 ((e : Int) - start k), 0] = 0 := by
    change (_ &&& 0) % 2 ^ 32 = 0
    simp
  have h1 := h.locals_; have h2 := h.experts_
  rw [h0]
  unfold Local toInt ofInt
  omega

theorem Local.lt {k : KLaunch} (h : Contract k) {e : Nat} (he : Local k e) : e < experts k ∧ e < 128 := by
  have h1 := h.locals_; have h2 := h.experts_; unfold Local at he; omega

attribute [local irreducible] par bits toInt tokens experts log tile start locals places tilesMost blocks up ident

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {cw : Nat} {ac : Nat} [hac : Fact (ac ≤ tokens k)]

/-- The registers that the loop over the blocks aceeps. -/
def keepL (k : KLaunch) (ac : Nat) (t : Thread k) : Regs :=
  [(4, 262144), (5, t.2.val), (17, 1), (18, ac), (20, blocks ac), (35, places k), (24, experts k), (716, start k), (712, locals k), (713, 0), (715, Arr.packed.addr k), (719, 0),
    (724, (Arr.counts.addr k + 4 * (experts k + t.2.val)) % 2 ^ 64), (725, Arr.placeOf.addr k), (726, Arr.indexAt.addr k), (727, Arr.indexAt.addr k), (728, Arr.tokenAt.addr k), (729, Arr.tokenAt.addr k), (730, k.grid.1)]

/-- With block `b` at hand. -/
def keepB (k : KLaunch) (ac : Nat) (t : Thread k) (b : Nat) : Regs := (104, b) :: (733, 1024 * b + t.2.val + 512) :: (734, 1024 * b + 512) :: keepL k ac t

/-- Token `j`'s expert and rank. -/
def pair (j : Fin 8) (x : Nat × Nat) : Regs := [([751, 764, 777, 790, 851, 864, 877, 890].getD j.val 0, x.1), ([758, 771, 784, 797, 858, 871, 884, 897].getD j.val 0, x.2)]

/-- The first `n` tokens' experts and ranks. -/
def pairs (n : Nat) (x : Eight) : Regs := (List.finRange 8).flatMap fun j => if j.val < n then pair j (x j) else []

def keepX (k : KLaunch) (ac : Nat) (t : Thread k) (b n : Nat) (x : Eight) : Regs := keepB k ac t b ++ pairs n x

theorem tick_skip {c u it b j : Nat} {K} (h : ac ≤ tok u b j) : tick k ac c u it b j K = K (0, 0) := by rw [tick, ite_eq_right (by omega)]

theorem Go.then {n n' pc q m : Nat} {b : Regs} {b' : Nat × Nat → Regs} {it bl j : Nat} {K : Nat × Nat → Tree} (h : (∀ x, x.1 < 2 ^ 32 → Go k d t cw n q m (b' x) (K x)) → Go k d t cw n' pc m b (tick k ac t.1.val t.2.val it bl j K)) (h' : ∀ x, x.1 < 2 ^ 32 → Go k d t cw n q m (b' x) (K x)) : Go k d t cw n' pc m b (tick k ac t.1.val t.2.val it bl j K) := h h'

theorem Setup.halfOf (h : Setup k d) (t : Thread k) {b j a : Nat} {o : Int} (hj : tok t.2.val b j < tokens k) (ha : a = Arr.packed.addr k + 4 * (1024 * b + t.2.val)) (ho : o = 2 + 512 * (j : Int)) :
    (env k d t).bytes (.sp .global) 2 2 (ofInt 64 ((a : Int) + o)) = some (half k (tok t.2.val b j)) := by
  refine h.halfAt t hj fun hl => ?_
  subst ha ho
  unfold tok at hl ⊢
  exact disp64 (by omega) (by omega)

theorem Go.no {n pc m : Nat} {b : Regs} {T F : Tree} {p : Prop} {i : Decidable p} (hp : ¬p) (h : Go k d t cw n pc m b F) : Go k d t cw n pc m b (@ite _ p i T F) := by rwa [ite_eq_right hp]
theorem Go.yes {n pc m : Nat} {b : Regs} {T F : Tree} {p : Prop} {i : Decidable p} (hp : p) (h : Go k d t cw n pc m b T) : Go k d t cw n pc m b (@ite _ p i T F) := by rwa [ite_eq_left hp]

theorem small8 {x0 x1 x2 x3 x4 x5 x6 x7 : Nat × Nat} (h0 : x0.1 < 2 ^ 32) (h1 : x1.1 < 2 ^ 32) (h2 : x2.1 < 2 ^ 32) (h3 : x3.1 < 2 ^ 32) (h4 : x4.1 < 2 ^ 32) (h5 : x5.1 < 2 ^ 32) (h6 : x6.1 < 2 ^ 32)
    (h7 : x7.1 < 2 ^ 32) : ∀ j : Fin 8, ((![x0, x1, x2, x3, x4, x5, x6, x7] : Eight) j).1 < 2 ^ 32 := by
  intro j; fin_cases j <;> assumption

/-- One token's load, test and tick. -/
syntax "token" term "with" term : tactic
macro_rules
  | `(tactic| token $ht with $cont) => `(tactic| (
      rw [tick, ite_eq_left $ht]
      refine Go.ld ‹Setup _ _› rfl rfl rfl (Setup.halfOf ‹Setup _ _› _ (Nat.lt_of_lt_of_le $ht (Fact.out : _ ≤ tokens _)) rfl (by norm_num)) fun v => ?_
      simp only [List.headD_cons]
      go to ident v by
        exact ident_eq v
      have he := ident_lt v
      go 8
      refine Go.bra ‹Setup _ _› rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · rw [ind_ne] at hq
        refine Go.no ((foreign (Setup.host ‹Setup _ _›) he).1 hq) ?_
        exact ($cont (ident v, 0) he).close (by omega) (by stay)
      · rw [ind_eq] at hq
        have hl := not_not.1 fun hn => hq ((foreign (Setup.host ‹Setup _ _›) he).2 hn)
        have hlt := hl.lt (Setup.host ‹Setup _ _›)
        refine Go.yes hl ?_
        go to 4 * ident v by
          exact a_shl2 (by omega)
        go
        go to 1536 + 4 * ident v by
          rw [a_add]; omega
        refine Go.atom ‹Setup _ _› rfl rfl rfl rfl (Setup.shAt ‹Setup _ _› _ (v := countVar) (by simp) (i := ident v) (by change _ < 512; omega) (disp32 (b := 1536 + 4 * ident v) (by omega) (by omega))) rfl fun r => ?_
        simp only [List.headD_cons]
        first
          | exact ($cont (ident v, r) he).close (by omega) (by stay)
          | (refine Go.jump ‹Setup _ _› rfl rfl ?_
             exact ($cont (ident v, r) he).close (by omega) (by stay))))

set_option maxHeartbeats 4000000 in
/-- A block that is full: eight tokens straight. -/
theorem ticks8 (h : Setup k d) {it b m N : Nat} {K : Eight → Tree} (hb : tok t.2.val b 7 < ac)
    (next : ∀ n ≤ 8, (∀ j < 8, j < n ↔ tok t.2.val b j < ac) → ∀ x, (∀ j, (x j).1 < 2 ^ 32) → Go k d t cw N 2123 m (keepX k ac t b n x) (K x)) :
    Go k d t cw (N + 400) 1419 m (keepB k ac t b) (ticks k ac t.1.val t.2.val it b K) := by
  have ht := h.tid t
  have hN := h.host.count_lt (ac := ac)
  have hac := hac.out
  have hp : Arr.packed.addr k ≠ 0 := fun e => by have := h.host.given _ e; simp at this
  have lp : Arr.packed.len k = tokens k := rfl
  have ap := h.addr_le hp
  have h0 : tok t.2.val b 0 < ac := lt_of_le_of_lt (by unfold tok; omega) hb
  have h1 : tok t.2.val b 1 < ac := lt_of_le_of_lt (by unfold tok; omega) hb
  have h2 : tok t.2.val b 2 < ac := lt_of_le_of_lt (by unfold tok; omega) hb
  have h3 : tok t.2.val b 3 < ac := lt_of_le_of_lt (by unfold tok; omega) hb
  have h4 : tok t.2.val b 4 < ac := lt_of_le_of_lt (by unfold tok; omega) hb
  have h5 : tok t.2.val b 5 < ac := lt_of_le_of_lt (by unfold tok; omega) hb
  have h6 : tok t.2.val b 6 < ac := lt_of_le_of_lt (by unfold tok; omega) hb
  have h7 : tok t.2.val b 7 < ac := lt_of_le_of_lt (by unfold tok; omega) hb
  have h0' : 1024 * b + t.2.val < ac := lt_of_le_of_lt (by unfold tok; omega) h0
  go
  go to 1024 * b + t.2.val by
    rw [a_add]; omega
  refine Go.bra (q := 1545) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
  · rw [ind_ne] at hq; exact (hq trivial).elim
  go to 4 * (1024 * b + t.2.val) by
    exact a_wides (by omega)
  go to Arr.packed.addr k + 4 * (1024 * b + t.2.val) by
    exact a_add4 (by omega)
  unfold ticks
  refine Go.then (n := N + 340) (q := 1439) (b' := fun x0 => (805, Arr.packed.addr k + 4 * (1024 * b + t.2.val)) :: pair 0 x0 ++ keepB k ac t b) (fun cont => ?_) fun x0 lt0 => ?_
  · token h0 with cont
  refine Go.then (n := N + 300) (q := 1454) (b' := fun x1 => (805, Arr.packed.addr k + 4 * (1024 * b + t.2.val)) :: pair 1 x1 ++ pair 0 x0 ++ keepB k ac t b) (fun cont => ?_) fun x1 lt1 => ?_
  · token h1 with cont
  refine Go.then (n := N + 260) (q := 1469) (b' := fun x2 => (805, Arr.packed.addr k + 4 * (1024 * b + t.2.val)) :: pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k ac t b) (fun cont => ?_) fun x2 lt2 => ?_
  · token h2 with cont
  refine Go.then (n := N + 220) (q := 1484) (b' := fun x3 => (805, Arr.packed.addr k + 4 * (1024 * b + t.2.val)) :: pair 3 x3 ++ pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k ac t b) (fun cont => ?_) fun x3 lt3 => ?_
  · token h3 with cont
  refine Go.then (n := N + 180) (q := 1499) (b' := fun x4 => (805, Arr.packed.addr k + 4 * (1024 * b + t.2.val)) :: pair 4 x4 ++ pair 3 x3 ++ pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k ac t b) (fun cont => ?_) fun x4 lt4 => ?_
  · token h4 with cont
  refine Go.then (n := N + 140) (q := 1514) (b' := fun x5 => (805, Arr.packed.addr k + 4 * (1024 * b + t.2.val)) :: pair 5 x5 ++ pair 4 x4 ++ pair 3 x3 ++ pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k ac t b) (fun cont => ?_) fun x5 lt5 => ?_
  · token h5 with cont
  refine Go.then (n := N + 100) (q := 1529) (b' := fun x6 => (805, Arr.packed.addr k + 4 * (1024 * b + t.2.val)) :: pair 6 x6 ++ pair 5 x5 ++ pair 4 x4 ++ pair 3 x3 ++ pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k ac t b) (fun cont => ?_) fun x6 lt6 => ?_
  · token h6 with cont
  refine Go.then (n := N + 60) (q := 2123) (b' := fun x7 => (805, Arr.packed.addr k + 4 * (1024 * b + t.2.val)) :: pair 7 x7 ++ pair 6 x6 ++ pair 5 x5 ++ pair 4 x4 ++ pair 3 x3 ++ pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k ac t b) (fun cont => ?_) fun x7 lt7 => ?_
  · token h7 with cont
  exact (next 8 le_rfl (by unfold tok at *; omega) ![x0, x1, x2, x3, x4, x5, x6, x7] (small8 lt0 lt1 lt2 lt3 lt4 lt5 lt6 lt7)).close (by omega) (by stay)

set_option maxHeartbeats 4000000 in
/-- The second half of a block that is not full. -/
theorem ticks4 (h : Setup k d) {it b m N : Nat} {K : Eight → Tree} {x0 x1 x2 x3 : Nat × Nat} (lt0 : x0.1 < 2 ^ 32) (lt1 : x1.1 < 2 ^ 32) (lt2 : x2.1 < 2 ^ 32) (lt3 : x3.1 < 2 ^ 32) (h3 : tok t.2.val b 3 < ac)
    (next : ∀ n ≤ 8, (∀ j < 8, j < n ↔ tok t.2.val b j < ac) → ∀ x, (∀ j, (x j).1 < 2 ^ 32) → Go k d t cw N 2123 m (keepX k ac t b n x) (K x)) :
    Go k d t cw (N + 200) 1859 m ((745, Arr.packed.addr k + 4 * (1024 * b + t.2.val)) :: pair 3 x3 ++ pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k ac t b) (tick k ac t.1.val t.2.val it b 4 fun x4 => tick k ac t.1.val t.2.val it b 5 fun x5 => tick k ac t.1.val t.2.val it b 6 fun x6 => tick k ac t.1.val t.2.val it b 7 fun x7 => K ![x0, x1, x2, x3, x4, x5, x6, x7]) := by
  have ht := h.tid t
  have hN := h.host.count_lt (ac := ac)
  have hac := hac.out
  have hp : Arr.packed.addr k ≠ 0 := fun e => by have := h.host.given _ e; simp at this
  have lp : Arr.packed.len k = tokens k := rfl
  have ap := h.addr_le hp
  have h3' : 1024 * b + t.2.val + 384 < ac := by unfold tok at h3; omega
  go to 1024 * b + 1024 by
    rw [a_add]; omega
  go
  refine Go.bra (q := 1982) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
  · go
    refine Go.bra (q := 2052) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq trivial).elim
    go
    refine Go.bra (q := 2123) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
      rw [tick_skip (j := 4) (by unfold tok; omega), tick_skip (j := 5) (by unfold tok; omega), tick_skip (j := 6) (by unfold tok; omega), tick_skip (j := 7) (by unfold tok; omega)]
      exact (next 4 (by omega) (by unfold tok; omega) ![x0, x1, x2, x3, (0, 0), (0, 0), (0, 0), (0, 0)] (small8 lt0 lt1 lt2 lt3 (by decide) (by decide) (by decide) (by decide))).close (by omega) (by stay)
    rw [ind_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
    have h4 : tok t.2.val b 4 < ac := by unfold tok; omega
    refine Go.then (n := N + 140) (q := 2069) (b' := fun x4 => (745, Arr.packed.addr k + 4 * (1024 * b + t.2.val)) :: pair 4 x4 ++ pair 3 x3 ++ pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k ac t b) (fun cont => ?_) fun x4 lt4 => ?_
    · token h4 with cont
    go to 1024 * b + t.2.val + 640 by
      rw [a_add]; omega
    go
    refine Go.bra (q := 2123) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
      rw [tick_skip (j := 5) (by unfold tok; omega), tick_skip (j := 6) (by unfold tok; omega), tick_skip (j := 7) (by unfold tok; omega)]
      exact (next 5 (by omega) (by unfold tok; omega) ![x0, x1, x2, x3, x4, (0, 0), (0, 0), (0, 0)] (small8 lt0 lt1 lt2 lt3 lt4 (by decide) (by decide) (by decide))).close (by omega) (by stay)
    rw [ind_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
    have h5 : tok t.2.val b 5 < ac := by unfold tok; omega
    refine Go.then (n := N + 100) (q := 2087) (b' := fun x5 => (745, Arr.packed.addr k + 4 * (1024 * b + t.2.val)) :: pair 5 x5 ++ pair 4 x4 ++ pair 3 x3 ++ pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k ac t b) (fun cont => ?_) fun x5 lt5 => ?_
    · token h5 with cont
    go to 1024 * b + t.2.val + 768 by
      rw [a_add]; omega
    go
    refine Go.bra (q := 2123) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
      rw [tick_skip (j := 6) (by unfold tok; omega), tick_skip (j := 7) (by unfold tok; omega)]
      exact (next 6 (by omega) (by unfold tok; omega) ![x0, x1, x2, x3, x4, x5, (0, 0), (0, 0)] (small8 lt0 lt1 lt2 lt3 lt4 lt5 (by decide) (by decide))).close (by omega) (by stay)
    rw [ind_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
    have h6 : tok t.2.val b 6 < ac := by unfold tok; omega
    refine Go.then (n := N + 60) (q := 2105) (b' := fun x6 => (745, Arr.packed.addr k + 4 * (1024 * b + t.2.val)) :: pair 6 x6 ++ pair 5 x5 ++ pair 4 x4 ++ pair 3 x3 ++ pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k ac t b) (fun cont => ?_) fun x6 lt6 => ?_
    · token h6 with cont
    go to 1024 * b + t.2.val + 896 by
      rw [a_add]; omega
    go
    refine Go.bra (q := 2123) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
      rw [tick_skip (j := 7) (by unfold tok; omega)]
      exact (next 7 (by omega) (by unfold tok; omega) ![x0, x1, x2, x3, x4, x5, x6, (0, 0)] (small8 lt0 lt1 lt2 lt3 lt4 lt5 lt6 (by decide))).close (by omega) (by stay)
    rw [ind_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
    have h7 : tok t.2.val b 7 < ac := by unfold tok; omega
    refine Go.then (n := N + 20) (q := 2123) (b' := fun x7 => (745, Arr.packed.addr k + 4 * (1024 * b + t.2.val)) :: pair 7 x7 ++ pair 6 x6 ++ pair 5 x5 ++ pair 4 x4 ++ pair 3 x3 ++ pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k ac t b) (fun cont => ?_) fun x7 lt7 => ?_
    · token h7 with cont
    exact (next 8 le_rfl (by unfold tok at *; omega) ![x0, x1, x2, x3, x4, x5, x6, x7] (small8 lt0 lt1 lt2 lt3 lt4 lt5 lt6 lt7)).close (by omega) (by stay)
  · rw [ind_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
    have h4 : tok t.2.val b 4 < ac := by unfold tok; omega
    have h5 : tok t.2.val b 5 < ac := by unfold tok; omega
    have h6 : tok t.2.val b 6 < ac := by unfold tok; omega
    have h7 : tok t.2.val b 7 < ac := by unfold tok; omega
    go
    refine Go.bra (q := 1921) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq trivial).elim
    refine Go.then (n := N + 140) (q := 1936) (b' := fun x4 => (745, Arr.packed.addr k + 4 * (1024 * b + t.2.val)) :: pair 4 x4 ++ pair 3 x3 ++ pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k ac t b) (fun cont => ?_) fun x4 lt4 => ?_
    · token h4 with cont
    refine Go.then (n := N + 100) (q := 1951) (b' := fun x5 => (745, Arr.packed.addr k + 4 * (1024 * b + t.2.val)) :: pair 5 x5 ++ pair 4 x4 ++ pair 3 x3 ++ pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k ac t b) (fun cont => ?_) fun x5 lt5 => ?_
    · token h5 with cont
    refine Go.then (n := N + 60) (q := 1966) (b' := fun x6 => (745, Arr.packed.addr k + 4 * (1024 * b + t.2.val)) :: pair 6 x6 ++ pair 5 x5 ++ pair 4 x4 ++ pair 3 x3 ++ pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k ac t b) (fun cont => ?_) fun x6 lt6 => ?_
    · token h6 with cont
    refine Go.then (n := N + 20) (q := 2123) (b' := fun x7 => (745, Arr.packed.addr k + 4 * (1024 * b + t.2.val)) :: pair 7 x7 ++ pair 6 x6 ++ pair 5 x5 ++ pair 4 x4 ++ pair 3 x3 ++ pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k ac t b) (fun cont => ?_) fun x7 lt7 => ?_
    · token h7 with cont
    exact (next 8 le_rfl (by unfold tok at *; omega) ![x0, x1, x2, x3, x4, x5, x6, x7] (small8 lt0 lt1 lt2 lt3 lt4 lt5 lt6 lt7)).close (by omega) (by stay)

set_option maxHeartbeats 4000000 in
/-- The last block, which need not be full. -/
theorem ticksLast (h : Setup k d) {it b m N : Nat} {K : Eight → Tree} (hb : b < 2 ^ 21)
    (next : ∀ n ≤ 8, (∀ j < 8, j < n ↔ tok t.2.val b j < ac) → ∀ x, (∀ j, (x j).1 < 2 ^ 32) → Go k d t cw N 2123 m (keepX k ac t b n x) (K x)) :
    Go k d t cw (N + 500) 1348 m (keepB k ac t b) (ticks k ac t.1.val t.2.val it b K) := by
  have ht := h.tid t
  have hN := h.host.count_lt (ac := ac)
  have hac := hac.out
  have hp : Arr.packed.addr k ≠ 0 := fun e => by have := h.host.given _ e; simp at this
  have lp : Arr.packed.len k = tokens k := rfl
  have ap := h.addr_le hp
  go to 1024 * b + t.2.val by
    rw [a_add]; omega
  go
  go to 4 * (1024 * b + t.2.val) by
    exact a_wides (by omega)
  by_cases hk : ac ≤ 1024 * b + t.2.val
  · go 4
    refine Go.bra (q := 1661) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq, Nat.not_lt, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq; omega
    go
    refine Go.bra (q := 1792) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact (hq trivial).elim
    go
    refine Go.bra (q := 2123) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq; omega
    unfold ticks
    rw [tick_skip (j := 0) (by unfold tok; omega), tick_skip (j := 1) (by unfold tok; omega), tick_skip (j := 2) (by unfold tok; omega), tick_skip (j := 3) (by unfold tok; omega), tick_skip (j := 4) (by unfold tok; omega), tick_skip (j := 5) (by unfold tok; omega), tick_skip (j := 6) (by unfold tok; omega), tick_skip (j := 7) (by unfold tok; omega)]
    exact (next 0 (by omega) (by unfold tok; omega) ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] (small8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).close (by omega) (by stay)
  go to Arr.packed.addr k + 4 * (1024 * b + t.2.val) by
    exact a_add4 (by omega)
  go 3
  unfold ticks
  refine Go.bra (q := 1661) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
  · go
    refine Go.bra (q := 1792) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact (hq trivial).elim
    go
    refine Go.bra (q := 2123) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
      rw [tick_skip (j := 0) (by unfold tok; omega), tick_skip (j := 1) (by unfold tok; omega), tick_skip (j := 2) (by unfold tok; omega), tick_skip (j := 3) (by unfold tok; omega), tick_skip (j := 4) (by unfold tok; omega), tick_skip (j := 5) (by unfold tok; omega), tick_skip (j := 6) (by unfold tok; omega), tick_skip (j := 7) (by unfold tok; omega)]
      exact (next 0 (by omega) (by unfold tok; omega) ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] (small8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).close (by omega) (by stay)
    rw [ind_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
    have h0 : tok t.2.val b 0 < ac := by unfold tok; omega
    refine Go.then (n := N + 430) (q := 1680) (b' := fun x0 => (745, Arr.packed.addr k + 4 * (1024 * b + t.2.val)) :: pair 0 x0 ++ keepB k ac t b) (fun cont => ?_) fun x0 lt0 => ?_
    · token h0 with cont
    go to 1024 * b + t.2.val + 128 by
      rw [a_add]; omega
    go
    refine Go.bra (q := 2123) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
      rw [tick_skip (j := 1) (by unfold tok; omega), tick_skip (j := 2) (by unfold tok; omega), tick_skip (j := 3) (by unfold tok; omega), tick_skip (j := 4) (by unfold tok; omega), tick_skip (j := 5) (by unfold tok; omega), tick_skip (j := 6) (by unfold tok; omega), tick_skip (j := 7) (by unfold tok; omega)]
      exact (next 1 (by omega) (by unfold tok; omega) ![x0, (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] (small8 lt0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).close (by omega) (by stay)
    rw [ind_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
    have h1 : tok t.2.val b 1 < ac := by unfold tok; omega
    refine Go.then (n := N + 390) (q := 1698) (b' := fun x1 => (745, Arr.packed.addr k + 4 * (1024 * b + t.2.val)) :: pair 1 x1 ++ pair 0 x0 ++ keepB k ac t b) (fun cont => ?_) fun x1 lt1 => ?_
    · token h1 with cont
    go to 1024 * b + t.2.val + 256 by
      rw [a_add]; omega
    go
    refine Go.bra (q := 2123) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
      rw [tick_skip (j := 2) (by unfold tok; omega), tick_skip (j := 3) (by unfold tok; omega), tick_skip (j := 4) (by unfold tok; omega), tick_skip (j := 5) (by unfold tok; omega), tick_skip (j := 6) (by unfold tok; omega), tick_skip (j := 7) (by unfold tok; omega)]
      exact (next 2 (by omega) (by unfold tok; omega) ![x0, x1, (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] (small8 lt0 lt1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).close (by omega) (by stay)
    rw [ind_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
    have h2 : tok t.2.val b 2 < ac := by unfold tok; omega
    refine Go.then (n := N + 350) (q := 1716) (b' := fun x2 => (745, Arr.packed.addr k + 4 * (1024 * b + t.2.val)) :: pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k ac t b) (fun cont => ?_) fun x2 lt2 => ?_
    · token h2 with cont
    go to 1024 * b + t.2.val + 384 by
      rw [a_add]; omega
    go
    refine Go.bra (q := 2123) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
      rw [tick_skip (j := 3) (by unfold tok; omega), tick_skip (j := 4) (by unfold tok; omega), tick_skip (j := 5) (by unfold tok; omega), tick_skip (j := 6) (by unfold tok; omega), tick_skip (j := 7) (by unfold tok; omega)]
      exact (next 3 (by omega) (by unfold tok; omega) ![x0, x1, x2, (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] (small8 lt0 lt1 lt2 (by decide) (by decide) (by decide) (by decide) (by decide))).close (by omega) (by stay)
    rw [ind_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
    have h3 : tok t.2.val b 3 < ac := by unfold tok; omega
    refine Go.then (n := N + 310) (q := 1859) (b' := fun x3 => (745, Arr.packed.addr k + 4 * (1024 * b + t.2.val)) :: pair 3 x3 ++ pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k ac t b) (fun cont => ?_) fun x3 lt3 => ?_
    · token h3 with cont
    exact (ticks4 h lt0 lt1 lt2 lt3 h3 next).close (by omega) (by stay)
  · rw [ind_eq, Nat.not_lt, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
    have h0 : tok t.2.val b 0 < ac := by unfold tok; omega
    have h1 : tok t.2.val b 1 < ac := by unfold tok; omega
    have h2 : tok t.2.val b 2 < ac := by unfold tok; omega
    have h3 : tok t.2.val b 3 < ac := by unfold tok; omega
    go
    refine Go.bra (q := 1735) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact (hq trivial).elim
    refine Go.then (n := N + 430) (q := 1373) (b' := fun x0 => (745, Arr.packed.addr k + 4 * (1024 * b + t.2.val)) :: pair 0 x0 ++ keepB k ac t b) (fun cont => ?_) fun x0 lt0 => ?_
    · token h0 with cont
    refine Go.then (n := N + 390) (q := 1388) (b' := fun x1 => (745, Arr.packed.addr k + 4 * (1024 * b + t.2.val)) :: pair 1 x1 ++ pair 0 x0 ++ keepB k ac t b) (fun cont => ?_) fun x1 lt1 => ?_
    · token h1 with cont
    refine Go.then (n := N + 350) (q := 1403) (b' := fun x2 => (745, Arr.packed.addr k + 4 * (1024 * b + t.2.val)) :: pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k ac t b) (fun cont => ?_) fun x2 lt2 => ?_
    · token h2 with cont
    refine Go.then (n := N + 310) (q := 1859) (b' := fun x3 => (745, Arr.packed.addr k + 4 * (1024 * b + t.2.val)) :: pair 3 x3 ++ pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k ac t b) (fun cont => ?_) fun x3 lt3 => ?_
    · token h3 with cont
    exact (ticks4 h lt0 lt1 lt2 lt3 h3 next).close (by omega) (by stay)

end Lachesis.Llama4RoutingNext
