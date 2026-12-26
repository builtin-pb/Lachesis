import Kernels.Llama4Routing.Walk5

/-! # The experts of a block's tokens -/

namespace Lachesis.Llama4Routing
open Front Flow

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

attribute [local irreducible] par bits toInt tokens experts log tile start locals places tilesMost blocks flag up ident

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

/-- The registers that the loop over the blocks keeps. -/
def keepL (k : KLaunch) (t : Thread k) : Regs :=
  [(5, 262144), (6, t.2.val), (13, tokens k), (15, blocks k), (28, places k), (30, experts k), (95, 1024 + 4 * t.2.val),
    (298, 1536 + 4 * t.2.val), (300, start k), (302, locals k), (303, blocks k - 1), (304, 0), (306, Arr.packed.addr k),
    (307, start k), (311, 0), (316, (Arr.counts.addr k + 4 * (experts k + t.2.val)) % 2 ^ 64), (317, 1),
    (318, Arr.placeOf.addr k), (319, Arr.placeOf.addr k), (320, Arr.indexAt.addr k), (321, Arr.indexAt.addr k),
    (322, Arr.tokenAt.addr k), (323, Arr.tokenAt.addr k), (324, k.grid.1)]

/-- With block `b` at hand. -/
def keepB (k : KLaunch) (t : Thread k) (b : Nat) : Regs := (102, b) :: (328, 1024 * b + t.2.val + 896) :: (326, 1024 * b + 512) :: keepL k t

/-- Where the eight unrolled steps leave the expert and rank of each token. -/
def expertRegs : List Nat := [343, 356, 369, 382, 444, 457, 470, 483]
def rankRegs : List Nat := [350, 363, 376, 389, 451, 464, 477, 490]
def pair (j : Fin 8) (x : Nat × Nat) : Regs := [(expertRegs.getD j.val 0, x.1), (rankRegs.getD j.val 0, x.2)]

/-- The first `n` tokens' experts and ranks. -/
def pairs (n : Nat) (x : Eight) : Regs := (List.finRange 8).flatMap fun j => if j.val < n then pair j (x j) else []

def keepX (k : KLaunch) (t : Thread k) (b n : Nat) (x : Eight) : Regs := keepB k t b ++ pairs n x

theorem tick_skip {c u it b j : Nat} {K} (h : tokens k ≤ tok u b j) : tick k c u it b j K = K (0, 0) := by rw [tick, ite_eq_right (by omega)]

theorem Go.then {n n' pc q m : Nat} {b : Regs} {b' : Nat × Nat → Regs} {it bl j : Nat} {K : Nat × Nat → Tree} (h : (∀ x, x.1 < 2 ^ 32 → Go k d t n q m (b' x) (K x)) → Go k d t n' pc m b (tick k t.1.val t.2.val it bl j K)) (h' : ∀ x, x.1 < 2 ^ 32 → Go k d t n q m (b' x) (K x)) : Go k d t n' pc m b (tick k t.1.val t.2.val it bl j K) := h h'

theorem Go.no {n pc m : Nat} {b : Regs} {T F : Tree} {p : Prop} {i : Decidable p} (hp : ¬p) (h : Go k d t n pc m b F) : Go k d t n pc m b (@ite _ p i T F) := by rwa [ite_eq_right hp]
theorem Go.yes {n pc m : Nat} {b : Regs} {T F : Tree} {p : Prop} {i : Decidable p} (hp : p) (h : Go k d t n pc m b T) : Go k d t n pc m b (@ite _ p i T F) := by rwa [ite_eq_left hp]

theorem small8 {x0 x1 x2 x3 x4 x5 x6 x7 : Nat × Nat} (h0 : x0.1 < 2 ^ 32) (h1 : x1.1 < 2 ^ 32) (h2 : x2.1 < 2 ^ 32) (h3 : x3.1 < 2 ^ 32) (h4 : x4.1 < 2 ^ 32) (h5 : x5.1 < 2 ^ 32) (h6 : x6.1 < 2 ^ 32)
    (h7 : x7.1 < 2 ^ 32) : ∀ j : Fin 8, ((![x0, x1, x2, x3, x4, x5, x6, x7] : Eight) j).1 < 2 ^ 32 := by
  intro j; fin_cases j <;> assumption

/-- One token's load, test and tick. -/
syntax "token" term "with" term : tactic
macro_rules
  | `(tactic| token $ht with $cont) => `(tactic| (
      rw [tick, ite_eq_left $ht]
      refine Go.ld ‹Setup _ _› rfl rfl rfl (Setup.halfAt ‹Setup _ _› _ $ht fun _ => ofInt_add (by unfold tok; omega) (by omega)) fun v => ?_
      simp only [List.headD_cons]
      go to ident v by
        exact ident_eq v
      have he := ident_lt v
      go 8
      refine Go.bra (Setup.text ‹Setup _ _› _) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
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
        refine Go.atom ‹Setup _ _› rfl rfl rfl rfl (Setup.shAt ‹Setup _ _› _ (v := countVar) (by simp) (i := ident v) (by change _ < 512; omega) (ofInt_add (b := 1536 + 4 * ident v) (by omega) (by omega))) rfl fun r => ?_
        simp only [List.headD_cons]
        first
          | exact ($cont (ident v, r) he).close (by omega) (by stay)
          | (refine Go.jump (Setup.text ‹Setup _ _› _) rfl rfl ?_
             exact ($cont (ident v, r) he).close (by omega) (by stay))))

set_option maxHeartbeats 4000000 in
/-- A block that is full: eight tokens straight. -/
theorem ticks8 (h : Setup k d) {it b m N : Nat} {K : Eight → Tree} (hb : tok t.2.val b 7 < tokens k)
    (next : ∀ n ≤ 8, (∀ j < 8, j < n ↔ tok t.2.val b j < tokens k) → ∀ x, (∀ j, (x j).1 < 2 ^ 32) → Go k d t N 1259 m (keepX k t b n x) (K x)) :
    Go k d t (N + 400) 554 m (keepB k t b) (ticks k t.1.val t.2.val it b K) := by
  have ht := h.tid t
  have hN := h.host.tokens_lt
  have hp : Arr.packed.addr k ≠ 0 := fun e => by have := h.host.given _ e; simp at this
  have lp : Arr.packed.len k = tokens k := rfl
  have ap := h.addr_le hp
  have h0 : tok t.2.val b 0 < tokens k := lt_of_le_of_lt (by unfold tok; omega) hb
  have h1 : tok t.2.val b 1 < tokens k := lt_of_le_of_lt (by unfold tok; omega) hb
  have h2 : tok t.2.val b 2 < tokens k := lt_of_le_of_lt (by unfold tok; omega) hb
  have h3 : tok t.2.val b 3 < tokens k := lt_of_le_of_lt (by unfold tok; omega) hb
  have h4 : tok t.2.val b 4 < tokens k := lt_of_le_of_lt (by unfold tok; omega) hb
  have h5 : tok t.2.val b 5 < tokens k := lt_of_le_of_lt (by unfold tok; omega) hb
  have h6 : tok t.2.val b 6 < tokens k := lt_of_le_of_lt (by unfold tok; omega) hb
  have h7 : tok t.2.val b 7 < tokens k := lt_of_le_of_lt (by unfold tok; omega) hb
  have h0' : 1024 * b + t.2.val < tokens k := lt_of_le_of_lt (by unfold tok; omega) h0
  go
  go to 1024 * b + t.2.val by
    rw [a_add]; omega
  refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
  · rw [ind_ne] at hq; exact (hq trivial).elim
  go to 4 * (1024 * b + t.2.val) by
    exact a_wides (by omega)
  go to Arr.packed.addr k + 4 * (1024 * b + t.2.val) by
    exact a_add4 (by omega)
  go to Arr.packed.addr k + 4 * (1024 * b + t.2.val) + 2 by
    rw [a_add]; omega
  unfold ticks
  refine Go.then (n := N + 340) (q := 575) (b' := fun x0 => (398, Arr.packed.addr k + 4 * (1024 * b + t.2.val) + 2) :: pair 0 x0 ++ keepB k t b) (fun cont => ?_) fun x0 lt0 => ?_
  · token h0 with cont
  refine Go.then (n := N + 300) (q := 590) (b' := fun x1 => (398, Arr.packed.addr k + 4 * (1024 * b + t.2.val) + 2) :: pair 1 x1 ++ pair 0 x0 ++ keepB k t b) (fun cont => ?_) fun x1 lt1 => ?_
  · token h1 with cont
  refine Go.then (n := N + 260) (q := 605) (b' := fun x2 => (398, Arr.packed.addr k + 4 * (1024 * b + t.2.val) + 2) :: pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k t b) (fun cont => ?_) fun x2 lt2 => ?_
  · token h2 with cont
  refine Go.then (n := N + 220) (q := 620) (b' := fun x3 => (398, Arr.packed.addr k + 4 * (1024 * b + t.2.val) + 2) :: pair 3 x3 ++ pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k t b) (fun cont => ?_) fun x3 lt3 => ?_
  · token h3 with cont
  refine Go.then (n := N + 180) (q := 635) (b' := fun x4 => (398, Arr.packed.addr k + 4 * (1024 * b + t.2.val) + 2) :: pair 4 x4 ++ pair 3 x3 ++ pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k t b) (fun cont => ?_) fun x4 lt4 => ?_
  · token h4 with cont
  refine Go.then (n := N + 140) (q := 650) (b' := fun x5 => (398, Arr.packed.addr k + 4 * (1024 * b + t.2.val) + 2) :: pair 5 x5 ++ pair 4 x4 ++ pair 3 x3 ++ pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k t b) (fun cont => ?_) fun x5 lt5 => ?_
  · token h5 with cont
  refine Go.then (n := N + 100) (q := 665) (b' := fun x6 => (398, Arr.packed.addr k + 4 * (1024 * b + t.2.val) + 2) :: pair 6 x6 ++ pair 5 x5 ++ pair 4 x4 ++ pair 3 x3 ++ pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k t b) (fun cont => ?_) fun x6 lt6 => ?_
  · token h6 with cont
  refine Go.then (n := N + 60) (q := 1259) (b' := fun x7 => (398, Arr.packed.addr k + 4 * (1024 * b + t.2.val) + 2) :: pair 7 x7 ++ pair 6 x6 ++ pair 5 x5 ++ pair 4 x4 ++ pair 3 x3 ++ pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k t b) (fun cont => ?_) fun x7 lt7 => ?_
  · token h7 with cont
  exact (next 8 le_rfl (by unfold tok at *; omega) ![x0, x1, x2, x3, x4, x5, x6, x7] (small8 lt0 lt1 lt2 lt3 lt4 lt5 lt6 lt7)).close (by omega) (by stay)

set_option maxHeartbeats 4000000 in
/-- The second half of a block that is not full. -/
theorem ticks4 (h : Setup k d) {it b m N : Nat} {K : Eight → Tree} {x0 x1 x2 x3 : Nat × Nat} (lt0 : x0.1 < 2 ^ 32) (lt1 : x1.1 < 2 ^ 32) (lt2 : x2.1 < 2 ^ 32) (lt3 : x3.1 < 2 ^ 32) (h3 : tok t.2.val b 3 < tokens k)
    (next : ∀ n ≤ 8, (∀ j < 8, j < n ↔ tok t.2.val b j < tokens k) → ∀ x, (∀ j, (x j).1 < 2 ^ 32) → Go k d t N 1259 m (keepX k t b n x) (K x)) :
    Go k d t (N + 200) 995 m ((337, Arr.packed.addr k + 4 * (1024 * b + t.2.val) + 2) :: pair 3 x3 ++ pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k t b) (tick k t.1.val t.2.val it b 4 fun x4 => tick k t.1.val t.2.val it b 5 fun x5 => tick k t.1.val t.2.val it b 6 fun x6 => tick k t.1.val t.2.val it b 7 fun x7 => K ![x0, x1, x2, x3, x4, x5, x6, x7]) := by
  have ht := h.tid t
  have hN := h.host.tokens_lt
  have hp : Arr.packed.addr k ≠ 0 := fun e => by have := h.host.given _ e; simp at this
  have lp : Arr.packed.len k = tokens k := rfl
  have ap := h.addr_le hp
  have h3' : 1024 * b + t.2.val + 384 < tokens k := by unfold tok at h3; omega
  go to 1024 * b + 1024 by
    rw [a_add]; omega
  go
  refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
  · go
    refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq trivial).elim
    go to 1024 * b + t.2.val + 512 by
      rw [a_add]; omega
    go
    refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
      rw [tick_skip (j := 4) (by unfold tok; omega), tick_skip (j := 5) (by unfold tok; omega), tick_skip (j := 6) (by unfold tok; omega), tick_skip (j := 7) (by unfold tok; omega)]
      exact (next 4 (by omega) (by unfold tok; omega) ![x0, x1, x2, x3, (0, 0), (0, 0), (0, 0), (0, 0)] (small8 lt0 lt1 lt2 lt3 (by decide) (by decide) (by decide) (by decide))).close (by omega) (by stay)
    rw [ind_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
    have h4 : tok t.2.val b 4 < tokens k := by unfold tok; omega
    refine Go.then (n := N + 140) (q := 1206) (b' := fun x4 => (337, Arr.packed.addr k + 4 * (1024 * b + t.2.val) + 2) :: pair 4 x4 ++ pair 3 x3 ++ pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k t b) (fun cont => ?_) fun x4 lt4 => ?_
    · token h4 with cont
    go to 1024 * b + t.2.val + 640 by
      rw [a_add]; omega
    go
    refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
      rw [tick_skip (j := 5) (by unfold tok; omega), tick_skip (j := 6) (by unfold tok; omega), tick_skip (j := 7) (by unfold tok; omega)]
      exact (next 5 (by omega) (by unfold tok; omega) ![x0, x1, x2, x3, x4, (0, 0), (0, 0), (0, 0)] (small8 lt0 lt1 lt2 lt3 lt4 (by decide) (by decide) (by decide))).close (by omega) (by stay)
    rw [ind_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
    have h5 : tok t.2.val b 5 < tokens k := by unfold tok; omega
    refine Go.then (n := N + 100) (q := 1224) (b' := fun x5 => (337, Arr.packed.addr k + 4 * (1024 * b + t.2.val) + 2) :: pair 5 x5 ++ pair 4 x4 ++ pair 3 x3 ++ pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k t b) (fun cont => ?_) fun x5 lt5 => ?_
    · token h5 with cont
    go to 1024 * b + t.2.val + 768 by
      rw [a_add]; omega
    go
    refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
      rw [tick_skip (j := 6) (by unfold tok; omega), tick_skip (j := 7) (by unfold tok; omega)]
      exact (next 6 (by omega) (by unfold tok; omega) ![x0, x1, x2, x3, x4, x5, (0, 0), (0, 0)] (small8 lt0 lt1 lt2 lt3 lt4 lt5 (by decide) (by decide))).close (by omega) (by stay)
    rw [ind_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
    have h6 : tok t.2.val b 6 < tokens k := by unfold tok; omega
    refine Go.then (n := N + 60) (q := 1242) (b' := fun x6 => (337, Arr.packed.addr k + 4 * (1024 * b + t.2.val) + 2) :: pair 6 x6 ++ pair 5 x5 ++ pair 4 x4 ++ pair 3 x3 ++ pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k t b) (fun cont => ?_) fun x6 lt6 => ?_
    · token h6 with cont
    go
    refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
      rw [tick_skip (j := 7) (by unfold tok; omega)]
      exact (next 7 (by omega) (by unfold tok; omega) ![x0, x1, x2, x3, x4, x5, x6, (0, 0)] (small8 lt0 lt1 lt2 lt3 lt4 lt5 lt6 (by decide))).close (by omega) (by stay)
    rw [ind_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
    have h7 : tok t.2.val b 7 < tokens k := by unfold tok; omega
    refine Go.then (n := N + 20) (q := 1259) (b' := fun x7 => (337, Arr.packed.addr k + 4 * (1024 * b + t.2.val) + 2) :: pair 7 x7 ++ pair 6 x6 ++ pair 5 x5 ++ pair 4 x4 ++ pair 3 x3 ++ pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k t b) (fun cont => ?_) fun x7 lt7 => ?_
    · token h7 with cont
    exact (next 8 le_rfl (by unfold tok at *; omega) ![x0, x1, x2, x3, x4, x5, x6, x7] (small8 lt0 lt1 lt2 lt3 lt4 lt5 lt6 lt7)).close (by omega) (by stay)
  · rw [ind_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
    have h4 : tok t.2.val b 4 < tokens k := by unfold tok; omega
    have h5 : tok t.2.val b 5 < tokens k := by unfold tok; omega
    have h6 : tok t.2.val b 6 < tokens k := by unfold tok; omega
    have h7 : tok t.2.val b 7 < tokens k := by unfold tok; omega
    go
    refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq trivial).elim
    refine Go.then (n := N + 140) (q := 1072) (b' := fun x4 => (337, Arr.packed.addr k + 4 * (1024 * b + t.2.val) + 2) :: pair 4 x4 ++ pair 3 x3 ++ pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k t b) (fun cont => ?_) fun x4 lt4 => ?_
    · token h4 with cont
    refine Go.then (n := N + 100) (q := 1087) (b' := fun x5 => (337, Arr.packed.addr k + 4 * (1024 * b + t.2.val) + 2) :: pair 5 x5 ++ pair 4 x4 ++ pair 3 x3 ++ pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k t b) (fun cont => ?_) fun x5 lt5 => ?_
    · token h5 with cont
    refine Go.then (n := N + 60) (q := 1102) (b' := fun x6 => (337, Arr.packed.addr k + 4 * (1024 * b + t.2.val) + 2) :: pair 6 x6 ++ pair 5 x5 ++ pair 4 x4 ++ pair 3 x3 ++ pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k t b) (fun cont => ?_) fun x6 lt6 => ?_
    · token h6 with cont
    refine Go.then (n := N + 20) (q := 1259) (b' := fun x7 => (337, Arr.packed.addr k + 4 * (1024 * b + t.2.val) + 2) :: pair 7 x7 ++ pair 6 x6 ++ pair 5 x5 ++ pair 4 x4 ++ pair 3 x3 ++ pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k t b) (fun cont => ?_) fun x7 lt7 => ?_
    · token h7 with cont
    exact (next 8 le_rfl (by unfold tok at *; omega) ![x0, x1, x2, x3, x4, x5, x6, x7] (small8 lt0 lt1 lt2 lt3 lt4 lt5 lt6 lt7)).close (by omega) (by stay)

set_option maxHeartbeats 4000000 in
/-- The last block, which need not be full. -/
theorem ticksLast (h : Setup k d) {it b m N : Nat} {K : Eight → Tree} (hb : b < 2 ^ 21)
    (next : ∀ n ≤ 8, (∀ j < 8, j < n ↔ tok t.2.val b j < tokens k) → ∀ x, (∀ j, (x j).1 < 2 ^ 32) → Go k d t N 1259 m (keepX k t b n x) (K x)) :
    Go k d t (N + 500) 482 m (keepB k t b) (ticks k t.1.val t.2.val it b K) := by
  have ht := h.tid t
  have hN := h.host.tokens_lt
  have hp : Arr.packed.addr k ≠ 0 := fun e => by have := h.host.given _ e; simp at this
  have lp : Arr.packed.len k = tokens k := rfl
  have ap := h.addr_le hp
  go to 1024 * b + t.2.val by
    rw [a_add]; omega
  go
  go to 4 * (1024 * b + t.2.val) by
    exact a_wides (by omega)
  by_cases hk : tokens k ≤ 1024 * b + t.2.val
  · go 5
    refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq, Nat.not_lt, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq; omega
    go
    refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact (hq trivial).elim
    go
    refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq; omega
    unfold ticks
    rw [tick_skip (j := 0) (by unfold tok; omega), tick_skip (j := 1) (by unfold tok; omega), tick_skip (j := 2) (by unfold tok; omega), tick_skip (j := 3) (by unfold tok; omega), tick_skip (j := 4) (by unfold tok; omega), tick_skip (j := 5) (by unfold tok; omega), tick_skip (j := 6) (by unfold tok; omega), tick_skip (j := 7) (by unfold tok; omega)]
    exact (next 0 (by omega) (by unfold tok; omega) ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] (small8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).close (by omega) (by stay)
  go to Arr.packed.addr k + 4 * (1024 * b + t.2.val) by
    exact a_add4 (by omega)
  go to Arr.packed.addr k + 4 * (1024 * b + t.2.val) + 2 by
    rw [a_add]; omega
  go 3
  unfold ticks
  refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
  · go
    refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact (hq trivial).elim
    go
    refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
      rw [tick_skip (j := 0) (by unfold tok; omega), tick_skip (j := 1) (by unfold tok; omega), tick_skip (j := 2) (by unfold tok; omega), tick_skip (j := 3) (by unfold tok; omega), tick_skip (j := 4) (by unfold tok; omega), tick_skip (j := 5) (by unfold tok; omega), tick_skip (j := 6) (by unfold tok; omega), tick_skip (j := 7) (by unfold tok; omega)]
      exact (next 0 (by omega) (by unfold tok; omega) ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] (small8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).close (by omega) (by stay)
    rw [ind_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
    have h0 : tok t.2.val b 0 < tokens k := by unfold tok; omega
    refine Go.then (n := N + 430) (q := 816) (b' := fun x0 => (337, Arr.packed.addr k + 4 * (1024 * b + t.2.val) + 2) :: pair 0 x0 ++ keepB k t b) (fun cont => ?_) fun x0 lt0 => ?_
    · token h0 with cont
    go to 1024 * b + t.2.val + 128 by
      rw [a_add]; omega
    go
    refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
      rw [tick_skip (j := 1) (by unfold tok; omega), tick_skip (j := 2) (by unfold tok; omega), tick_skip (j := 3) (by unfold tok; omega), tick_skip (j := 4) (by unfold tok; omega), tick_skip (j := 5) (by unfold tok; omega), tick_skip (j := 6) (by unfold tok; omega), tick_skip (j := 7) (by unfold tok; omega)]
      exact (next 1 (by omega) (by unfold tok; omega) ![x0, (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] (small8 lt0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).close (by omega) (by stay)
    rw [ind_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
    have h1 : tok t.2.val b 1 < tokens k := by unfold tok; omega
    refine Go.then (n := N + 390) (q := 834) (b' := fun x1 => (337, Arr.packed.addr k + 4 * (1024 * b + t.2.val) + 2) :: pair 1 x1 ++ pair 0 x0 ++ keepB k t b) (fun cont => ?_) fun x1 lt1 => ?_
    · token h1 with cont
    go to 1024 * b + t.2.val + 256 by
      rw [a_add]; omega
    go
    refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
      rw [tick_skip (j := 2) (by unfold tok; omega), tick_skip (j := 3) (by unfold tok; omega), tick_skip (j := 4) (by unfold tok; omega), tick_skip (j := 5) (by unfold tok; omega), tick_skip (j := 6) (by unfold tok; omega), tick_skip (j := 7) (by unfold tok; omega)]
      exact (next 2 (by omega) (by unfold tok; omega) ![x0, x1, (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] (small8 lt0 lt1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).close (by omega) (by stay)
    rw [ind_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
    have h2 : tok t.2.val b 2 < tokens k := by unfold tok; omega
    refine Go.then (n := N + 350) (q := 852) (b' := fun x2 => (337, Arr.packed.addr k + 4 * (1024 * b + t.2.val) + 2) :: pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k t b) (fun cont => ?_) fun x2 lt2 => ?_
    · token h2 with cont
    go to 1024 * b + t.2.val + 384 by
      rw [a_add]; omega
    go
    refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
      rw [tick_skip (j := 3) (by unfold tok; omega), tick_skip (j := 4) (by unfold tok; omega), tick_skip (j := 5) (by unfold tok; omega), tick_skip (j := 6) (by unfold tok; omega), tick_skip (j := 7) (by unfold tok; omega)]
      exact (next 3 (by omega) (by unfold tok; omega) ![x0, x1, x2, (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] (small8 lt0 lt1 lt2 (by decide) (by decide) (by decide) (by decide) (by decide))).close (by omega) (by stay)
    rw [ind_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
    have h3 : tok t.2.val b 3 < tokens k := by unfold tok; omega
    refine Go.then (n := N + 310) (q := 995) (b' := fun x3 => (337, Arr.packed.addr k + 4 * (1024 * b + t.2.val) + 2) :: pair 3 x3 ++ pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k t b) (fun cont => ?_) fun x3 lt3 => ?_
    · token h3 with cont
    exact (ticks4 h lt0 lt1 lt2 lt3 h3 next).close (by omega) (by stay)
  · rw [ind_eq, Nat.not_lt, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
    have h0 : tok t.2.val b 0 < tokens k := by unfold tok; omega
    have h1 : tok t.2.val b 1 < tokens k := by unfold tok; omega
    have h2 : tok t.2.val b 2 < tokens k := by unfold tok; omega
    have h3 : tok t.2.val b 3 < tokens k := by unfold tok; omega
    go
    refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact (hq trivial).elim
    refine Go.then (n := N + 430) (q := 508) (b' := fun x0 => (337, Arr.packed.addr k + 4 * (1024 * b + t.2.val) + 2) :: pair 0 x0 ++ keepB k t b) (fun cont => ?_) fun x0 lt0 => ?_
    · token h0 with cont
    refine Go.then (n := N + 390) (q := 523) (b' := fun x1 => (337, Arr.packed.addr k + 4 * (1024 * b + t.2.val) + 2) :: pair 1 x1 ++ pair 0 x0 ++ keepB k t b) (fun cont => ?_) fun x1 lt1 => ?_
    · token h1 with cont
    refine Go.then (n := N + 350) (q := 538) (b' := fun x2 => (337, Arr.packed.addr k + 4 * (1024 * b + t.2.val) + 2) :: pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k t b) (fun cont => ?_) fun x2 lt2 => ?_
    · token h2 with cont
    refine Go.then (n := N + 310) (q := 995) (b' := fun x3 => (337, Arr.packed.addr k + 4 * (1024 * b + t.2.val) + 2) :: pair 3 x3 ++ pair 2 x2 ++ pair 1 x1 ++ pair 0 x0 ++ keepB k t b) (fun cont => ?_) fun x3 lt3 => ?_
    · token h3 with cont
    exact (ticks4 h lt0 lt1 lt2 lt3 h3 next).close (by omega) (by stay)

end Lachesis.Llama4Routing
