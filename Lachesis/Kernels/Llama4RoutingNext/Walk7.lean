import Kernels.Llama4RoutingNext.Walk6

/-! # The tallies of a block, and its tokens' places -/

namespace Lachesis.Llama4RoutingNext
open Front

theorem and_zero (x : Nat) : AluOp.apply (.and 32) [x, 0] = 0 := by
  change (x &&& 0) % 2 ^ 32 = 0
  simp

theorem ind_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : ind p = ind q := by unfold ind; simp only [h]

/-- The kernel's test again, by its halves. -/
theorem outRange {k : KLaunch} (h : Contract k) {e : Nat} (he : e < 2 ^ 32) :
    (toInt 32 (ofInt 32 ((e : Int) - start k)) < toInt 32 0 ∨ toInt 32 (locals k) ≤ toInt 32 (ofInt 32 ((e : Int) - start k))) ↔ ¬Local k e := by
  have h1 := h.locals_; have h2 := h.experts_
  unfold Local toInt ofInt
  omega
theorem inRange {k : KLaunch} (h : Contract k) {e : Nat} (he : e < 2 ^ 32) :
    (toInt 32 4294967295 < toInt 32 (ofInt 32 ((e : Int) - start k)) ∧ toInt 32 (ofInt 32 ((e : Int) - start k)) < toInt 32 (locals k)) ↔ Local k e := by
  have h1 := h.locals_; have h2 := h.experts_
  unfold Local toInt ofInt
  omega

attribute [local irreducible] par bits toInt tokens experts log tile start locals places tilesMost blocks up ident

theorem vals2 {b : Regs} {x y : Src Reg} {u v : Nat} (hx : opd b x = some u) (hy : opd b y = some v) : vals b [x, y] = some [u, v] := by simp [vals, hx, hy]

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {cw : Nat} {ac : Nat} [hac : Fact (ac ≤ tokens k)]

theorem Go.taken {n pc q m r v : Nat} {b : Regs} {T : Tree} (h : Setup k d) (hp : Nat.blt pc 2919 = true) (hc : line pc = (some (r, true), .bra q)) (hr : b.lookup r = some v) (hv : v ≠ 0)
    (cont : Go k d t cw n q m b T) : Go k d t cw (n + 1) pc m b T := .bra h hp hc hr (fun _ => cont) fun e => absurd e hv
theorem Go.past {n pc q m r v : Nat} {b : Regs} {T : Tree} (h : Setup k d) (hp : Nat.blt pc 2919 = true) (hc : line pc = (some (r, true), .bra q)) (hr : b.lookup r = some v) (hv : v = 0)
    (cont : Go k d t cw n (pc + 1) m b T) : Go k d t cw (n + 1) pc m b T := .bra h hp hc hr (fun e => absurd hv e) fun _ => cont

/-- `b` is `tl` under registers that `R` does not name. -/
inductive Over (tl : Regs) (R : List Nat) : Regs → Prop
  | here : Over tl R tl
  | cons {z b} (h : R.contains z.1 = false) (o : Over tl R b) : Over tl R (z :: b)

theorem Over.lookup {tl b : Regs} {R : List Nat} (h : Over tl R b) {y : Nat} (hy : y ∈ R) : b.lookup y = tl.lookup y := by
  induction h with
  | here => rfl
  | @cons z b hz _ ih =>
    rw [List.lookup_cons, show (y == z.1) = false from ?_]
    · exact ih
    · rw [beq_eq_false_iff_ne]; rintro rfl
      rw [List.contains_eq_mem, decide_eq_false_iff_not] at hz; exact hz hy

theorem Go.over {n n' pc m : Nat} {tl b C : Regs} {R : List Nat} {T : Tree} (h : Go k d t cw n pc m (C ++ tl) T) (hn : n ≤ n') (ho : Over tl R b) (hR : ∀ y v, tl.lookup y = some v → y ∈ R)
    (hC : C.foldr (fun z P => b.lookup z.1 = some z.2 ∧ P) True) : Go k d t cw n' pc m b T := by
  intro s hs
  refine (h s ⟨hs.pc, hs.mt, fun y v hy => hs.kn ?_⟩).mono hn
  have h1 : ∀ z ∈ C, b.lookup z.1 = some z.2 := by
    clear h hy
    induction C with
    | nil => simp
    | cons z C ih => exact List.forall_mem_cons.2 ⟨hC.1, ih hC.2⟩
  rw [List.lookup_append] at hy
  cases hc : C.lookup y with
  | none => rw [hc, Option.none_or] at hy; exact (ho.lookup (hR y v hy)).trans hy
  | some u =>
    rw [hc, Option.some_or] at hy
    cases hy
    obtain ⟨l, r, rfl, -⟩ := List.lookup_eq_some_iff.mp hc
    exact h1 (y, v) (by simp)

macro "over" : tactic => `(tactic| (repeat first | exact .here | refine .cons rfl ?_))

theorem pairs_mem {n y v : Nat} {x : Eight} (h : (y, v) ∈ pairs n x) : y ∈ (expertRegs ++ rankRegs) := by
  simp only [pairs, List.mem_flatMap] at h
  obtain ⟨j, -, hj⟩ := h
  split at hj
  · simp only [pair, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hj
    rcases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> fin_cases j <;> simp [expertRegs, rankRegs]
  · simp at hj

theorem mem_of_lookup {b : Regs} {y v : Nat} (h : b.lookup y = some v) : (y, v) ∈ b := by
  obtain ⟨l, r, rfl, -⟩ := List.lookup_eq_some_iff.mp h; simp

/-- The registers of `keepX`. -/
def regsX : List Nat := [103, 735, 736, 4, 5, 17, 18, 20, 24, 710, 717, 713, 714, 716, 720, 725, 726, 727, 728, 729, 730, 731, 732] ++ (expertRegs ++ rankRegs)

theorem lookX {b n : Nat} {x : Eight} (y v : Nat) (h : (keepX k ac t b n x).lookup y = some v) : y ∈ regsX := by
  have := mem_of_lookup h
  rw [keepX, List.mem_append] at this
  rcases this with h | h
  · have : y ∈ (keepB k ac t b).map (·.1) := List.mem_map.2 ⟨_, h, rfl⟩
    exact List.mem_append_left (expertRegs ++ rankRegs) this
  · exact List.mem_append_right _ (pairs_mem h)

/-- A register that nothing names may be there too. -/
theorem Go.fresh {N pc m b n y w : Nat} {x : Eight} {l : Regs} {T : Tree} (h : Go k d t cw N pc m l T) (ho : Over (keepX k ac t b n x) [y] l) (hy : regsX.contains y = false) : Go k d t cw N pc m ((y, w) :: l) T := by
  refine fun s hs => h s ⟨hs.pc, hs.mt, fun z v hz => hs.kn ?_⟩
  rw [List.lookup_cons]
  split
  · rename_i e
    rw [beq_iff_eq.1 e, ho.lookup (List.mem_singleton_self y)] at hz
    have := lookX _ _ hz
    rw [List.contains_eq_mem, decide_eq_false_iff_not] at hy; exact (hy this).elim
  · exact hz

theorem lookE {b n : Nat} {x : Eight} (hn : n ≤ 8) (j : Fin 8) (hj : j.val < n) :
    (keepX k ac t b n x).lookup (expertRegs.getD j.val 0) = some (x j).1 ∧ (keepX k ac t b n x).lookup (rankRegs.getD j.val 0) = some (x j).2 := by
  interval_cases n <;> fin_cases j <;> first | exact ⟨rfl, rfl⟩ | simp at hj

theorem look_skip {c u it b j : Nat} {x K} (h : ac ≤ tok u b j) : look k ac c u it b j x K = K := by rw [look, ite_eq_right (by omega)]

/-! ## One token's stores -/

/-- A word of an array that may not be given: the kernel tests whether to store it, and on both ways it is written if there is one. -/
theorem Go.put {n pc q m r v u σ : Nat} {b : Regs} {R D : Words} {T : Tree} (h : Setup k d) (x : Arr) (i : Nat) (hp : Nat.blt pc 2919 = true) (hc : line pc = (some (r, true), .bra q))
    (hr : b.lookup r = some v) (hv : v = 0 ↔ x.addr k ≠ 0) (_ : x.addr k ≠ 0 → R (word k x i) u)
    (store : x.addr k ≠ 0 → Go k d t cw n q m b (.free σ R (fun f w => D f w ∨ (f = word k x i ∧ w = u)) T) → Go k d t cw (n + 4) (pc + 1) m b (.free σ R D T))
    (cont : Go k d t cw n q m b (.free σ R (fun f w => D f w ∨ (Word k x i f ∧ w = u)) T)) : Go k d t cw (n + 5) pc m b (.free σ R D T) := by
  by_cases hx : x.addr k = 0
  · refine Go.mono (n := n + 1) (.taken h hp hc hr (fun e => hv.1 e hx) ?_) (by omega)
    simpa only [Word, hx, ne_eq, not_true_eq_false, false_and, or_false] using cont
  · refine .past h hp hc hr (hv.2 hx) (store hx ?_)
    simpa only [Word, hx, ne_eq, not_false_eq_true, true_and] using cont

/-- Whether an array is not given, as the kernel finds it. -/
local notation "null " x:max => ind (Arr.addr k x % 2 ^ 64 = 0 % 2 ^ 64)

set_option hygiene false in
/-- What a token's stores need. -/
macro "token_test" j:num : tactic => `(tactic| (
  have hP := h.host.places_lt
  have hE := h.host.experts_
  have hTP := h.host.tokens_le
  obtain ⟨hX, hY⟩ := lookE (k := k) (ac := ac) (t := t) (b := b) (x := x) hn8 $j hjn
  rw [look, ite_eq_left hj]))

set_option hygiene false in
/-- The token's expert is local, and `p` is its place. -/
macro "token_local" j:num : tactic => `(tactic| (
    have hlt := hl.lt h.host
    refine Go.yes hl ?_
    refine Go.aluTo (w := ofInt 32 (((x $j).1 : Int) - start k)) h rfl rfl (vals2 hX rfl) rfl rfl (a_sub _ _) ?_
    go 4
    first
    | refine Go.taken h rfl rfl rfl (ind_ne.2 ((inRange h.host hxe).2 hl)) ?_
    | refine Go.past h rfl rfl rfl (ind_eq.2 (mt (outRange h.host hxe).1 (not_not.2 hl))) ?_
    go to 0 by
      exact and_zero _
    go to ind (Local k (x $j).1) by
      rw [a_eq]; exact ind_congr (iff_of_true rfl hl)
    go 2
    refine Go.past h rfl rfl rfl (ind_eq.2 (not_not.2 hl)) ?_
    refine Go.aluTo (w := 4 * (x $j).1) h rfl rfl (vals2 hX rfl) rfl rfl (a_shl2 (by omega)) ?_
    go
    go to 2048 + 4 * (x $j).1 by
      rw [a_add]; omega
    refine Go.ld h rfl rfl rfl (h.shAt t (v := tileVar) (by simp) (i := (x $j).1) (by change _ < 512; omega) (disp32 (b := 2048 + 4 * (x $j).1) (by omega) (by omega))) fun v => ?_
    simp only [List.headD_cons]
    refine Go.aluTo (w := (v + (x $j).2) % 2 ^ 32) h rfl rfl (vals2 rfl hY) rfl rfl (a_add _ _) ?_
    go to min (places k - 1) ((v + (x $j).2) % 2 ^ 32) by
      exact Flow.a_min (by omega) (by omega)
    have hpl : min (places k - 1) ((v + (x $j).2) % 2 ^ 32) < places k := by omega
    generalize min (places k - 1) ((v + (x $j).2) % 2 ^ 32) = p at hpl ⊢
    try
      go to p by
        exact a_cvts (by omega)))

set_option hygiene false in
/-- It is not. -/
macro "token_foreign" j:num : tactic => `(tactic| (
    refine Go.no hl ?_
    refine Go.aluTo (w := ofInt 32 (((x $j).1 : Int) - start k)) h rfl rfl (vals2 hX rfl) rfl rfl (a_sub _ _) ?_
    go 4
    first
    | refine Go.taken h rfl rfl rfl (ind_ne.2 ((outRange h.host hxe).2 hl)) ?_
    | (refine Go.past h rfl rfl rfl (ind_eq.2 (mt (inRange h.host hxe).1 hl)) ?_
       refine Go.jump h rfl rfl ?_)
    go
    go to ind (¬Local k (x $j).1) by
      rw [← ind_not, show ind (Local k (x $j).1) = 0 from ind_eq.2 hl]
    refine Go.taken h rfl rfl rfl (ind_ne.2 hl) ?_))

set_option hygiene false in
/-- The address of the thread's first token's place, where the kernel reckons it here. -/
macro "place_at" : tactic => `(tactic| repeat first
  | go to 4 * (1024 * b + t.2.val) by
      exact a_wides (by omega)
  | go to Arr.placeOf.addr k + 4 * (1024 * b + t.2.val) by
      exact Nat.mod_eq_of_lt (by omega)
  | go)

set_option hygiene false in
macro "place_store" j:num : tactic => `(tactic|
  refine Go.stWord h .placeOf (tok t.2.val b $j) rfl rfl rfl rfl hn (Nat.lt_of_lt_of_le hj hac) (fun _ => disp64 (by unfold tok; omega) (by omega)) (by first | rfl | exact Nat.mod_eq_of_lt (by omega)) (.inl ⟨⟨hn, rfl⟩, rfl⟩) ?_)

set_option hygiene false in
/-- The token's place, or -1, if it is asked for. -/
macro "place_put" j:num : tactic => `(tactic| (
  have apl : Arr.placeOf.addr k + 4 * tokens k ≤ 2 ^ 64 := by
    by_cases hz : Arr.placeOf.addr k = 0
    · rw [hz]; omega
    · exact h.addr_le hz
  place_at
  refine Go.put h .placeOf (tok t.2.val b $j) rfl rfl rfl (by rw [ind_eq, h.null]) (fun hn => .inl ⟨⟨hn, rfl⟩, rfl⟩) (fun hn cont => ?_) ?_
  · place_store $j
    exact cont.mono (by omega)))

set_option hygiene false in
/-- The token at its place in `x`, if it is asked for. -/
macro "token_put" x:term:max j:num side:term:max : tactic => `(tactic| (
  repeat go
  refine Go.put h $x p (u := tok t.2.val b $j) rfl rfl rfl (by rw [ind_eq, not_or, not_not, h.null]; exact and_iff_right hl) (fun hn => .inr ⟨p, rfl, hpl, $side ⟨hn, rfl⟩, rfl⟩) (fun hn cont => ?_) ?_
  · have ax := h.addr_le hn
    have lx : Arr.len k $x = places k := rfl
    go to 4 * p by
      first | exact a_wides (by omega) | exact a_shl64 (by omega)
    go to Arr.addr k $x + 4 * p by
      exact a_add4 (by omega)
    refine Go.stWord h $x p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, $side ⟨hn, rfl⟩, rfl⟩) ?_
    try refine Go.jump h rfl rfl ?_
    exact ((cont.fresh (by over) rfl).fresh (by over) rfl).mono (by omega)))

set_option hygiene false in
macro "token_skip" : tactic => `(tactic| (
  repeat go
  refine Go.taken h rfl rfl rfl (ind_ne.2 (.inl hl)) ?_))

set_option hygiene false in
/-- All that a thread writes of its token is written. -/
macro "token_done" : tactic => `(tactic| (
  refine Go.over (tl := keepX k ac t b n x) (next.leave ?_) (by omega) (by over) lookX (by stay)
  rintro f n (⟨⟨hz, rfl⟩, rfl⟩ | ⟨p', hp', hpl', ⟨hz, rfl⟩ | ⟨hz, rfl⟩, rfl⟩)
  · first | exact absurd sp hz | simp [Word, hz]
  · cases hp'; try simp [Word, hz]
  · cases hp'; try simp [Word, hz]))

set_option hygiene false in
/-- One token, whose place is stored by `s`. -/
macro "route_token" j:num s:tactic : tactic => `(tactic| (
  token_test $j
  by_cases hl : Local k (x $j).1
  · token_local $j
    $s
    token_put .indexAt $j .inl
    token_put .tokenAt $j .inr
    token_done
  · token_foreign $j
    $s
    token_skip
    token_skip
    token_done))

/-! ## The tokens of a full block -/

set_option maxHeartbeats 4000000 in
theorem lookF0 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 0 < n) (hj : tok t.2.val b 0 < ac) (hxe : (x 0).1 < 2 ^ 32)
    (next : Go k d t cw N 2179 m ([(1335, null Arr.placeOf), (1338, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1339, null Arr.indexAt), (1343, null Arr.tokenAt)] ++ keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2142 m ([] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 0 (x 0) K) := by
  have ht := h.tid t
  have hN := h.host.count_lt (ac := ac)
  have hac := hac.out
  have hk : 1024 * b + t.2.val + 128 * 0 < ac := by unfold tok at hj; omega
  go to 1024 * b + t.2.val + 128 * 0 by
    rw [a_add]; omega
  route_token 0 place_put 0

set_option maxHeartbeats 4000000 in
theorem lookF1 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 1 < n) (hj : tok t.2.val b 1 < ac) (hxe : (x 1).1 < 2 ^ 32)
    (next : Go k d t cw N 2209 m ([(1338, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val))] ++ keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2179 m ([(1335, null Arr.placeOf), (1338, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1339, null Arr.indexAt), (1343, null Arr.tokenAt)] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 1 (x 1) K) := by
  have ht := h.tid t
  have hN := h.host.count_lt (ac := ac)
  have hac := hac.out
  have hk : 1024 * b + t.2.val + 128 * 1 < ac := by unfold tok at hj; omega
  go to 1024 * b + t.2.val + 128 * 1 by
    rw [a_add]; omega
  route_token 1 place_put 1

set_option maxHeartbeats 4000000 in
theorem lookF2 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 2 < n) (hj : tok t.2.val b 2 < ac) (hxe : (x 2).1 < 2 ^ 32)
    (next : Go k d t cw N 2242 m ([(1338, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1381, null Arr.placeOf), (1382, null Arr.indexAt), (1386, null Arr.tokenAt)] ++ keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2209 m ([(1338, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val))] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 2 (x 2) K) := by
  have ht := h.tid t
  have hN := h.host.count_lt (ac := ac)
  have hac := hac.out
  have hk : 1024 * b + t.2.val + 128 * 2 < ac := by unfold tok at hj; omega
  go to 1024 * b + t.2.val + 128 * 2 by
    rw [a_add]; omega
  route_token 2 place_put 2

set_option maxHeartbeats 4000000 in
theorem lookF3 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 3 < n) (hj : tok t.2.val b 3 < ac) (hxe : (x 3).1 < 2 ^ 32)
    (next : Go k d t cw N 2272 m ([(1338, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val))] ++ keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2242 m ([(1338, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1381, null Arr.placeOf), (1382, null Arr.indexAt), (1386, null Arr.tokenAt)] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 3 (x 3) K) := by
  have ht := h.tid t
  have hN := h.host.count_lt (ac := ac)
  have hac := hac.out
  have hk : 1024 * b + t.2.val + 128 * 3 < ac := by unfold tok at hj; omega
  go to 1024 * b + t.2.val + 128 * 3 by
    rw [a_add]; omega
  route_token 3 place_put 3

set_option maxHeartbeats 4000000 in
theorem lookF4 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 4 < n) (hj : tok t.2.val b 4 < ac) (hxe : (x 4).1 < 2 ^ 32)
    (next : Go k d t cw N 2305 m ([(1338, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1410, 1024 * b + t.2.val + 896), (1424, null Arr.placeOf), (1425, null Arr.indexAt), (1429, null Arr.tokenAt)] ++ keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2272 m ([(1338, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val))] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 4 (x 4) K) := by
  have ht := h.tid t
  have hN := h.host.count_lt (ac := ac)
  have hac := hac.out
  have hk : 1024 * b + t.2.val + 128 * 4 < ac := by unfold tok at hj; omega
  go to 1024 * b + t.2.val + 896 by
    rw [a_add]; omega
  route_token 4 place_put 4

set_option maxHeartbeats 4000000 in
theorem lookF5 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 5 < n) (hj : tok t.2.val b 5 < ac) (hxe : (x 5).1 < 2 ^ 32)
    (next : Go k d t cw N 2335 m ([(1338, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1410, 1024 * b + t.2.val + 896)] ++ keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2305 m ([(1338, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1410, 1024 * b + t.2.val + 896), (1424, null Arr.placeOf), (1425, null Arr.indexAt), (1429, null Arr.tokenAt)] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 5 (x 5) K) := by
  have ht := h.tid t
  have hN := h.host.count_lt (ac := ac)
  have hac := hac.out
  have hk : 1024 * b + t.2.val + 128 * 5 < ac := by unfold tok at hj; omega
  go to 1024 * b + t.2.val + 128 * 5 by
    rw [a_add]; omega
  route_token 5 place_put 5

set_option maxHeartbeats 4000000 in
theorem lookF6 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 6 < n) (hj : tok t.2.val b 6 < ac) (hxe : (x 6).1 < 2 ^ 32)
    (next : Go k d t cw N 2368 m ([(1338, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1410, 1024 * b + t.2.val + 896), (1467, null Arr.placeOf), (1468, null Arr.indexAt), (1472, null Arr.tokenAt)] ++ keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2335 m ([(1338, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1410, 1024 * b + t.2.val + 896)] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 6 (x 6) K) := by
  have ht := h.tid t
  have hN := h.host.count_lt (ac := ac)
  have hac := hac.out
  have hk : 1024 * b + t.2.val + 128 * 6 < ac := by unfold tok at hj; omega
  go to 1024 * b + t.2.val + 128 * 6 by
    rw [a_add]; omega
  route_token 6 place_put 6

set_option maxHeartbeats 4000000 in
theorem lookF7 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 7 < n) (hj : tok t.2.val b 7 < ac) (hxe : (x 7).1 < 2 ^ 32)
    (next : Go k d t cw N 2900 m ([] ++ keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2368 m ([(1338, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1410, 1024 * b + t.2.val + 896), (1467, null Arr.placeOf), (1468, null Arr.indexAt), (1472, null Arr.tokenAt)] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 7 (x 7) K) := by
  have ht := h.tid t
  have hN := h.host.count_lt (ac := ac)
  have hac := hac.out
  have hk : 1024 * b + t.2.val + 128 * 7 < ac := by unfold tok at hj; omega
  route_token 7 place_put 7

end Lachesis.Llama4RoutingNext
