import Kernels.Llama4Routing.Walk6

/-! # The tallies of a block, and its tokens' places -/

namespace Lachesis.Llama4Routing
open Front Flow

theorem and_zero (x : Nat) : AluOp.apply (.and 32) [x, 0] = 0 := by
  change (x &&& 0) % 2 ^ 32 = 0
  simp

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

theorem null_of {k : KLaunch} {d : KDecoded} (h : Setup k d) {x : Arr} {n : Nat} (hl : x.len k = n) (hn : 0 < n) (hq : x.addr k % 2 ^ 64 = 0 % 2 ^ 64) : x.addr k = 0 := by
  by_contra h0
  have := h.addr_le h0
  omega

theorem out_of {k : KLaunch} {d : KDecoded} (h : Setup k d) {x : Arr} {n p : Nat} (hl : x.len k = n) (hp : p < 2 ^ 32) (hn : 0 < n ∧ n < 2 ^ 31) (hq : (¬True ∨ x.addr k % 2 ^ 64 = 0 % 2 ^ 64) ∨ n % 2 ^ 32 ≤ p % 2 ^ 32) :
    ¬(x.addr k ≠ 0 ∧ p < n) := by
  rintro ⟨h0, h1⟩
  have := h.addr_le h0
  rcases hq with (hq | hq) | hq
  · exact hq trivial
  · omega
  · omega

theorem div_tok {x : Nat} (hx : x < 2 ^ 31) : AluOp.apply (.div 32 true) [x, 1] = x := by rw [div_one, toInt_lt hx]; unfold ofInt; omega

set_option hygiene false in
/-- All that a thread writes of its token is written, or has nowhere to go. -/
macro "token_left" : tactic => `(tactic| (
  rintro f n (⟨⟨hz, rfl⟩, rfl⟩ | ⟨p', hp', hpl', ⟨hz, rfl⟩ | ⟨hz, rfl⟩, rfl⟩)
  · first | exact absurd sp hz | simp
  · cases hp'
    all_goals first | exact absurd ⟨hz, hpl'⟩ si | simp
  · cases hp'
    all_goals first | exact absurd ⟨hz, hpl'⟩ st | simp))

attribute [local irreducible] par bits toInt tokens experts log tile start locals places tilesMost blocks flag up ident

theorem vals2 {b : Regs} {x y : Src Reg} {u v : Nat} (hx : opd 0 b x = some u) (hy : opd 0 b y = some v) : vals 0 b [x, y] = some [u, v] := by simp [vals, hx, hy]

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

/-- `b` is `tl` under registers that `R` does not name. -/
inductive Over (tl : Regs) (R : List Nat) : Regs → Prop
  | here : Over tl R tl
  | cons {z b} (h : R.contains z.1 = false) (o : Over tl R b) : Over tl R (z :: b)

theorem Over.lookup {tl b : Regs} {R : List Nat} (h : Over tl R b) {y v : Nat} (hy : y ∈ R) (hv : tl.lookup y = some v) : b.lookup y = some v := by
  induction h with
  | here => exact hv
  | @cons z b hz _ ih =>
    rw [List.lookup_cons, show (y == z.1) = false from ?_]
    · exact ih
    · rw [beq_eq_false_iff_ne]; rintro rfl
      rw [List.contains_eq_mem, decide_eq_false_iff_not] at hz; exact hz hy

theorem Go.over {n n' pc m : Nat} {tl b C : Regs} {R : List Nat} {T : Tree} (h : Go k d t n pc m (C ++ tl) T) (hn : n ≤ n') (ho : Over tl R b) (hR : ∀ y v, tl.lookup y = some v → y ∈ R)
    (hC : C.foldr (fun z P => b.lookup z.1 = some z.2 ∧ P) True) : Go k d t n' pc m b T := by
  intro s hs
  refine (h s ⟨hs.pc, hs.mt, fun y v hy => hs.kn ?_, hs.rest⟩).mono hn
  have h1 : ∀ z ∈ C, b.lookup z.1 = some z.2 := by
    clear h hy
    induction C with
    | nil => simp
    | cons z C ih => exact List.forall_mem_cons.2 ⟨hC.1, ih hC.2⟩
  rw [List.lookup_append] at hy
  cases hc : C.lookup y with
  | none => rw [hc, Option.none_or] at hy; exact ho.lookup (hR y v hy) hy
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

theorem lookX {b n : Nat} {x : Eight} (y v : Nat) (h : (keepX k t b n x).lookup y = some v) : y ∈ (keepB k t b).map Prod.fst ++ (expertRegs ++ rankRegs) := by
  have := mem_of_lookup h
  rw [keepX, List.mem_append] at this
  rcases this with h | h
  · have : y ∈ (keepB k t b).map (·.1) := List.mem_map.2 ⟨_, h, rfl⟩
    exact List.mem_append_left (expertRegs ++ rankRegs) this
  · have := pairs_mem h
    exact List.mem_append_right ((keepB k t b).map Prod.fst) this

theorem lookE {b n : Nat} {x : Eight} (hn : n ≤ 8) (j : Fin 8) (hj : j.val < n) :
    (keepX k t b n x).lookup (expertRegs.getD j.val 0) = some (x j).1 ∧ (keepX k t b n x).lookup (rankRegs.getD j.val 0) = some (x j).2 := by
  interval_cases n <;> fin_cases j <;> first | exact ⟨rfl, rfl⟩ | simp at hj

theorem look_skip {c u it b j : Nat} {x K} (h : tokens k ≤ tok u b j) : look k c u it b j x K = K := by rw [look, ite_eq_right (by omega)]

/-! ## One token's stores

Keep the remaining register bank as a tail. A block may reuse earlier null tests or do them afresh. Follow the arithmetic to the next branch, then prove each outcome against the same region. -/

set_option hygiene false in
macro "finish_token" : tactic => `(tactic| (
  try refine Go.jump (h.text t) rfl rfl ?_
  exact Go.over (tl := keepX k t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)))

set_option hygiene false in
macro "store_token" j:num : tactic => `(tactic| (
  repeat go
  refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
  · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
    finish_token
  rw [ind_eq] at hq
  have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
  have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
  have ax := h.addr_le hn
  have lx : Arr.tokenAt.len k = places k := rfl
  go to 4 * p by
    exact a_wides (by omega)
  go to Arr.tokenAt.addr k + 4 * p by
    exact a_add4 (by omega)
  refine Go.alu (h.text t) rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
  refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => ofInt_add (by omega) (by omega)) (u := tok t.2.val b $j) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
  finish_token))

set_option hygiene false in
macro "store_index" j:num : tactic => `(tactic| (
  repeat go
  refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
  · have si : ¬(Arr.indexAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
    store_token $j
  rw [ind_eq] at hq
  have hn : Arr.indexAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
  have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
  have ax := h.addr_le hn
  have lx : Arr.indexAt.len k = places k := rfl
  go to 4 * p by
    exact a_wides (by omega)
  go to Arr.indexAt.addr k + 4 * p by
    exact a_add4 (by omega)
  refine Go.stWord h .indexAt p rfl rfl rfl rfl hn hpl (fun _ => ofInt_add (by omega) (by omega)) (u := tok t.2.val b $j) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inl ⟨hn, rfl⟩, rfl⟩) ?_
  store_token $j))

set_option hygiene false in
macro "skip_maps" : tactic => `(tactic| (
  iterate 2 (
    repeat go
    refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim)
  finish_token))

set_option hygiene false in
macro "test_place" : tactic => `(tactic| (
  try go
  try
    go to 4 * (1024 * b + t.2.val) by
      exact a_wides (by omega)
    go to Arr.placeOf.addr k + 4 * (1024 * b + t.2.val) by
      exact a_add4 (by omega)
  refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)))

set_option hygiene false in
macro "route_token" j:num : tactic => `(tactic| (
  have ht := h.tid t
  have hN := h.host.tokens_lt
  have hP := h.host.places_lt
  have hE := h.host.experts_
  have hT0 := h.host.tokens_
  have hTP := h.host.tokens_le
  have hk : 1024 * b + t.2.val + 128 * $j < tokens k := by unfold tok at hj; omega
  have hX := (lookE (k := k) (t := t) (b := b) (x := x) hn8 $j hjn).1
  have hY := (lookE (k := k) (t := t) (b := b) (x := x) hn8 $j hjn).2
  have apl : Arr.placeOf.addr k + 4 * tokens k ≤ 2 ^ 64 := by
    by_cases hz : Arr.placeOf.addr k = 0
    · rw [hz]; omega
    · exact h.addr_le hz
  rw [look, ite_eq_left hj]
  try
    go to 1024 * b + t.2.val + 128 * $j by
      rw [a_add]; omega
  refine Go.alu (w := ofInt 32 (((x $j).1 : Int) - start k)) (h.text t) rfl rfl (vals2 hX rfl) rfl rfl (a_sub _ _) ?_
  go 4
  by_cases hl : Local k (x $j).1
  · have hlt := hl.lt h.host
    refine Go.yes hl ?_
    refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    first
    | (rw [ind_ne] at hq; exact ((outRange h.host hxe).1 hq hl).elim)
    | (swap; rw [ind_eq] at hq; exact (hq ((inRange h.host hxe).2 hl)).elim)
    go to 0 by
      exact and_zero _
    go 3
    refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact (hq trivial).elim
    refine Go.alu (w := 4 * (x $j).1) (h.text t) rfl rfl (vals2 hX rfl) rfl rfl (a_shl2 (by omega)) ?_
    go
    go to 2048 + 4 * (x $j).1 by
      rw [a_add]; omega
    refine Go.ld h rfl rfl rfl (h.shAt t (v := tileVar) (by simp) (i := (x $j).1) (by change _ < 512; omega) (ofInt_add (b := 2048 + 4 * (x $j).1) (by omega) (by omega))) fun v => ?_
    simp only [List.headD_cons]
    refine Go.alu (w := (v + (x $j).2) % 2 ^ 32) (h.text t) rfl rfl (vals2 rfl hY) rfl rfl (a_add _ _) ?_
    generalize hpe : (v + (x $j).2) % 2 ^ 32 = p
    have hp32 : p < 2 ^ 32 := by omega
    test_place
    · have sp : Arr.placeOf.addr k = 0 := null_of (n := tokens k) h rfl (by omega) (ind_ne.1 hq)
      store_index $j
    have hn : Arr.placeOf.addr k ≠ 0 := by intro e; rw [ind_eq, e] at hq; exact hq rfl
    refine Go.stWord h .placeOf (tok t.2.val b $j) rfl rfl rfl rfl hn hj (fun _ => ofInt_add (by unfold tok; omega) (by omega)) (Nat.mod_eq_of_lt hp32) (.inl ⟨⟨hn, rfl⟩, rfl⟩) ?_
    store_index $j
  · refine Go.no hl ?_
    refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    first
    | (rw [ind_ne] at hq; exact (hl ((inRange h.host hxe).1 hq)).elim)
    | (swap; rw [ind_eq] at hq; exact (hq ((outRange h.host hxe).2 hl)).elim)
    try refine Go.jump (h.text t) rfl rfl ?_
    go
    go to ind True by
      rfl
    refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq trivial).elim
    test_place
    · have sp : Arr.placeOf.addr k = 0 := null_of (n := tokens k) h rfl (by omega) (ind_ne.1 hq)
      skip_maps
    have hn : Arr.placeOf.addr k ≠ 0 := by intro e; rw [ind_eq, e] at hq; exact hq rfl
    refine Go.stWord h .placeOf (tok t.2.val b $j) rfl rfl rfl rfl hn hj (fun _ => ofInt_add (by unfold tok; omega) (by omega)) rfl (.inl ⟨⟨hn, rfl⟩, rfl⟩) ?_
    skip_maps))

set_option maxHeartbeats 4000000 in
theorem lookF0 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 0 < n) (hj : tok t.2.val b 0 < tokens k) (hxe : (x 0).1 < 2 ^ 32)
    (cont : Go k d t N 1312 m ([(925, ind (Arr.placeOf.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (927, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (928, ind (Arr.indexAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k t b n x) K) :
    Go k d t (N + 60) 1273 m ([] ++ keepX k t b n x) (look k t.1.val t.2.val it b 0 (x 0) K) := by
  route_token 0

set_option maxHeartbeats 4000000 in
theorem lookF1 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 1 < n) (hj : tok t.2.val b 1 < tokens k) (hxe : (x 1).1 < 2 ^ 32)
    (cont : Go k d t N 1346 m ([(927, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (958, ind (Arr.tokenAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k t b n x) K) :
    Go k d t (N + 60) 1312 m ([(925, ind (Arr.placeOf.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (927, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (928, ind (Arr.indexAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k t b n x) (look k t.1.val t.2.val it b 1 (x 1) K) := by
  route_token 1

set_option maxHeartbeats 4000000 in
theorem lookF2 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 2 < n) (hj : tok t.2.val b 2 < tokens k) (hxe : (x 2).1 < 2 ^ 32)
    (cont : Go k d t N 1381 m ([(927, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (977, ind (Arr.placeOf.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k t b n x) K) :
    Go k d t (N + 60) 1346 m ([(927, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (958, ind (Arr.tokenAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k t b n x) (look k t.1.val t.2.val it b 2 (x 2) K) := by
  route_token 2

set_option maxHeartbeats 4000000 in
theorem lookF3 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 3 < n) (hj : tok t.2.val b 3 < tokens k) (hxe : (x 3).1 < 2 ^ 32)
    (cont : Go k d t N 1416 m ([(927, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1002, ind (Arr.indexAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k t b n x) K) :
    Go k d t (N + 60) 1381 m ([(927, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (977, ind (Arr.placeOf.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k t b n x) (look k t.1.val t.2.val it b 3 (x 3) K) := by
  route_token 3

set_option maxHeartbeats 4000000 in
theorem lookF4 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 4 < n) (hj : tok t.2.val b 4 < tokens k) (hxe : (x 4).1 < 2 ^ 32)
    (cont : Go k d t N 1451 m ([(927, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1027, ind (Arr.placeOf.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (1033, ind (Arr.tokenAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k t b n x) K) :
    Go k d t (N + 60) 1416 m ([(927, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1002, ind (Arr.indexAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k t b n x) (look k t.1.val t.2.val it b 4 (x 4) K) := by
  route_token 4

set_option maxHeartbeats 4000000 in
theorem lookF5 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 5 < n) (hj : tok t.2.val b 5 < tokens k) (hxe : (x 5).1 < 2 ^ 32)
    (cont : Go k d t N 1485 m ([(927, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1052, ind (Arr.indexAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k t b n x) K) :
    Go k d t (N + 60) 1451 m ([(927, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1027, ind (Arr.placeOf.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (1033, ind (Arr.tokenAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k t b n x) (look k t.1.val t.2.val it b 5 (x 5) K) := by
  route_token 5

set_option maxHeartbeats 4000000 in
theorem lookF6 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 6 < n) (hj : tok t.2.val b 6 < tokens k) (hxe : (x 6).1 < 2 ^ 32)
    (cont : Go k d t N 1520 m ([(927, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1076, ind (Arr.placeOf.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (1082, ind (Arr.tokenAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k t b n x) K) :
    Go k d t (N + 60) 1485 m ([(927, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1052, ind (Arr.indexAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k t b n x) (look k t.1.val t.2.val it b 6 (x 6) K) := by
  route_token 6

set_option maxHeartbeats 4000000 in
theorem lookF7 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 7 < n) (hj : tok t.2.val b 7 < tokens k) (hxe : (x 7).1 < 2 ^ 32)
    (cont : Go k d t N 1850 m ([] ++ keepX k t b n x) K) :
    Go k d t (N + 60) 1520 m ([(927, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1076, ind (Arr.placeOf.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (1082, ind (Arr.tokenAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k t b n x) (look k t.1.val t.2.val it b 7 (x 7) K) := by
  route_token 7

end Lachesis.Llama4Routing
