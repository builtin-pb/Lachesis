import Kernels.Llama4RoutingNext.Walk6

/-! # The tallies of a block, and its tokens' places -/

namespace Lachesis.Llama4RoutingNext
open Front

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

attribute [local irreducible] par bits toInt tokens experts log tile start locals places tilesMost blocks up ident

theorem vals2 {b : Regs} {x y : Src Reg} {u v : Nat} (hx : opd b x = some u) (hy : opd b y = some v) : vals b [x, y] = some [u, v] := by simp [vals, hx, hy]

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {cw : Nat} {ac : Nat} [hac : Fact (ac ≤ tokens k)]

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

theorem Go.over {n n' pc m : Nat} {tl b C : Regs} {R : List Nat} {T : Tree} (h : Go k d t cw n pc m (C ++ tl) T) (hn : n ≤ n') (ho : Over tl R b) (hR : ∀ y v, tl.lookup y = some v → y ∈ R)
    (hC : C.foldr (fun z P => b.lookup z.1 = some z.2 ∧ P) True) : Go k d t cw n' pc m b T := by
  intro s hs
  refine Sim.mono (h s ⟨hs.pc, hs.mt, fun y v hy => hs.kn ?_⟩) hn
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

/-- The registers of `keepX`. -/
def namesX : List Nat := [104, 733, 734, 4, 5, 17, 18, 20, 35, 24, 716, 712, 713, 715, 719, 724, 725, 726, 727, 728, 729, 730, 751, 764, 777, 790, 851, 864, 877, 890, 758, 771, 784, 797, 858, 871, 884, 897]

theorem pairs_mem {n y v : Nat} {x : Eight} (h : (y, v) ∈ pairs n x) : y ∈ [751, 764, 777, 790, 851, 864, 877, 890, 758, 771, 784, 797, 858, 871, 884, 897] := by
  simp only [pairs, List.mem_flatMap] at h
  obtain ⟨j, -, hj⟩ := h
  split at hj
  · simp only [pair, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hj
    rcases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> fin_cases j <;> simp
  · simp at hj

theorem mem_of_lookup {b : Regs} {y v : Nat} (h : b.lookup y = some v) : (y, v) ∈ b := by
  obtain ⟨l, r, rfl, -⟩ := List.lookup_eq_some_iff.mp h; simp

theorem lookX {b n : Nat} {x : Eight} (y v : Nat) (h : (keepX k ac t b n x).lookup y = some v) : y ∈ namesX := by
  have := mem_of_lookup h
  rw [keepX, List.mem_append] at this
  rcases this with h | h
  · have : y ∈ (keepB k ac t b).map (·.1) := List.mem_map.2 ⟨_, h, rfl⟩
    exact List.mem_append_left [751, 764, 777, 790, 851, 864, 877, 890, 758, 771, 784, 797, 858, 871, 884, 897] this
  · have := pairs_mem h
    exact List.mem_append_right [104, 733, 734, 4, 5, 17, 18, 20, 35, 24, 716, 712, 713, 715, 719, 724, 725, 726, 727, 728, 729, 730] this

theorem lookE {b n : Nat} {x : Eight} (hn : n ≤ 8) (j : Fin 8) (hj : j.val < n) :
    (keepX k ac t b n x).lookup ([751, 764, 777, 790, 851, 864, 877, 890].getD j.val 0) = some (x j).1 ∧ (keepX k ac t b n x).lookup ([758, 771, 784, 797, 858, 871, 884, 897].getD j.val 0) = some (x j).2 := by
  interval_cases n <;> fin_cases j <;> first | exact ⟨rfl, rfl⟩ | simp at hj

theorem look_skip {c u it b j : Nat} {x K} (h : ac ≤ tok u b j) : look k ac c u it b j x K = K := by rw [look, ite_eq_right (by omega)]

/-- One token's places, then the rest. -/
theorem Go.place {n n' pc q m : Nat} {b b' : Regs} {it bl j : Nat} {x : Nat × Nat} {K : Tree} (h : (Go k d t cw n q m b' K) → Go k d t cw n' pc m b (look k ac t.1.val t.2.val it bl j x K)) (h' : Go k d t cw n q m b' K) :
    Go k d t cw n' pc m b (look k ac t.1.val t.2.val it bl j x K) := h h'

set_option maxHeartbeats 4000000 in
theorem lookF0 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 0 < n) (hj : tok t.2.val b 0 < ac) (hxe : (x 0).1 < 2 ^ 32)
    (cont : Go k d t cw N 2182 m ([(1337, ind (Arr.placeOf.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (1340, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1341, ind (Arr.indexAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2142 m ([] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 0 (x 0) K) := by
  have ht := h.tid t
  have hN := h.host.count_lt (ac := ac)
  have hac := hac.out
  have hP := h.host.places_lt
  have hE := h.host.experts_
  have hT0 := h.host.tokens_
  have hTP := h.host.tokens_le
  have hk : 1024 * b + t.2.val + 0 < ac := by unfold tok at hj; omega
  have hX : (keepX k ac t b n x).lookup 751 = some (x 0).1 := (lookE hn8 0 hjn).1
  have hY : (keepX k ac t b n x).lookup 758 = some (x 0).2 := (lookE hn8 0 hjn).2
  have he := hxe
  have apl : Arr.placeOf.addr k + 4 * tokens k ≤ 2 ^ 64 := by
    by_cases hz : Arr.placeOf.addr k = 0
    · rw [hz]; omega
    · exact h.addr_le hz
  rw [look, ite_eq_left hj]
  by_cases hl : Local k (x 0).1
  · have hlt := hl.lt h.host
    refine Go.yes hl ?_
    go to 1024 * b + t.2.val + 0 by
      rw [a_add]; omega
    refine Go.aluTo (w := ofInt 32 (((x 0).1 : Int) - start k)) h rfl rfl (vals2 hX rfl) rfl rfl (a_sub _ _) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2150) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq ((inRange h.host he).2 hl)).elim
    go to 0 by
      exact and_zero _
    go
    go
    go
    refine Go.bra (q := 2160) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact (hq trivial).elim
    refine Go.aluTo (w := 4 * (x 0).1) h rfl rfl (vals2 hX rfl) rfl rfl (a_shl2 (by omega)) ?_
    go
    go to 2048 + 4 * (x 0).1 by
      rw [a_add]; omega
    refine Go.ld h rfl rfl rfl (h.shAt t (v := tileVar) (by simp) (i := (x 0).1) (by change _ < 512; omega) (disp32 (b := 2048 + 4 * (x 0).1) (by omega) (by omega))) fun v => ?_
    simp only [List.headD_cons]
    refine Go.aluTo (w := (v + (x 0).2) % 2 ^ 32) h rfl rfl (vals2 rfl hY) rfl rfl (a_add _ _) ?_
    generalize hpe : (v + (x 0).2) % 2 ^ 32 = p
    have hp32 : p < 2 ^ 32 := by omega
    go
    go
    go to 4 * (1024 * b + t.2.val) by
      exact a_wides (by omega)
    go to Arr.placeOf.addr k + 4 * (1024 * b + t.2.val) by
      exact a_add4 (by omega)
    refine Go.bra (q := 2166) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have sp : Arr.placeOf.addr k = 0 := null_of (n := tokens k) h rfl (by omega) (ind_ne.1 hq)
      go
      go
      go
      go
      refine Go.bra (q := 2174) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have si : ¬(Arr.indexAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        go
        go
        go
        refine Go.bra (q := 2182) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
        · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
          exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
        rw [ind_eq] at hq
        have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
        have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
        have ax := h.addr_le hn
        have lx : Arr.tokenAt.len k = places k := rfl
        go to 4 * p by
          exact a_wides (by omega)
        go to Arr.tokenAt.addr k + 4 * p by
          exact a_add4 (by omega)
        refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
        refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 0) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.indexAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.indexAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.indexAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.stWord h .indexAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 0) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inl ⟨hn, rfl⟩, rfl⟩) ?_
      go
      go
      go
      refine Go.bra (q := 2182) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.tokenAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.tokenAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
      refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 0) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    have hn : Arr.placeOf.addr k ≠ 0 := by intro e; rw [ind_eq, e] at hq; exact hq rfl
    refine Go.stWord h .placeOf (tok t.2.val b 0) rfl rfl rfl rfl hn (hj.trans_le hac) (fun _ => disp64 (by unfold tok; omega) (by omega)) (Nat.mod_eq_of_lt hp32) (.inl ⟨⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2174) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have si : ¬(Arr.indexAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
      go
      go
      go
      refine Go.bra (q := 2182) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.tokenAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.tokenAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
      refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 0) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    rw [ind_eq] at hq
    have hn : Arr.indexAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
    have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
    have ax := h.addr_le hn
    have lx : Arr.indexAt.len k = places k := rfl
    go to 4 * p by
      exact a_wides (by omega)
    go to Arr.indexAt.addr k + 4 * p by
      exact a_add4 (by omega)
    refine Go.stWord h .indexAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 0) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inl ⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    refine Go.bra (q := 2182) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    rw [ind_eq] at hq
    have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
    have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
    have ax := h.addr_le hn
    have lx : Arr.tokenAt.len k = places k := rfl
    go to 4 * p by
      exact a_wides (by omega)
    go to Arr.tokenAt.addr k + 4 * p by
      exact a_add4 (by omega)
    refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
    refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 0) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
    exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
  · refine Go.no hl ?_
    go to 1024 * b + t.2.val + 0 by
      rw [a_add]; omega
    refine Go.aluTo (w := ofInt 32 (((x 0).1 : Int) - start k)) h rfl rfl (vals2 hX rfl) rfl rfl (a_sub _ _) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2150) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact (hl ((inRange h.host he).1 hq)).elim
    refine Go.jump h rfl rfl ?_
    go
    go to ind True by
      rfl
    refine Go.bra (q := 2160) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq trivial).elim
    go
    go
    go to 4 * (1024 * b + t.2.val) by
      exact a_wides (by omega)
    go to Arr.placeOf.addr k + 4 * (1024 * b + t.2.val) by
      exact a_add4 (by omega)
    refine Go.bra (q := 2166) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have sp : Arr.placeOf.addr k = 0 := null_of (n := tokens k) h rfl (by omega) (ind_ne.1 hq)
      go
      go
      go
      go
      refine Go.bra (q := 2174) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      swap
      · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
      go
      go
      go
      refine Go.bra (q := 2182) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      swap
      · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    have hn : Arr.placeOf.addr k ≠ 0 := by intro e; rw [ind_eq, e] at hq; exact hq rfl
    refine Go.stWord h .placeOf (tok t.2.val b 0) rfl rfl rfl rfl hn (hj.trans_le hac) (fun _ => disp64 (by unfold tok; omega) (by omega)) rfl (.inl ⟨⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2174) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
    go
    go
    go
    refine Go.bra (q := 2182) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
    exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)

set_option maxHeartbeats 4000000 in
theorem lookF1 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 1 < n) (hj : tok t.2.val b 1 < ac) (hxe : (x 1).1 < 2 ^ 32)
    (cont : Go k d t cw N 2217 m ([(1340, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1372, ind (Arr.tokenAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2182 m ([(1337, ind (Arr.placeOf.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (1340, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1341, ind (Arr.indexAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 1 (x 1) K) := by
  have ht := h.tid t
  have hN := h.host.count_lt (ac := ac)
  have hac := hac.out
  have hP := h.host.places_lt
  have hE := h.host.experts_
  have hT0 := h.host.tokens_
  have hTP := h.host.tokens_le
  have hk : 1024 * b + t.2.val + 128 < ac := by unfold tok at hj; omega
  have hX : (keepX k ac t b n x).lookup 764 = some (x 1).1 := (lookE hn8 1 hjn).1
  have hY : (keepX k ac t b n x).lookup 771 = some (x 1).2 := (lookE hn8 1 hjn).2
  have he := hxe
  have apl : Arr.placeOf.addr k + 4 * tokens k ≤ 2 ^ 64 := by
    by_cases hz : Arr.placeOf.addr k = 0
    · rw [hz]; omega
    · exact h.addr_le hz
  rw [look, ite_eq_left hj]
  by_cases hl : Local k (x 1).1
  · have hlt := hl.lt h.host
    refine Go.yes hl ?_
    go to 1024 * b + t.2.val + 128 by
      rw [a_add]; omega
    refine Go.aluTo (w := ofInt 32 (((x 1).1 : Int) - start k)) h rfl rfl (vals2 hX rfl) rfl rfl (a_sub _ _) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2191) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact ((outRange h.host he).1 hq hl).elim
    go to 0 by
      exact and_zero _
    go
    go
    go
    refine Go.bra (q := 2199) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact (hq trivial).elim
    refine Go.aluTo (w := 4 * (x 1).1) h rfl rfl (vals2 hX rfl) rfl rfl (a_shl2 (by omega)) ?_
    go
    go to 2048 + 4 * (x 1).1 by
      rw [a_add]; omega
    refine Go.ld h rfl rfl rfl (h.shAt t (v := tileVar) (by simp) (i := (x 1).1) (by change _ < 512; omega) (disp32 (b := 2048 + 4 * (x 1).1) (by omega) (by omega))) fun v => ?_
    simp only [List.headD_cons]
    refine Go.aluTo (w := (v + (x 1).2) % 2 ^ 32) h rfl rfl (vals2 rfl hY) rfl rfl (a_add _ _) ?_
    generalize hpe : (v + (x 1).2) % 2 ^ 32 = p
    have hp32 : p < 2 ^ 32 := by omega
    refine Go.bra (q := 2201) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have sp : Arr.placeOf.addr k = 0 := null_of (n := tokens k) h rfl (by omega) (ind_ne.1 hq)
      go
      go
      go
      refine Go.bra (q := 2208) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have si : ¬(Arr.indexAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        go
        go
        go
        go
        refine Go.bra (q := 2217) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
        · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
          exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
        rw [ind_eq] at hq
        have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
        have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
        have ax := h.addr_le hn
        have lx : Arr.tokenAt.len k = places k := rfl
        go to 4 * p by
          exact a_wides (by omega)
        go to Arr.tokenAt.addr k + 4 * p by
          exact a_add4 (by omega)
        refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
        refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 1) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.indexAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.indexAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.indexAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.stWord h .indexAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 1) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inl ⟨hn, rfl⟩, rfl⟩) ?_
      go
      go
      go
      go
      refine Go.bra (q := 2217) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.tokenAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.tokenAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
      refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 1) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    have hn : Arr.placeOf.addr k ≠ 0 := by intro e; rw [ind_eq, e] at hq; exact hq rfl
    refine Go.stWord h .placeOf (tok t.2.val b 1) rfl rfl rfl rfl hn (hj.trans_le hac) (fun _ => disp64 (by unfold tok; omega) (by omega)) (Nat.mod_eq_of_lt hp32) (.inl ⟨⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    refine Go.bra (q := 2208) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have si : ¬(Arr.indexAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
      go
      go
      go
      go
      refine Go.bra (q := 2217) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.tokenAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.tokenAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
      refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 1) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    rw [ind_eq] at hq
    have hn : Arr.indexAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
    have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
    have ax := h.addr_le hn
    have lx : Arr.indexAt.len k = places k := rfl
    go to 4 * p by
      exact a_wides (by omega)
    go to Arr.indexAt.addr k + 4 * p by
      exact a_add4 (by omega)
    refine Go.stWord h .indexAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 1) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inl ⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2217) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    rw [ind_eq] at hq
    have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
    have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
    have ax := h.addr_le hn
    have lx : Arr.tokenAt.len k = places k := rfl
    go to 4 * p by
      exact a_wides (by omega)
    go to Arr.tokenAt.addr k + 4 * p by
      exact a_add4 (by omega)
    refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
    refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 1) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
    exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
  · refine Go.no hl ?_
    go to 1024 * b + t.2.val + 128 by
      rw [a_add]; omega
    refine Go.aluTo (w := ofInt 32 (((x 1).1 : Int) - start k)) h rfl rfl (vals2 hX rfl) rfl rfl (a_sub _ _) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2191) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq ((outRange h.host he).2 hl)).elim
    go
    go to ind True by
      rfl
    refine Go.bra (q := 2199) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq trivial).elim
    refine Go.bra (q := 2201) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have sp : Arr.placeOf.addr k = 0 := null_of (n := tokens k) h rfl (by omega) (ind_ne.1 hq)
      go
      go
      go
      refine Go.bra (q := 2208) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      swap
      · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
      go
      go
      go
      go
      refine Go.bra (q := 2217) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      swap
      · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    have hn : Arr.placeOf.addr k ≠ 0 := by intro e; rw [ind_eq, e] at hq; exact hq rfl
    refine Go.stWord h .placeOf (tok t.2.val b 1) rfl rfl rfl rfl hn (hj.trans_le hac) (fun _ => disp64 (by unfold tok; omega) (by omega)) rfl (.inl ⟨⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    refine Go.bra (q := 2208) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
    go
    go
    go
    go
    refine Go.bra (q := 2217) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
    exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)

set_option maxHeartbeats 4000000 in
theorem lookF2 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 2 < n) (hj : tok t.2.val b 2 < ac) (hxe : (x 2).1 < 2 ^ 32)
    (cont : Go k d t cw N 2252 m ([(1340, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1391, ind (Arr.placeOf.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2217 m ([(1340, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1372, ind (Arr.tokenAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 2 (x 2) K) := by
  have ht := h.tid t
  have hN := h.host.count_lt (ac := ac)
  have hac := hac.out
  have hP := h.host.places_lt
  have hE := h.host.experts_
  have hT0 := h.host.tokens_
  have hTP := h.host.tokens_le
  have hk : 1024 * b + t.2.val + 256 < ac := by unfold tok at hj; omega
  have hX : (keepX k ac t b n x).lookup 777 = some (x 2).1 := (lookE hn8 2 hjn).1
  have hY : (keepX k ac t b n x).lookup 784 = some (x 2).2 := (lookE hn8 2 hjn).2
  have he := hxe
  have apl : Arr.placeOf.addr k + 4 * tokens k ≤ 2 ^ 64 := by
    by_cases hz : Arr.placeOf.addr k = 0
    · rw [hz]; omega
    · exact h.addr_le hz
  rw [look, ite_eq_left hj]
  by_cases hl : Local k (x 2).1
  · have hlt := hl.lt h.host
    refine Go.yes hl ?_
    go to 1024 * b + t.2.val + 256 by
      rw [a_add]; omega
    refine Go.aluTo (w := ofInt 32 (((x 2).1 : Int) - start k)) h rfl rfl (vals2 hX rfl) rfl rfl (a_sub _ _) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2226) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact ((outRange h.host he).1 hq hl).elim
    go to 0 by
      exact and_zero _
    go
    go
    go
    refine Go.bra (q := 2234) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact (hq trivial).elim
    refine Go.aluTo (w := 4 * (x 2).1) h rfl rfl (vals2 hX rfl) rfl rfl (a_shl2 (by omega)) ?_
    go
    go to 2048 + 4 * (x 2).1 by
      rw [a_add]; omega
    refine Go.ld h rfl rfl rfl (h.shAt t (v := tileVar) (by simp) (i := (x 2).1) (by change _ < 512; omega) (disp32 (b := 2048 + 4 * (x 2).1) (by omega) (by omega))) fun v => ?_
    simp only [List.headD_cons]
    refine Go.aluTo (w := (v + (x 2).2) % 2 ^ 32) h rfl rfl (vals2 rfl hY) rfl rfl (a_add _ _) ?_
    generalize hpe : (v + (x 2).2) % 2 ^ 32 = p
    have hp32 : p < 2 ^ 32 := by omega
    go
    refine Go.bra (q := 2237) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have sp : Arr.placeOf.addr k = 0 := null_of (n := tokens k) h rfl (by omega) (ind_ne.1 hq)
      go
      go
      go
      go
      refine Go.bra (q := 2245) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have si : ¬(Arr.indexAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        go
        go
        refine Go.bra (q := 2252) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
        · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
          exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
        rw [ind_eq] at hq
        have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
        have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
        have ax := h.addr_le hn
        have lx : Arr.tokenAt.len k = places k := rfl
        go to 4 * p by
          exact a_wides (by omega)
        go to Arr.tokenAt.addr k + 4 * p by
          exact a_add4 (by omega)
        refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
        refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 2) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.indexAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.indexAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.indexAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.stWord h .indexAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 2) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inl ⟨hn, rfl⟩, rfl⟩) ?_
      go
      go
      refine Go.bra (q := 2252) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.tokenAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.tokenAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
      refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 2) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    have hn : Arr.placeOf.addr k ≠ 0 := by intro e; rw [ind_eq, e] at hq; exact hq rfl
    refine Go.stWord h .placeOf (tok t.2.val b 2) rfl rfl rfl rfl hn (hj.trans_le hac) (fun _ => disp64 (by unfold tok; omega) (by omega)) (Nat.mod_eq_of_lt hp32) (.inl ⟨⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2245) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have si : ¬(Arr.indexAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
      go
      go
      refine Go.bra (q := 2252) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.tokenAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.tokenAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
      refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 2) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    rw [ind_eq] at hq
    have hn : Arr.indexAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
    have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
    have ax := h.addr_le hn
    have lx : Arr.indexAt.len k = places k := rfl
    go to 4 * p by
      exact a_wides (by omega)
    go to Arr.indexAt.addr k + 4 * p by
      exact a_add4 (by omega)
    refine Go.stWord h .indexAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 2) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inl ⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    refine Go.bra (q := 2252) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    rw [ind_eq] at hq
    have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
    have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
    have ax := h.addr_le hn
    have lx : Arr.tokenAt.len k = places k := rfl
    go to 4 * p by
      exact a_wides (by omega)
    go to Arr.tokenAt.addr k + 4 * p by
      exact a_add4 (by omega)
    refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
    refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 2) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
    exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
  · refine Go.no hl ?_
    go to 1024 * b + t.2.val + 256 by
      rw [a_add]; omega
    refine Go.aluTo (w := ofInt 32 (((x 2).1 : Int) - start k)) h rfl rfl (vals2 hX rfl) rfl rfl (a_sub _ _) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2226) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq ((outRange h.host he).2 hl)).elim
    go
    go to ind True by
      rfl
    refine Go.bra (q := 2234) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq trivial).elim
    go
    refine Go.bra (q := 2237) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have sp : Arr.placeOf.addr k = 0 := null_of (n := tokens k) h rfl (by omega) (ind_ne.1 hq)
      go
      go
      go
      go
      refine Go.bra (q := 2245) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      swap
      · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
      go
      go
      refine Go.bra (q := 2252) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      swap
      · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    have hn : Arr.placeOf.addr k ≠ 0 := by intro e; rw [ind_eq, e] at hq; exact hq rfl
    refine Go.stWord h .placeOf (tok t.2.val b 2) rfl rfl rfl rfl hn (hj.trans_le hac) (fun _ => disp64 (by unfold tok; omega) (by omega)) rfl (.inl ⟨⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2245) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
    go
    go
    refine Go.bra (q := 2252) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
    exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)

set_option maxHeartbeats 4000000 in
theorem lookF3 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 3 < n) (hj : tok t.2.val b 3 < ac) (hxe : (x 3).1 < 2 ^ 32)
    (cont : Go k d t cw N 2287 m ([(1340, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1416, ind (Arr.indexAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2252 m ([(1340, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1391, ind (Arr.placeOf.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 3 (x 3) K) := by
  have ht := h.tid t
  have hN := h.host.count_lt (ac := ac)
  have hac := hac.out
  have hP := h.host.places_lt
  have hE := h.host.experts_
  have hT0 := h.host.tokens_
  have hTP := h.host.tokens_le
  have hk : 1024 * b + t.2.val + 384 < ac := by unfold tok at hj; omega
  have hX : (keepX k ac t b n x).lookup 790 = some (x 3).1 := (lookE hn8 3 hjn).1
  have hY : (keepX k ac t b n x).lookup 797 = some (x 3).2 := (lookE hn8 3 hjn).2
  have he := hxe
  have apl : Arr.placeOf.addr k + 4 * tokens k ≤ 2 ^ 64 := by
    by_cases hz : Arr.placeOf.addr k = 0
    · rw [hz]; omega
    · exact h.addr_le hz
  rw [look, ite_eq_left hj]
  by_cases hl : Local k (x 3).1
  · have hlt := hl.lt h.host
    refine Go.yes hl ?_
    go to 1024 * b + t.2.val + 384 by
      rw [a_add]; omega
    refine Go.aluTo (w := ofInt 32 (((x 3).1 : Int) - start k)) h rfl rfl (vals2 hX rfl) rfl rfl (a_sub _ _) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2261) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact ((outRange h.host he).1 hq hl).elim
    go to 0 by
      exact and_zero _
    go
    go
    go
    refine Go.bra (q := 2269) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact (hq trivial).elim
    refine Go.aluTo (w := 4 * (x 3).1) h rfl rfl (vals2 hX rfl) rfl rfl (a_shl2 (by omega)) ?_
    go
    go to 2048 + 4 * (x 3).1 by
      rw [a_add]; omega
    refine Go.ld h rfl rfl rfl (h.shAt t (v := tileVar) (by simp) (i := (x 3).1) (by change _ < 512; omega) (disp32 (b := 2048 + 4 * (x 3).1) (by omega) (by omega))) fun v => ?_
    simp only [List.headD_cons]
    refine Go.aluTo (w := (v + (x 3).2) % 2 ^ 32) h rfl rfl (vals2 rfl hY) rfl rfl (a_add _ _) ?_
    generalize hpe : (v + (x 3).2) % 2 ^ 32 = p
    have hp32 : p < 2 ^ 32 := by omega
    refine Go.bra (q := 2271) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have sp : Arr.placeOf.addr k = 0 := null_of (n := tokens k) h rfl (by omega) (ind_ne.1 hq)
      go
      go
      go
      go
      refine Go.bra (q := 2279) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have si : ¬(Arr.indexAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        go
        go
        go
        refine Go.bra (q := 2287) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
        · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
          exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
        rw [ind_eq] at hq
        have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
        have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
        have ax := h.addr_le hn
        have lx : Arr.tokenAt.len k = places k := rfl
        go to 4 * p by
          exact a_wides (by omega)
        go to Arr.tokenAt.addr k + 4 * p by
          exact a_add4 (by omega)
        refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
        refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 3) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.indexAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.indexAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.indexAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.stWord h .indexAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 3) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inl ⟨hn, rfl⟩, rfl⟩) ?_
      go
      go
      go
      refine Go.bra (q := 2287) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.tokenAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.tokenAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
      refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 3) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    have hn : Arr.placeOf.addr k ≠ 0 := by intro e; rw [ind_eq, e] at hq; exact hq rfl
    refine Go.stWord h .placeOf (tok t.2.val b 3) rfl rfl rfl rfl hn (hj.trans_le hac) (fun _ => disp64 (by unfold tok; omega) (by omega)) (Nat.mod_eq_of_lt hp32) (.inl ⟨⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2279) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have si : ¬(Arr.indexAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
      go
      go
      go
      refine Go.bra (q := 2287) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.tokenAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.tokenAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
      refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 3) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    rw [ind_eq] at hq
    have hn : Arr.indexAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
    have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
    have ax := h.addr_le hn
    have lx : Arr.indexAt.len k = places k := rfl
    go to 4 * p by
      exact a_wides (by omega)
    go to Arr.indexAt.addr k + 4 * p by
      exact a_add4 (by omega)
    refine Go.stWord h .indexAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 3) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inl ⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    refine Go.bra (q := 2287) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    rw [ind_eq] at hq
    have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
    have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
    have ax := h.addr_le hn
    have lx : Arr.tokenAt.len k = places k := rfl
    go to 4 * p by
      exact a_wides (by omega)
    go to Arr.tokenAt.addr k + 4 * p by
      exact a_add4 (by omega)
    refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
    refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 3) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
    exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
  · refine Go.no hl ?_
    go to 1024 * b + t.2.val + 384 by
      rw [a_add]; omega
    refine Go.aluTo (w := ofInt 32 (((x 3).1 : Int) - start k)) h rfl rfl (vals2 hX rfl) rfl rfl (a_sub _ _) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2261) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq ((outRange h.host he).2 hl)).elim
    go
    go to ind True by
      rfl
    refine Go.bra (q := 2269) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq trivial).elim
    refine Go.bra (q := 2271) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have sp : Arr.placeOf.addr k = 0 := null_of (n := tokens k) h rfl (by omega) (ind_ne.1 hq)
      go
      go
      go
      go
      refine Go.bra (q := 2279) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      swap
      · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
      go
      go
      go
      refine Go.bra (q := 2287) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      swap
      · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    have hn : Arr.placeOf.addr k ≠ 0 := by intro e; rw [ind_eq, e] at hq; exact hq rfl
    refine Go.stWord h .placeOf (tok t.2.val b 3) rfl rfl rfl rfl hn (hj.trans_le hac) (fun _ => disp64 (by unfold tok; omega) (by omega)) rfl (.inl ⟨⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2279) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
    go
    go
    go
    refine Go.bra (q := 2287) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
    exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)

set_option maxHeartbeats 4000000 in
theorem lookF4 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 4 < n) (hj : tok t.2.val b 4 < ac) (hxe : (x 4).1 < 2 ^ 32)
    (cont : Go k d t cw N 2323 m ([(1340, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1428, 1024 * b + t.2.val + 896), (1441, ind (Arr.placeOf.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (1448, ind (Arr.tokenAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2287 m ([(1340, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1416, ind (Arr.indexAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 4 (x 4) K) := by
  have ht := h.tid t
  have hN := h.host.count_lt (ac := ac)
  have hac := hac.out
  have hP := h.host.places_lt
  have hE := h.host.experts_
  have hT0 := h.host.tokens_
  have hTP := h.host.tokens_le
  have hk : 1024 * b + t.2.val + 512 < ac := by unfold tok at hj; omega
  have hX : (keepX k ac t b n x).lookup 851 = some (x 4).1 := (lookE hn8 4 hjn).1
  have hY : (keepX k ac t b n x).lookup 858 = some (x 4).2 := (lookE hn8 4 hjn).2
  have he := hxe
  have apl : Arr.placeOf.addr k + 4 * tokens k ≤ 2 ^ 64 := by
    by_cases hz : Arr.placeOf.addr k = 0
    · rw [hz]; omega
    · exact h.addr_le hz
  rw [look, ite_eq_left hj]
  by_cases hl : Local k (x 4).1
  · have hlt := hl.lt h.host
    refine Go.yes hl ?_
    go to 1024 * b + t.2.val + 896 by
      rw [a_add]; omega
    refine Go.aluTo (w := ofInt 32 (((x 4).1 : Int) - start k)) h rfl rfl (vals2 hX rfl) rfl rfl (a_sub _ _) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2296) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact ((outRange h.host he).1 hq hl).elim
    go to 0 by
      exact and_zero _
    go
    go
    go
    refine Go.bra (q := 2304) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact (hq trivial).elim
    refine Go.aluTo (w := 4 * (x 4).1) h rfl rfl (vals2 hX rfl) rfl rfl (a_shl2 (by omega)) ?_
    go
    go to 2048 + 4 * (x 4).1 by
      rw [a_add]; omega
    refine Go.ld h rfl rfl rfl (h.shAt t (v := tileVar) (by simp) (i := (x 4).1) (by change _ < 512; omega) (disp32 (b := 2048 + 4 * (x 4).1) (by omega) (by omega))) fun v => ?_
    simp only [List.headD_cons]
    refine Go.aluTo (w := (v + (x 4).2) % 2 ^ 32) h rfl rfl (vals2 rfl hY) rfl rfl (a_add _ _) ?_
    generalize hpe : (v + (x 4).2) % 2 ^ 32 = p
    have hp32 : p < 2 ^ 32 := by omega
    go
    refine Go.bra (q := 2307) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have sp : Arr.placeOf.addr k = 0 := null_of (n := tokens k) h rfl (by omega) (ind_ne.1 hq)
      go
      go
      go
      refine Go.bra (q := 2314) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have si : ¬(Arr.indexAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        go
        go
        go
        go
        refine Go.bra (q := 2323) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
        · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
          exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
        rw [ind_eq] at hq
        have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
        have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
        have ax := h.addr_le hn
        have lx : Arr.tokenAt.len k = places k := rfl
        go to 4 * p by
          exact a_wides (by omega)
        go to Arr.tokenAt.addr k + 4 * p by
          exact a_add4 (by omega)
        refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
        refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 4) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.indexAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.indexAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.indexAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.stWord h .indexAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 4) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inl ⟨hn, rfl⟩, rfl⟩) ?_
      go
      go
      go
      go
      refine Go.bra (q := 2323) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.tokenAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.tokenAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
      refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 4) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    have hn : Arr.placeOf.addr k ≠ 0 := by intro e; rw [ind_eq, e] at hq; exact hq rfl
    refine Go.stWord h .placeOf (tok t.2.val b 4) rfl rfl rfl rfl hn (hj.trans_le hac) (fun _ => disp64 (by unfold tok; omega) (by omega)) (Nat.mod_eq_of_lt hp32) (.inl ⟨⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    refine Go.bra (q := 2314) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have si : ¬(Arr.indexAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
      go
      go
      go
      go
      refine Go.bra (q := 2323) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.tokenAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.tokenAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
      refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 4) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    rw [ind_eq] at hq
    have hn : Arr.indexAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
    have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
    have ax := h.addr_le hn
    have lx : Arr.indexAt.len k = places k := rfl
    go to 4 * p by
      exact a_wides (by omega)
    go to Arr.indexAt.addr k + 4 * p by
      exact a_add4 (by omega)
    refine Go.stWord h .indexAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 4) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inl ⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2323) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    rw [ind_eq] at hq
    have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
    have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
    have ax := h.addr_le hn
    have lx : Arr.tokenAt.len k = places k := rfl
    go to 4 * p by
      exact a_wides (by omega)
    go to Arr.tokenAt.addr k + 4 * p by
      exact a_add4 (by omega)
    refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
    refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 4) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
    exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
  · refine Go.no hl ?_
    go to 1024 * b + t.2.val + 896 by
      rw [a_add]; omega
    refine Go.aluTo (w := ofInt 32 (((x 4).1 : Int) - start k)) h rfl rfl (vals2 hX rfl) rfl rfl (a_sub _ _) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2296) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq ((outRange h.host he).2 hl)).elim
    go
    go to ind True by
      rfl
    refine Go.bra (q := 2304) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq trivial).elim
    go
    refine Go.bra (q := 2307) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have sp : Arr.placeOf.addr k = 0 := null_of (n := tokens k) h rfl (by omega) (ind_ne.1 hq)
      go
      go
      go
      refine Go.bra (q := 2314) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      swap
      · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
      go
      go
      go
      go
      refine Go.bra (q := 2323) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      swap
      · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    have hn : Arr.placeOf.addr k ≠ 0 := by intro e; rw [ind_eq, e] at hq; exact hq rfl
    refine Go.stWord h .placeOf (tok t.2.val b 4) rfl rfl rfl rfl hn (hj.trans_le hac) (fun _ => disp64 (by unfold tok; omega) (by omega)) rfl (.inl ⟨⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    refine Go.bra (q := 2314) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
    go
    go
    go
    go
    refine Go.bra (q := 2323) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
    exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)

set_option maxHeartbeats 4000000 in
theorem lookF5 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 5 < n) (hj : tok t.2.val b 5 < ac) (hxe : (x 5).1 < 2 ^ 32)
    (cont : Go k d t cw N 2357 m ([(1340, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1428, 1024 * b + t.2.val + 896), (1467, ind (Arr.indexAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2323 m ([(1340, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1428, 1024 * b + t.2.val + 896), (1441, ind (Arr.placeOf.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (1448, ind (Arr.tokenAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 5 (x 5) K) := by
  have ht := h.tid t
  have hN := h.host.count_lt (ac := ac)
  have hac := hac.out
  have hP := h.host.places_lt
  have hE := h.host.experts_
  have hT0 := h.host.tokens_
  have hTP := h.host.tokens_le
  have hk : 1024 * b + t.2.val + 640 < ac := by unfold tok at hj; omega
  have hX : (keepX k ac t b n x).lookup 864 = some (x 5).1 := (lookE hn8 5 hjn).1
  have hY : (keepX k ac t b n x).lookup 871 = some (x 5).2 := (lookE hn8 5 hjn).2
  have he := hxe
  have apl : Arr.placeOf.addr k + 4 * tokens k ≤ 2 ^ 64 := by
    by_cases hz : Arr.placeOf.addr k = 0
    · rw [hz]; omega
    · exact h.addr_le hz
  rw [look, ite_eq_left hj]
  by_cases hl : Local k (x 5).1
  · have hlt := hl.lt h.host
    refine Go.yes hl ?_
    go to 1024 * b + t.2.val + 640 by
      rw [a_add]; omega
    refine Go.aluTo (w := ofInt 32 (((x 5).1 : Int) - start k)) h rfl rfl (vals2 hX rfl) rfl rfl (a_sub _ _) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2332) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact ((outRange h.host he).1 hq hl).elim
    go to 0 by
      exact and_zero _
    go
    go
    go
    refine Go.bra (q := 2340) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact (hq trivial).elim
    refine Go.aluTo (w := 4 * (x 5).1) h rfl rfl (vals2 hX rfl) rfl rfl (a_shl2 (by omega)) ?_
    go
    go to 2048 + 4 * (x 5).1 by
      rw [a_add]; omega
    refine Go.ld h rfl rfl rfl (h.shAt t (v := tileVar) (by simp) (i := (x 5).1) (by change _ < 512; omega) (disp32 (b := 2048 + 4 * (x 5).1) (by omega) (by omega))) fun v => ?_
    simp only [List.headD_cons]
    refine Go.aluTo (w := (v + (x 5).2) % 2 ^ 32) h rfl rfl (vals2 rfl hY) rfl rfl (a_add _ _) ?_
    generalize hpe : (v + (x 5).2) % 2 ^ 32 = p
    have hp32 : p < 2 ^ 32 := by omega
    refine Go.bra (q := 2342) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have sp : Arr.placeOf.addr k = 0 := null_of (n := tokens k) h rfl (by omega) (ind_ne.1 hq)
      go
      go
      go
      go
      refine Go.bra (q := 2350) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have si : ¬(Arr.indexAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        go
        go
        refine Go.bra (q := 2357) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
        · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
          exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
        rw [ind_eq] at hq
        have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
        have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
        have ax := h.addr_le hn
        have lx : Arr.tokenAt.len k = places k := rfl
        go to 4 * p by
          exact a_wides (by omega)
        go to Arr.tokenAt.addr k + 4 * p by
          exact a_add4 (by omega)
        refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
        refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 5) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.indexAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.indexAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.indexAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.stWord h .indexAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 5) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inl ⟨hn, rfl⟩, rfl⟩) ?_
      go
      go
      refine Go.bra (q := 2357) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.tokenAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.tokenAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
      refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 5) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    have hn : Arr.placeOf.addr k ≠ 0 := by intro e; rw [ind_eq, e] at hq; exact hq rfl
    refine Go.stWord h .placeOf (tok t.2.val b 5) rfl rfl rfl rfl hn (hj.trans_le hac) (fun _ => disp64 (by unfold tok; omega) (by omega)) (Nat.mod_eq_of_lt hp32) (.inl ⟨⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2350) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have si : ¬(Arr.indexAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
      go
      go
      refine Go.bra (q := 2357) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.tokenAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.tokenAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
      refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 5) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    rw [ind_eq] at hq
    have hn : Arr.indexAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
    have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
    have ax := h.addr_le hn
    have lx : Arr.indexAt.len k = places k := rfl
    go to 4 * p by
      exact a_wides (by omega)
    go to Arr.indexAt.addr k + 4 * p by
      exact a_add4 (by omega)
    refine Go.stWord h .indexAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 5) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inl ⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    refine Go.bra (q := 2357) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    rw [ind_eq] at hq
    have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
    have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
    have ax := h.addr_le hn
    have lx : Arr.tokenAt.len k = places k := rfl
    go to 4 * p by
      exact a_wides (by omega)
    go to Arr.tokenAt.addr k + 4 * p by
      exact a_add4 (by omega)
    refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
    refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 5) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
    exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
  · refine Go.no hl ?_
    go to 1024 * b + t.2.val + 640 by
      rw [a_add]; omega
    refine Go.aluTo (w := ofInt 32 (((x 5).1 : Int) - start k)) h rfl rfl (vals2 hX rfl) rfl rfl (a_sub _ _) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2332) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq ((outRange h.host he).2 hl)).elim
    go
    go to ind True by
      rfl
    refine Go.bra (q := 2340) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq trivial).elim
    refine Go.bra (q := 2342) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have sp : Arr.placeOf.addr k = 0 := null_of (n := tokens k) h rfl (by omega) (ind_ne.1 hq)
      go
      go
      go
      go
      refine Go.bra (q := 2350) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      swap
      · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
      go
      go
      refine Go.bra (q := 2357) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      swap
      · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    have hn : Arr.placeOf.addr k ≠ 0 := by intro e; rw [ind_eq, e] at hq; exact hq rfl
    refine Go.stWord h .placeOf (tok t.2.val b 5) rfl rfl rfl rfl hn (hj.trans_le hac) (fun _ => disp64 (by unfold tok; omega) (by omega)) rfl (.inl ⟨⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2350) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
    go
    go
    refine Go.bra (q := 2357) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
    exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)

set_option maxHeartbeats 4000000 in
theorem lookF6 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 6 < n) (hj : tok t.2.val b 6 < ac) (hxe : (x 6).1 < 2 ^ 32)
    (cont : Go k d t cw N 2393 m ([(1340, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1428, 1024 * b + t.2.val + 896), (1491, ind (Arr.placeOf.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (1498, ind (Arr.tokenAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2357 m ([(1340, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1428, 1024 * b + t.2.val + 896), (1467, ind (Arr.indexAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 6 (x 6) K) := by
  have ht := h.tid t
  have hN := h.host.count_lt (ac := ac)
  have hac := hac.out
  have hP := h.host.places_lt
  have hE := h.host.experts_
  have hT0 := h.host.tokens_
  have hTP := h.host.tokens_le
  have hk : 1024 * b + t.2.val + 768 < ac := by unfold tok at hj; omega
  have hX : (keepX k ac t b n x).lookup 877 = some (x 6).1 := (lookE hn8 6 hjn).1
  have hY : (keepX k ac t b n x).lookup 884 = some (x 6).2 := (lookE hn8 6 hjn).2
  have he := hxe
  have apl : Arr.placeOf.addr k + 4 * tokens k ≤ 2 ^ 64 := by
    by_cases hz : Arr.placeOf.addr k = 0
    · rw [hz]; omega
    · exact h.addr_le hz
  rw [look, ite_eq_left hj]
  by_cases hl : Local k (x 6).1
  · have hlt := hl.lt h.host
    refine Go.yes hl ?_
    go to 1024 * b + t.2.val + 768 by
      rw [a_add]; omega
    refine Go.aluTo (w := ofInt 32 (((x 6).1 : Int) - start k)) h rfl rfl (vals2 hX rfl) rfl rfl (a_sub _ _) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2366) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact ((outRange h.host he).1 hq hl).elim
    go to 0 by
      exact and_zero _
    go
    go
    go
    refine Go.bra (q := 2374) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact (hq trivial).elim
    refine Go.aluTo (w := 4 * (x 6).1) h rfl rfl (vals2 hX rfl) rfl rfl (a_shl2 (by omega)) ?_
    go
    go to 2048 + 4 * (x 6).1 by
      rw [a_add]; omega
    refine Go.ld h rfl rfl rfl (h.shAt t (v := tileVar) (by simp) (i := (x 6).1) (by change _ < 512; omega) (disp32 (b := 2048 + 4 * (x 6).1) (by omega) (by omega))) fun v => ?_
    simp only [List.headD_cons]
    refine Go.aluTo (w := (v + (x 6).2) % 2 ^ 32) h rfl rfl (vals2 rfl hY) rfl rfl (a_add _ _) ?_
    generalize hpe : (v + (x 6).2) % 2 ^ 32 = p
    have hp32 : p < 2 ^ 32 := by omega
    go
    refine Go.bra (q := 2377) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have sp : Arr.placeOf.addr k = 0 := null_of (n := tokens k) h rfl (by omega) (ind_ne.1 hq)
      go
      go
      go
      refine Go.bra (q := 2384) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have si : ¬(Arr.indexAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        go
        go
        go
        go
        refine Go.bra (q := 2393) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
        · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
          exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
        rw [ind_eq] at hq
        have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
        have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
        have ax := h.addr_le hn
        have lx : Arr.tokenAt.len k = places k := rfl
        go to 4 * p by
          exact a_wides (by omega)
        go to Arr.tokenAt.addr k + 4 * p by
          exact a_add4 (by omega)
        refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
        refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 6) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.indexAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.indexAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.indexAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.stWord h .indexAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 6) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inl ⟨hn, rfl⟩, rfl⟩) ?_
      go
      go
      go
      go
      refine Go.bra (q := 2393) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.tokenAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.tokenAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
      refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 6) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    have hn : Arr.placeOf.addr k ≠ 0 := by intro e; rw [ind_eq, e] at hq; exact hq rfl
    refine Go.stWord h .placeOf (tok t.2.val b 6) rfl rfl rfl rfl hn (hj.trans_le hac) (fun _ => disp64 (by unfold tok; omega) (by omega)) (Nat.mod_eq_of_lt hp32) (.inl ⟨⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    refine Go.bra (q := 2384) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have si : ¬(Arr.indexAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
      go
      go
      go
      go
      refine Go.bra (q := 2393) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.tokenAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.tokenAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
      refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 6) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    rw [ind_eq] at hq
    have hn : Arr.indexAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
    have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
    have ax := h.addr_le hn
    have lx : Arr.indexAt.len k = places k := rfl
    go to 4 * p by
      exact a_wides (by omega)
    go to Arr.indexAt.addr k + 4 * p by
      exact a_add4 (by omega)
    refine Go.stWord h .indexAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 6) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inl ⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2393) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    rw [ind_eq] at hq
    have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
    have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
    have ax := h.addr_le hn
    have lx : Arr.tokenAt.len k = places k := rfl
    go to 4 * p by
      exact a_wides (by omega)
    go to Arr.tokenAt.addr k + 4 * p by
      exact a_add4 (by omega)
    refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
    refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 6) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
    exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
  · refine Go.no hl ?_
    go to 1024 * b + t.2.val + 768 by
      rw [a_add]; omega
    refine Go.aluTo (w := ofInt 32 (((x 6).1 : Int) - start k)) h rfl rfl (vals2 hX rfl) rfl rfl (a_sub _ _) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2366) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq ((outRange h.host he).2 hl)).elim
    go
    go to ind True by
      rfl
    refine Go.bra (q := 2374) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq trivial).elim
    go
    refine Go.bra (q := 2377) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have sp : Arr.placeOf.addr k = 0 := null_of (n := tokens k) h rfl (by omega) (ind_ne.1 hq)
      go
      go
      go
      refine Go.bra (q := 2384) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      swap
      · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
      go
      go
      go
      go
      refine Go.bra (q := 2393) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      swap
      · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    have hn : Arr.placeOf.addr k ≠ 0 := by intro e; rw [ind_eq, e] at hq; exact hq rfl
    refine Go.stWord h .placeOf (tok t.2.val b 6) rfl rfl rfl rfl hn (hj.trans_le hac) (fun _ => disp64 (by unfold tok; omega) (by omega)) rfl (.inl ⟨⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    refine Go.bra (q := 2384) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
    go
    go
    go
    go
    refine Go.bra (q := 2393) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
    exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)

set_option maxHeartbeats 4000000 in
theorem lookF7 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 7 < n) (hj : tok t.2.val b 7 < ac) (hxe : (x 7).1 < 2 ^ 32)
    (cont : Go k d t cw N 2727 m ([] ++ keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2393 m ([(1340, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1428, 1024 * b + t.2.val + 896), (1491, ind (Arr.placeOf.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (1498, ind (Arr.tokenAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 7 (x 7) K) := by
  have ht := h.tid t
  have hN := h.host.count_lt (ac := ac)
  have hac := hac.out
  have hP := h.host.places_lt
  have hE := h.host.experts_
  have hT0 := h.host.tokens_
  have hTP := h.host.tokens_le
  have hk : 1024 * b + t.2.val + 896 < ac := by unfold tok at hj; omega
  have hX : (keepX k ac t b n x).lookup 890 = some (x 7).1 := (lookE hn8 7 hjn).1
  have hY : (keepX k ac t b n x).lookup 897 = some (x 7).2 := (lookE hn8 7 hjn).2
  have he := hxe
  have apl : Arr.placeOf.addr k + 4 * tokens k ≤ 2 ^ 64 := by
    by_cases hz : Arr.placeOf.addr k = 0
    · rw [hz]; omega
    · exact h.addr_le hz
  rw [look, ite_eq_left hj]
  by_cases hl : Local k (x 7).1
  · have hlt := hl.lt h.host
    refine Go.yes hl ?_
    refine Go.aluTo (w := ofInt 32 (((x 7).1 : Int) - start k)) h rfl rfl (vals2 hX rfl) rfl rfl (a_sub _ _) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2401) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact ((outRange h.host he).1 hq hl).elim
    go to 0 by
      exact and_zero _
    go
    go
    go
    refine Go.bra (q := 2409) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact (hq trivial).elim
    refine Go.aluTo (w := 4 * (x 7).1) h rfl rfl (vals2 hX rfl) rfl rfl (a_shl2 (by omega)) ?_
    go
    go to 2048 + 4 * (x 7).1 by
      rw [a_add]; omega
    refine Go.ld h rfl rfl rfl (h.shAt t (v := tileVar) (by simp) (i := (x 7).1) (by change _ < 512; omega) (disp32 (b := 2048 + 4 * (x 7).1) (by omega) (by omega))) fun v => ?_
    simp only [List.headD_cons]
    refine Go.aluTo (w := (v + (x 7).2) % 2 ^ 32) h rfl rfl (vals2 rfl hY) rfl rfl (a_add _ _) ?_
    generalize hpe : (v + (x 7).2) % 2 ^ 32 = p
    have hp32 : p < 2 ^ 32 := by omega
    refine Go.bra (q := 2411) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have sp : Arr.placeOf.addr k = 0 := null_of (n := tokens k) h rfl (by omega) (ind_ne.1 hq)
      go
      go
      go
      go
      refine Go.bra (q := 2419) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have si : ¬(Arr.indexAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        go
        go
        refine Go.bra (q := 2727) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
        · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
          exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
        rw [ind_eq] at hq
        have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
        have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
        have ax := h.addr_le hn
        have lx : Arr.tokenAt.len k = places k := rfl
        go to 4 * p by
          exact a_wides (by omega)
        go to Arr.tokenAt.addr k + 4 * p by
          exact a_add4 (by omega)
        refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
        refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 7) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
        refine Go.jump h rfl rfl ?_
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.indexAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.indexAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.indexAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.stWord h .indexAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 7) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inl ⟨hn, rfl⟩, rfl⟩) ?_
      go
      go
      refine Go.bra (q := 2727) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.tokenAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.tokenAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
      refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 7) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
      refine Go.jump h rfl rfl ?_
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    have hn : Arr.placeOf.addr k ≠ 0 := by intro e; rw [ind_eq, e] at hq; exact hq rfl
    refine Go.stWord h .placeOf (tok t.2.val b 7) rfl rfl rfl rfl hn (hj.trans_le hac) (fun _ => disp64 (by unfold tok; omega) (by omega)) (Nat.mod_eq_of_lt hp32) (.inl ⟨⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2419) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have si : ¬(Arr.indexAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
      go
      go
      refine Go.bra (q := 2727) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.tokenAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.tokenAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
      refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 7) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
      refine Go.jump h rfl rfl ?_
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    rw [ind_eq] at hq
    have hn : Arr.indexAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
    have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
    have ax := h.addr_le hn
    have lx : Arr.indexAt.len k = places k := rfl
    go to 4 * p by
      exact a_wides (by omega)
    go to Arr.indexAt.addr k + 4 * p by
      exact a_add4 (by omega)
    refine Go.stWord h .indexAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 7) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inl ⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    refine Go.bra (q := 2727) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    rw [ind_eq] at hq
    have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
    have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
    have ax := h.addr_le hn
    have lx : Arr.tokenAt.len k = places k := rfl
    go to 4 * p by
      exact a_wides (by omega)
    go to Arr.tokenAt.addr k + 4 * p by
      exact a_add4 (by omega)
    refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
    refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 7) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
    refine Go.jump h rfl rfl ?_
    exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
  · refine Go.no hl ?_
    refine Go.aluTo (w := ofInt 32 (((x 7).1 : Int) - start k)) h rfl rfl (vals2 hX rfl) rfl rfl (a_sub _ _) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2401) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq ((outRange h.host he).2 hl)).elim
    go
    go to ind True by
      rfl
    refine Go.bra (q := 2409) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq trivial).elim
    refine Go.bra (q := 2411) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have sp : Arr.placeOf.addr k = 0 := null_of (n := tokens k) h rfl (by omega) (ind_ne.1 hq)
      go
      go
      go
      go
      refine Go.bra (q := 2419) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      swap
      · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
      go
      go
      refine Go.bra (q := 2727) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      swap
      · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    have hn : Arr.placeOf.addr k ≠ 0 := by intro e; rw [ind_eq, e] at hq; exact hq rfl
    refine Go.stWord h .placeOf (tok t.2.val b 7) rfl rfl rfl rfl hn (hj.trans_le hac) (fun _ => disp64 (by unfold tok; omega) (by omega)) rfl (.inl ⟨⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2419) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
    go
    go
    refine Go.bra (q := 2727) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
    exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)

end Lachesis.Llama4RoutingNext
