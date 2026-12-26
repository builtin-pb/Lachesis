import Kernels.MegaMoe.OthersA

/-! # What an allocation and a free of all columns record -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {ρ : Valuation} {s s' : State} {r : Rec} {t u v : Thread k} {i j K n : Nat} {a : Access Loc Empty .thread}

/-- The allocation's accesses: the grant of all columns, in both blocks of the pair of `c`; a wait at the hand-over byte; its store; the warp's further arrival; and the wait for all 33. -/
abbrev grantA (c b : Nat) (v : Val) : Access Loc Empty .thread := ⟨[.alloc c 2], .rmw .weak (.alloc b 16) (some (.wait (.room 16))) v⟩
abbrev handA (c : Nat) (o : Cmp) (v : Val) : Access Loc Empty .thread := ⟨[.hand c], .read (.strong .relaxed .cluster) (.wait (.cmp o 8 false 0 false)) v⟩
abbrev giveA (c x : Nat) : Access Loc Empty .thread := ⟨[.hand c], .write (.strong .relaxed .cluster) x⟩
abbrev lastA (l : Loc) (v : Val) : Access Loc Empty .thread := ⟨[l], .rmw .weak .rendezvousArrive none v⟩
abbrev allA (l : Loc) (v : Val) : Access Loc Empty .thread := ⟨[l], .read .weak (.wait (.reached 33)) v⟩
/-- The free of all columns of block `i` of the pair, and the wait for it. -/
abbrev freeA (c i : Nat) (v : Val) : Access Loc Empty .thread := ⟨[.alloc c 2], .rmw .weak (.dealloc i 0 16) none v⟩
abbrev freedA (c i : Nat) (v : Val) : Access Loc Empty .thread := ⟨[.alloc c 2], .read .weak (.wait (.freed i 0 16)) v⟩

/-- The stages of the allocation's line behind the warp's meeting: a lane's, the odd block's first lane's and the even one's. -/
inductive AllocRest (t : Thread k) (l : Loc) : List (List (Ev Loc)) → Prop
  | lane (v : Val) : ln t ≠ 0 → AllocRest t l [[.acc (allA l v)]]
  | odd (v0 v1 v2 : Val) (fp : List Loc) : ln t = 0 → rk t = 1 → (∀ c n, Loc.hand c ∉ fp ∧ Loc.alloc c n ∉ fp) → AllocRest t l [[.acc (handA (ld t.1) .ne v0)], [.acc ⟨fp, .write .weak (32 * (v0.loaded 1 0 - 1))⟩], [.acc (giveA (ld t.1) 0)], [.acc (lastA l v1)], [.acc (allA l v2)]]
  | even (b : Nat) (v0 v2 v3 v4 v5 : Val) (fp cs : List Loc) (m : List (List (Ev Loc))) : ln t = 0 → rk t = 0 → (∀ c n, Loc.hand c ∉ fp ∧ Loc.alloc c n ∉ fp) → (∀ c n, Loc.hand c ∉ cs ∧ Loc.alloc c n ∉ cs ∧ sm c n ∉ cs) → ((Cond.room 16).eval v0 = some true → v0.fits b 16) → (m = [] ∨ ∃ v, m = [[.acc (handA (ld t.1) .eq v)]]) →
    AllocRest t l ([[.acc (grantA (ld t.1) b v0)], [.acc ⟨cs, .rmw .weak (.alloc b 16) none v2⟩], [.acc (handA (ld t.1) .eq v3)], [.acc (giveA (ld t.1) (b + 1))], [.acc ⟨fp, .write .weak (32 * b)⟩]] ++ m ++ [[.acc (lastA l v4)], [.acc (allA l v5)]])

theorem leads_iff (h : Setup k d C) (t : Thread k) : (env k d t).leads = true ↔ ln t = 0 := by
  unfold Env.leads
  rw [h.lanes t, decide_eq_true_eq]
  constructor
  · intro h1
    have h2 : (List.finRange 32).find? (fun k => full.testBit k.val) = some 0 := by decide +kernel
    exact (congrArg Fin.val (Option.some.inj (h2.symm.trans h1))).symm
  · intro h0
    have : (env k d t).lane = 0 := Fin.ext h0
    rw [this]; decide +kernel

theorem alloc_rest (h : Setup k d C) (N : Nx (env k d t) ρ s r s') (hv : Valid (env k d t) s r s') {a n : Src Nat} (hl : line s.pc = (none, .alloc a n)) (hn : s.val (env k d t) n = some 512) :
    ∃ x told pick rest ok, meetStep (env k d t) s (.alloc a n) x false told pick rest (some s) ok = some (r, s') ∧ AllocRest t ((env k d t).meet full s.meets) rest := by
  obtain ⟨told, pick, h1⟩ := N.step_of hl hv
  simp only [Instr.step] at h1
  replace h1 := bind_iff.1 h1; obtain ⟨n0, h2, h1⟩ := h1
  rw [hn] at h2; cases h2
  replace h1 := bind_iff.1 h1; obtain ⟨kk, h2, h1⟩ := h1
  obtain rfl : 16 = kk := Option.some.inj ((show nUnits 512 = some 16 from rfl).symm.trans h2)
  replace h1 := bind_iff.1 h1; obtain ⟨la, hla, h1⟩ := h1
  obtain rfl := h.alloc_word t hla
  replace h1 := bind_iff.1 h1; obtain ⟨x, hx, h1⟩ := h1
  replace h1 := bind_iff.1 h1; obtain ⟨ld0, hld, h1⟩ := h1
  replace h1 := bind_iff.1 h1; obtain ⟨ss, hss, h1⟩ := h1
  have hss' := hss
  have SH : Shut (fun _ => true) k d t Hd.NB := .all Hd.named t
  have SA : Shut (fun _ => true) k d t Al.NB := .all Al.named t
  rw [h.sides_eq t] at hss
  obtain ⟨rs, h2, h1⟩ := tcStep_iff h1
  refine ⟨_, told, pick, _, _, h1, ?_⟩
  have hct := h.cta t
  have hpr : (env k d t).pair = some (pairOf k.clusters t.1) := h.pair_eq t
  have hhand : (pairOf k.clusters t.1).hand = .hand (ld t.1) := by
    change Loc.hand (k.clusters.cta t.1 (k.clusters.rank t.1 - k.clusters.rank t.1 % 2)) = _
    rw [h.rank hct, show t.1.val % 2 - t.1.val % 2 % 2 = 0 by omega, h.ctaOf hct (by decide)]; rfl
  have hpe : (env k d t).peers full + 1 = 33 := by rw [h.peers t]
  have sm0 : ∀ c n, Loc.hand c ∉ ld0 ∧ Loc.alloc c n ∉ ld0 := fun c n => by
    constructor <;> intro h3
    · exact SH.bytes rfl hld _ h3 c rfl
    · exact SA.bytes rfl hld _ h3 c n rfl
  have hodd : ((env k d t).side == 1) = decide (rk t = 1) := by rw [h.side t]; rfl
  by_cases hln : ln t = 0
  swap
  · have : (env k d t).leads = false := by rw [Bool.eq_false_iff]; exact fun h3 => hln ((leads_iff h t).1 h3)
    rw [this] at h2
    obtain rfl := (Option.some.inj h2).symm
    rw [hpe]
    exact .lane _ hln
  rw [ite_eq_left ((leads_iff h t).2 hln), hodd] at h2
  simp only [hpr, Option.toList_some, List.map_cons, List.map_nil, hhand] at h2
  rw [hpe]
  by_cases hrk : rk t = 1
  · simp only [hrk, decide_true, ite_true] at h2
    obtain rfl := (Option.some.inj h2).symm
    exact .odd _ _ _ _ hln hrk sm0
  · have hrk0 : rk t = 0 := by have := rk_lt t; omega
    simp only [hrk0, show ¬(0 : Nat) = 1 by decide, decide_false, Bool.false_eq_true, ite_false] at h2
    replace h2 := bind_iff.1 h2; obtain ⟨_, h3, h2⟩ := h2
    replace h2 := bind_iff.1 h2; obtain ⟨cs, h4, h2⟩ := h2
    obtain rfl := (Option.some.inj h2).symm
    have hcs : ∀ c n, Loc.hand c ∉ cs.flatten ∧ Loc.alloc c n ∉ cs.flatten ∧ sm c n ∉ cs.flatten := fun c n => by
      have key : ∀ l ∈ cs.flatten, Hd.NB l ∧ Al.NB l ∧ NS l := fun l hl => by
        obtain ⟨row, hrow, hlr⟩ := List.mem_flatten.1 hl
        obtain ⟨c', hc, hrw⟩ := mapM_mem h4 row hrow
        obtain ⟨sp, hsp, hrw⟩ := Option.bind_eq_some_iff.1 hrw
        exact ⟨SH.tms h hss' hc (SH.span hsp) hrw l hlr, SA.tms h hss' hc (SA.span hsp) hrw l hlr, by
          obtain ⟨l0, h7, h8⟩ := mapM_mem hrw l hlr
          obtain ⟨_, -, h9⟩ := mapM_mem hsp l0 h7
          exact side_ns h hss' hc h8 (tmem_ns h9)⟩
      exact ⟨fun h5 => (key _ h5).1 c rfl, fun h5 => (key _ h5).2.1 c n rfl, fun h5 => (key _ h5).2.2 c n rfl⟩
    have hb : (Cond.room 16).eval (told.own 2) = some true → (told.own 2).fits (pick.num 0) 16 := guard_iff.1 h3
    have := AllocRest.even (t := t) (l := (env k d t).meet full s.meets) (pick.num 0) (told.own 2) (told.own 4) (told.own 7) (told.own 5) (told.own 6) ld0 cs.flatten (if pick.num 1 = 0 then [] else [[.acc (handA (ld t.1) .eq (told.own 8))]]) hln hrk0 sm0 hcs hb (by split <;> [exact .inl rfl; exact .inr ⟨_, rfl⟩])
    simpa only [List.append_assoc, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append] using this

/-- The free of the whole: the first lane frees; then a lane may wait for the pair's other block. -/
theorem dealloc_rest (h : Setup k d C) (N : Nx (env k d t) ρ s r s') (hv : Valid (env k d t) s r s') {a n : Src Nat} (hl : line s.pc = (none, .dealloc a n)) (ha : s.val (env k d t) a = some 0) (hn : s.val (env k d t) n = some 512) :
    ∃ x told pick m v2 rest ok, meetStep (env k d t) s (.dealloc a n) x false told pick rest (some s) ok = some (r, s') ∧ (m = [] ∨ m = [[.acc (freedA (ld t.1) (1 - rk t) v2)]]) ∧
      (ln t ≠ 0 ∧ rest = m ∨ ln t = 0 ∧ ∃ v0 v1 cs, (∀ c n, Loc.hand c ∉ cs ∧ Loc.alloc c n ∉ cs) ∧ rest = [.acc (freeA (ld t.1) (rk t) v0), .acc ⟨cs, .rmw .weak (.dealloc (rk t) 0 16) none v1⟩] :: m) := by
  obtain ⟨told, pick, h1⟩ := N.step_of hl hv
  simp only [Instr.step] at h1
  replace h1 := bind_iff.1 h1; obtain ⟨t0, h2, h1⟩ := h1
  rw [ha] at h2; cases h2
  replace h1 := bind_iff.1 h1; obtain ⟨n0, h2, h1⟩ := h1
  rw [hn] at h2; cases h2
  replace h1 := bind_iff.1 h1; obtain ⟨kk, h2, h1⟩ := h1
  obtain rfl : 16 = kk := Option.some.inj ((show nUnits 512 = some 16 from rfl).symm.trans h2)
  replace h1 := bind_iff.1 h1; obtain ⟨la, hla, h1⟩ := h1
  obtain rfl := h.alloc_word t hla
  have hside : (env k d t).side = rk t := h.side t
  rw [hside] at h1
  obtain ⟨rs, h2, h1⟩ := tcStep_iff h1
  refine ⟨_, told, pick, (env k d t).peerWait (.alloc (ld t.1) 2) (pick.num 0 != 0) (.freed (1 - rk t) 0 16) (told.own 4), told.own 4, _, _, h1, ?_, ?_⟩
  · unfold Env.peerWait
    split
    · right
      rfl
    · exact .inl rfl
  · by_cases hln : ln t = 0
    · right
      rw [ite_eq_left ((leads_iff h t).2 hln)] at h2
      replace h2 := bind_iff.1 h2; obtain ⟨cs, h3, h2⟩ := h2
      obtain rfl := (Option.some.inj h2).symm
      exact ⟨hln, told.own 2, told.own 3, cs, fun c n => ⟨fun h5 => (Shut.all Hd.named t).span h3 _ h5 c rfl, fun h5 => (Shut.all Al.named t).span h3 _ h5 c n rfl⟩, rfl⟩
    · left
      rw [ite_eq_right fun h3 => hln ((leads_iff h t).1 h3)] at h2
      obtain rfl := (Option.some.inj h2).symm
      exact ⟨hln, rfl⟩

theorem AllocRest.one {l : Loc} {rest : List (List (Ev Loc))} (h : AllocRest t l rest) {q : Nat} {st : List (Ev Loc)} (hq : rest[q]? = some st) : ∃ y, st = [y] := by
  have h8 := List.mem_of_getElem? hq
  cases h with
  | lane v => simp only [List.mem_cons, List.not_mem_nil, or_false] at h8; exact ⟨_, h8⟩
  | odd => simp only [List.mem_cons, List.not_mem_nil, or_false] at h8; rcases h8 with h8 | h8 | h8 | h8 | h8 <;> exact ⟨_, h8⟩
  | even b v0 v2 v3 v4 v5 fp cs m _ _ _ _ _ hm =>
    rcases hm with rfl | ⟨v, rfl⟩ <;> simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or] at h8
    · rcases h8 with (h8 | h8 | h8 | h8 | h8) | h8 | h8 <;> exact ⟨_, h8⟩
    · rcases h8 with ((h8 | h8 | h8 | h8 | h8) | h8) | h8 | h8 <;> exact ⟨_, h8⟩

/-- Stage by stage, what the even block's first lane does besides waiting for the last time. -/
theorem even_at {c : Nat} {l : Loc} {b x : Nat} {v0 v2 v3 v4 v5 : Val} {fp cs : List Loc} {m : List (List (Ev Loc))} (hm : m = [] ∨ ∃ v, m = [[.acc (handA (c) .eq v)]]) {q : Nat} {y : Access Loc Empty .thread}
    (h : ([[.acc (grantA (c) b v0)], [.acc ⟨cs, .rmw .weak (.alloc b 16) none v2⟩], [.acc (handA (c) .eq v3)], [.acc (giveA (c) (b + 1))], [.acc ⟨fp, .write .weak x⟩]] ++ m ++ [[.acc (lastA l v4)], [.acc (allA l v5)]] : List (List (Ev Loc)))[q]? = some [.acc y]) :
    q = 0 ∧ y = grantA (c) b v0 ∨ q = 1 ∧ y = ⟨cs, .rmw .weak (.alloc b 16) none v2⟩ ∨ q = 2 ∧ y = handA (c) .eq v3 ∨ q = 3 ∧ y = giveA (c) (b + 1) ∨ q = 4 ∧ y = ⟨fp, .write .weak x⟩ ∨
      (q = 5 ∧ ∃ v, y = handA (c) .eq v) ∨ 5 ≤ q ∧ (y = lastA l v4 ∨ 6 ≤ q ∧ y = allA l v5 ∧ q = m.length + 6) := by
  rcases hm with rfl | ⟨v, rfl⟩
  · match q, h with
    | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h => simp at h; simp [h]
    | q + 7, h => simp at h
  · match q, h with
    | 0, h | 1, h | 2, h | 3, h | 4, h | 6, h | 7, h => simp at h; simp [h]
    | 5, h => simp at h; exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, _, h.symm⟩)))))
    | q + 8, h => simp at h
theorem odd_at {c : Nat} {l : Loc} {v0 v1 v2 : Val} {fp : List Loc} {x : Nat} {q : Nat} {y : Access Loc Empty .thread}
    (h : ([[.acc (handA (c) .ne v0)], [.acc ⟨fp, .write .weak x⟩], [.acc (giveA (c) 0)], [.acc (lastA l v1)], [.acc (allA l v2)]] : List (List (Ev Loc)))[q]? = some [.acc y]) :
    q = 0 ∧ y = handA (c) .ne v0 ∨ q = 1 ∧ y = ⟨fp, .write .weak x⟩ ∨ q = 2 ∧ y = giveA (c) 0 ∨ q = 3 ∧ y = lastA l v1 ∨ q = 4 ∧ y = allA l v2 := by
  match q, h with
  | 0, h | 1, h | 2, h | 3, h | 4, h => simp at h; simp [h]
  | q + 5, h => simp at h

theorem alloc_lines : ((List.range len).all fun p => match (line p).2 with | .alloc .. => Nat.beq p 146 | _ => true) = true ∧ line 146 = (none, .alloc (.disp 116 32 0) (.reg 117)) ∧ rd (bankAt 146) (.reg 117) = some (.lit 512) := by decide +kernel
theorem tm_lines : ((List.range len).all fun p => match (line p).2 with | .alloc .. => Nat.beq p 146 | .dealloc .. => Nat.beq p 5399 | .relinquish => false | _ => true) = true ∧ line 5399 = (none, .dealloc (.reg 4922) (.reg 4923)) ∧ rd (bankAt 5399) (.reg 4922) = some (.lit 0) ∧ rd (bankAt 5399) (.reg 4923) = some (.lit 512) := by decide +kernel

namespace World
theorem at146 {t : Thread k} {i : Nat} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hpc : W.pc t i = 146) : line (W.st t i).pc = (none, .alloc (.disp 116 32 0) (.reg 117)) ∧ (W.st t i).val (env k d t) (.reg 117) = some 512 := by
  have N := W.nx hr
  refine ⟨(congrArg line hpc).trans alloc_lines.2.1, ?_⟩
  exact rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 146 from hpc]; exact alloc_lines.2.2)

theorem at5399 {i : Nat} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hpc : W.pc t i = 5399) : line (W.st t i).pc = (none, .dealloc (.reg 4922) (.reg 4923)) ∧ (W.st t i).val (env k d t) (.reg 4922) = some 0 ∧ (W.st t i).val (env k d t) (.reg 4923) = some 512 := by
  have N := W.nx hr
  obtain ⟨-, h1, h2, h3⟩ := tm_lines
  exact ⟨(congrArg line hpc).trans h1, rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 5399 from hpc]; exact h2), rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 5399 from hpc]; exact h3)⟩

/-- An event of the allocation's line, elsewhere than at its warp's meeting; the stages before it are done. -/
theorem alloc_ev {e : W.E} {b : Access Loc Empty .thread} (he : W.H.ev e = .own t (t, i) j (.acc b)) (hpc : W.pc t i = 146) (hb : ∀ c w μ m, b.fp ≠ [.meet c w μ m]) :
    ∃ rest j', AllocRest t (.meet t.1 (wp t) full (W.st t i).meets) rest ∧ j = j' + 2 ∧ rest[j']? = some [Ev.acc b] ∧ ∀ {q : Nat} {y : Ev Loc}, q < j' → rest[q]? = some [y] → ∃ g, W.H.ev g = .own t (t, i) (q + 2) y := by
  obtain ⟨i', m, rc, h1, hr, hm⟩ := own_pos he
  cases h1
  obtain ⟨hl, hn⟩ := at146 hr hpc
  have N := W.nx hr
  obtain ⟨x, told, pick, rest, ok, h1, h2⟩ := alloc_rest W.set N (valid_of_ev he (by simp) hr) hl hn
  rcases meet_stages h1 hm with h3 | ⟨h3, h4⟩
  · exact absurd h3 (hb _ _ _ _)
  · obtain ⟨st, h5, h6⟩ := Option.bind_eq_some_iff.1 h4
    obtain ⟨y, rfl⟩ := h2.one h5
    refine ⟨rest, j - 2, h2, by omega, ?_, fun {q y} hq hy => ?_⟩
    · rw [h5]
      rcases m with _ | m
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at h6; rw [h6]
      · simp at h6
    · rcases meet_two (by fullmask) h1 with ⟨l2, h7⟩ | h7
      · refine W.back he (.inr ⟨rfl, by omega⟩) ((own_of hr).2 ?_ : ownAt W.runs t i (q + 2) 0 = some y)
        rw [h7, show (syncEvs (env k d t) (W.st t i) full x false told ++ (rest ++ l2))[q + 2]? = (rest ++ l2)[q]? from rfl, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hy).1, hy]; rfl
      · exfalso
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
        rw [h7] at hm; simp at hm

/-- **Whoever touches an allocator's word** is at the allocation or at the free. -/
theorem alloc_touch (W : World k d C) {e : W.E} {c n : Nat} (hl : W.H.In e (.alloc c n)) (hi : ¬W.H.IsInit e) (hw : W.H.Writes e) : ∃ (t : Thread k) (i j : Nat) (b : Access Loc Empty .thread), W.H.ev e = .own t (t, i) j (.acc b) ∧ (W.pc t i = 146 ∨ W.pc t i = 5399) := by
  have other : ∀ {t : Thread k} {i : Nat}, i < (W.runs t).length → ¬(W.pc t i = 146 ∨ W.pc t i = 5399) → ∀ g i', line (W.st t i).pc = (g, i') → takes i' = false := fun {t i} hi hpc g i' h => by
    have := List.all_eq_true.1 tm_lines.1 _ (List.mem_range.2 ((W.way t).pc_lt hi))
    rw [h] at this
    cases i' <;> first | rfl | (exfalso; cases this; done) | (exfalso; rw [Nat.beq_eq] at this; exact hpc (.inl this)) | (exfalso; rw [Nat.beq_eq] at this; exact hpc (.inr this))
  cases hev : W.H.ev e with
  | init l' v => exact absurd ⟨_, _, hev⟩ hi
  | own t r j x =>
    obtain ⟨i, m, rc, rfl, hr, hx⟩ := own_pos hev
    cases x with
    | acc b =>
      refine ⟨t, i, j, b, rfl, ?_⟩
      by_contra hpc
      have hin : Loc.alloc c n ∈ b.fp := by simp only [Exec.In, Exec.fp, hev] at hl; exact hl
      obtain ⟨st, h5, h6⟩ := Option.bind_eq_some_iff.1 hx
      rcases (Al.footB W.set rfl (other (List.getElem?_eq_some_iff.1 hr).1 hpc _ _ rfl) (valid_of_ev hev (by simp) hr)).2 st (List.mem_of_getElem? h5) b (List.mem_of_getElem? h6) with h | h
      · rw [h] at hin; cases List.mem_singleton.1 hin
      · exact h _ hin c n rfl
    | _ => simp [Exec.Writes, Exec.acc?, hev] at hw
  | unit i0 b =>
    exfalso
    obtain ⟨t, i, u, j, rc, b0, x, hr, h3, h4, h5, h6, h7, h8, h9, -⟩ := unit_pos hev
    obtain ⟨un, h10, h11⟩ := Option.bind_eq_some_iff.1 h3
    have N := W.nx hr
    have hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1)) := by
      rcases N.next with hv | hf
      · exact hv
      · rw [(N.fails rfl hf).1] at h10; simp at h10
    have hin : Loc.alloc c n ∈ b0.fp := by simp only [Exec.In, Exec.fp, hev] at hl; rw [← h6]; exact hl
    by_cases hpc : W.pc t i = 146 ∨ W.pc t i = 5399
    · have hu : rc.unit = [] := by
        rcases hpc with hpc | hpc
        · obtain ⟨g1, g2⟩ := at146 hr hpc
          obtain ⟨_, _, _, _, _, h, -⟩ := alloc_rest W.set N hv g1 g2
          exact meet_unit h
        · obtain ⟨g1, g2, g3⟩ := at5399 hr hpc
          obtain ⟨_, _, _, _, _, _, _, h, -⟩ := dealloc_rest W.set N hv g1 g2 g3
          exact meet_unit h
      rw [hu] at h10; simp at h10
    · exact (Al.footB W.set rfl (other (List.getElem?_eq_some_iff.1 hr).1 hpc _ _ rfl) hv).1 un (List.mem_of_getElem? h10) b0 (List.mem_of_getElem? h11) _ hin c n rfl

/-- **Who writes an allocator's word**: the grant of the pair's first block, or the free of its own. -/
theorem alloc_giver {e : W.E} {c n : Nat} (hl : W.H.In e (.alloc c n)) (hi : ¬W.H.IsInit e) (hw : W.H.Writes e) :
    ∃ (t : Thread k) (i j : Nat) (b : Access Loc Empty .thread), W.H.ev e = .own t (t, i) j (.acc b) ∧ i < (W.runs t).length ∧ ln t = 0 ∧ c = ld t.1 ∧ n = 2 ∧ j = 2 ∧
      (W.pc t i = 146 ∧ rk t = 0 ∧ (∃ u v, b = grantA c u v) ∨ W.pc t i = 5399 ∧ ∃ v, b = freeA c (rk t) v) := by
  obtain ⟨t, i, j, b, he, hpc⟩ := alloc_touch W hl hi hw
  have hin : Loc.alloc c n ∈ b.fp := by simp only [Exec.In, Exec.fp, he] at hl; exact hl
  have hbw : b.op.writes = true := by obtain ⟨fp, op⟩ := b; simp only [Exec.Writes, Exec.acc?, he] at hw; cases op <;> simp [Op.writes, Op.mapR] at hw ⊢
  have hne : ∀ c w μ m, b.fp ≠ [.meet c w μ m] := fun c w μ m h => by rw [h] at hin; cases List.mem_singleton.1 hin
  obtain ⟨i', m0, rc, h1, hr, hm0⟩ := own_pos he
  cases h1
  have hlt := (List.getElem?_eq_some_iff.1 hr).1
  refine ⟨t, i, j, b, he, hlt, ?_⟩
  rcases hpc with hpc | hpc
  · obtain ⟨rest, j', h1, rfl, h2, -⟩ := alloc_ev he hpc hne
    cases h1 with
    | lane v hn =>
      exfalso
      match j', h2 with
      | 0, h2 => simp at h2; subst h2; cases hbw
      | q + 1, h2 => simp at h2
    | odd v0 v1 v2 fp h0 hr hfp =>
      exfalso
      rcases odd_at h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases hbw
      · exact absurd hin (hfp c n).2
      · simp at hin
      · simp at hin
      · simp at hin
    | even b' v0 v2 v3 v4 v5 fp cs m h0 hr hfp hcs hb hm =>
      rcases even_at hm h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, v, rfl⟩ | ⟨-, rfl | ⟨-, rfl, -⟩⟩
      · obtain ⟨rfl, rfl⟩ : c = ld t.1 ∧ n = 2 := by simpa using hin
        exact ⟨h0, rfl, rfl, rfl, .inl ⟨hpc, hr, _, _, rfl⟩⟩
      · exact absurd hin (hcs c n).2.1
      · cases hbw
      · simp at hin
      · exact absurd hin (hfp c n).2
      · cases hbw
      · simp at hin
      · simp at hin
  · obtain ⟨hl', ha, hn⟩ := at5399 hr hpc
    obtain ⟨x, told, pick, m, v2, rest, ok, h1, hm, h2⟩ := dealloc_rest W.set (W.nx hr) (valid_of_ev he (by simp) hr) hl' ha hn
    rcases meet_stages h1 hm0 with h3 | ⟨h3, h4⟩
    · exact absurd h3 (hne _ _ _ _)
    obtain ⟨st, h5, h6⟩ := Option.bind_eq_some_iff.1 h4
    have h6 := List.mem_of_getElem? h6
    have wait : st ∈ m → False := fun h7 => by
      rcases hm with rfl | rfl
      · cases h7
      · rw [List.mem_singleton.1 h7] at h6
        simp only [List.mem_singleton, Ev.acc.injEq] at h6; subst h6; cases hbw
    rcases h2 with ⟨-, rfl⟩ | ⟨h0, v0, v1, cs, hcs, rfl⟩
    · exact (wait (List.mem_of_getElem? h5)).elim
    · cases hj : j - 2 with
      | zero =>
        rw [hj] at h5
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h5; subst h5
        simp only [List.mem_cons, Ev.acc.injEq, List.not_mem_nil, or_false] at h6
        rcases h6 with rfl | rfl
        · obtain ⟨rfl, rfl⟩ : c = ld t.1 ∧ n = 2 := by simpa using hin
          exact ⟨h0, rfl, rfl, by omega, .inr ⟨hpc, _, rfl⟩⟩
        · exact absurd hin (hcs c n).2
      | succ q => rw [hj] at h5; exact (wait (List.mem_of_getElem? (by simpa using h5))).elim
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.alloc_giver
