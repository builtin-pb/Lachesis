import Kernels.MegaMoeEightGpus.Scan
import Kernels.MegaMoeEightGpus.Record

/-! # A thread's states, and the numbers that its registers are terms of -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow

def orElse' (o : Option Cut) (b : Bk) : Bk := match o with | some B => B.bank | none => b

/-- The bank at line `p`. -/
def bankAt : Nat → Bk
  | 0 => orElse' (cutOf 0) []
  | p + 1 => orElse' (cutOf (p + 1)) (evolve p (bankAt p))

/-- The registers that may be unset at line `p`, but for those that its block has written. -/
def mayAt : Nat → May
  | 0 => match cutOf 0 with | some B => B.may | none => []
  | p + 1 => match cutOf (p + 1) with | some B => B.may | none => mayAt p

/-- The valuation on entering line `q` in state `s`: a block's own numbers are its registers'. -/
def enter (q : Nat) (s : State) (ρ : Valuation) : Valuation := fun v => match cutOf q with
  | some B => bif owns B v then ((regOf v B.all).bind s.regs).getD 0 else ρ v
  | none => ρ v

variable {e : Env Nat Loc} {ρ : Valuation} {b : Bk} {s s' : State} {r : Rec} {p : Nat}

theorem mem_of_look : ∀ {b : Bk} {x : Nat} {t : Term}, look b x = some t → (x, t) ∈ b
  | [], _, _, h => by cases h
  | (y, u) :: b, x, t, h => by
    rw [look_cons] at h
    split at h
    · rename_i he; cases h; subst he; exact .head _
    · exact .tail _ (mem_of_look h)

/-! ## Terms made of terms -/

theorem mapM_somes : ∀ ts : List Term, (ts.map some).mapM id = some ts
  | [] => rfl
  | t :: ts => by rw [List.map_cons, List.mapM_cons, mapM_somes ts]; rfl

theorem mapM_back {α β : Type} {f : α → Option β} : ∀ {l : List α} {bs : List β}, l.mapM f = some bs → ∀ x ∈ bs, ∃ a ∈ l, f a = some x
  | [], bs, h, x, hx => by cases h; cases hx
  | a :: l, bs, h, x, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, h1, ys, h2, rfl⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨a, .head _, h1⟩
    · obtain ⟨c, hc, h3⟩ := mapM_back h2 x hx; exact ⟨c, .tail _ hc, h3⟩

theorem compute_avoids {lo hi : Nat} {o : AluOp} {ts : List Term} {t : Term} (h : ∀ u ∈ ts, u.avoids lo hi = true) (ht : compute id o (ts.map some) = some t) : t.avoids lo hi = true := by
  unfold compute at ht
  rw [mapM_somes] at ht
  simp only [Option.bind_eq_bind, Option.bind_some] at ht
  split at ht
  · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ht
    obtain ⟨-, -, rfl⟩ := ht; rfl
  · obtain ⟨-, -, ht⟩ := Option.bind_eq_some_iff.1 ht
    split at ht
    · cases ht; simpa [Term.avoids] using h
    · cases ht; simpa [Term.avoids, and_assoc] using h
    · cases ht; simpa [Term.avoids, and_assoc] using h
    · cases ht

theorem rd_avoids {lo hi : Nat} (h0 : 5 ≤ lo) (h : Clear lo hi b) {a : Src Nat} {t : Term} (ht : rd b a = some t) : t.avoids lo hi = true := by
  cases a with
  | reg x => exact h x t ht
  | imm => cases ht; rfl
  | shared n => 
    simp only [rd] at ht
    cases hn : Nat.blt n (2 ^ 32) <;> rw [hn] at ht <;> cases ht
    simp only [Term.avoids, blt_dec, Bool.or_eq_true, decide_eq_true_eq]; omega
  | disp x w k =>
    simp only [rd, Option.map_eq_some_iff] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    have := h x u hu
    cases u <;> first | rfl | exact this

theorem ans_avoids {k hi : Nat} (hk : k < 8) : (Term.var (ans p k)).avoids (ans (p + 1) 0) hi = true := by
  simp only [Term.avoids, blt_dec, Bool.or_eq_true, decide_eq_true_eq]; unfold ans; omega

theorem Clear.mono {lo lo' hi : Nat} (h : Clear lo hi b) (hl : lo ≤ lo') : Clear lo' hi b := by
  have key : ∀ t : Term, t.avoids lo hi = true → t.avoids lo' hi = true := by
    intro t
    induction t <;> simp_all [Term.avoids, blt_dec, ble_dec]
    omega
  exact fun x t hx => key t (h x t hx)

theorem Clear.append {a : Bk} {lo hi : Nat} (h : Clear lo hi b) (ha : ∀ x t, look a x = some t → t.avoids lo hi = true) : Clear lo hi (a ++ b) := by
  intro x t hx
  rw [look_append] at hx
  cases h' : look a x with
  | some u => rw [h'] at hx; cases hx; exact ha x _ h'
  | none => rw [h'] at hx; exact h x t hx

theorem evolve_clear {hi : Nat} (h : Clear (ans p 0) hi b) (hok : lineOk p b = true) : Clear (ans (p + 1) 0) hi (evolve p b) := by
  have h' := h.mono (lo' := ans (p + 1) 0) (by unfold ans; omega)
  have h5 : 5 ≤ ans (p + 1) 0 := by unfold ans; omega
  have hds : (Instr.dsts (line p).2).length ≤ 8 := by
    unfold lineOk at hok; generalize line p = l at hok ⊢; obtain ⟨g, i⟩ := l
    simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at hok; exact hok.1.2
  have hT : Clear (ans (p + 1) 0) hi (told p (Instr.dsts (line p).2) ++ b) := h'.append fun x t ht => by
    obtain ⟨i, h1, rfl⟩ := told_look ht
    rw [Nat.zero_add]
    exact ans_avoids (by have := (List.getElem?_eq_some_iff.1 h1).1; omega)
  unfold evolve
  generalize line p = l at hT ⊢
  split
  · split
    · rename_i o d xs ts hts
      intro x t hx
      rw [look_cons] at hx
      split at hx
      · cases hx
        unfold comp
        split
        · rename_i t ht
          split
          · refine compute_avoids (fun u hu => ?_) ht
            obtain ⟨a, -, ha⟩ := mapM_back hts u hu
            exact rd_avoids h5 h' ha
          · exact ans_avoids (by decide)
        · exact ans_avoids (by decide)
      · exact h' x t hx
    · exact h'
  · split
    · rename_i t ht
      refine h'.append fun x u hu => ?_
      obtain ⟨i, -, rfl⟩ := unpack_look hu
      have := rd_avoids h5 h' ht
      exact this
    · exact h'
  · exact hT

/-! ## Lines and states -/

/-- What the check has shown of line `p`. -/
structure Fine (p : Nat) : Prop where
  lt : p < len
  ok : lineOk p (bankAt p) = true
  clear : Clear (ans p 0) (ans p 8) (bankAt p)
  may : ∀ x t l, (x, t, l) ∈ mayAt p → t.avoids (ans p 0) (ans p 8) = true ∧ l.1.avoids (ans p 0) (ans p 8) = true

/-- Line `p` lies on a block that the check has run. -/
def OnBlock (p : Nat) : Prop := ∃ f stop, scan (mayAt p) f p (bankAt p) stop = true ∧ Clear (ans p 0) (ans stop 8) (bankAt p) ∧
  ∀ x t l, (x, t, l) ∈ mayAt p → t.avoids (ans p 0) (ans stop 8) = true ∧ l.1.avoids (ans p 0) (ans stop 8) = true

theorem scan_cases {m : May} {f stop : Nat} (h : scan m f p b stop = true) : ∃ g, f = g + 1 ∧ p ≤ stop ∧ p < len ∧ lineOk p b = true ∧ ∀ q ∈ Warp.succs p (line p).1 (line p).2,
    (∃ B, cutOf q = some B ∧ q < len ∧ edgeOk (evolve p b) m ((fact p q b).map Lit.norm) B = true) ∨ cutOf q = none ∧ q = p + 1 ∧ scan m g q (evolve p b) stop = true := by
  cases f with
  | zero => cases h
  | succ g =>
    simp only [scan, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, List.all_eq_true] at h
    refine ⟨g, rfl, h.1.1.1, h.1.1.2, h.1.2, fun q hq => ?_⟩
    have := h.2 q hq
    cases hc : cutOf q with
    | some B => rw [hc] at this; exact .inl ⟨B, rfl, by simpa using this⟩
    | none => rw [hc] at this; exact .inr ⟨rfl, by simpa [beq_dec] using this⟩

theorem avoids_mono {lo lo' hi hi' : Nat} (hl : lo ≤ lo') (hh : hi' ≤ hi) : ∀ t : Term, t.avoids lo hi = true → t.avoids lo' hi' = true := by
  intro t
  induction t <;> simp_all [Term.avoids, blt_dec, ble_dec]
  omega

theorem OnBlock.fine (h : OnBlock p) : Fine p := by
  obtain ⟨f, stop, h, hc, hm⟩ := h
  obtain ⟨g, -, h1, h2, h3, -⟩ := scan_cases h
  have hle : ans p 8 ≤ ans stop 8 := by unfold ans; omega
  exact ⟨h2, h3, fun x t hx => avoids_mono le_rfl hle t (hc x t hx), fun x t l hx => ⟨avoids_mono le_rfl hle t (hm x t l hx).1, avoids_mono le_rfl hle _ (hm x t l hx).2⟩⟩

theorem bankAt_cut {B : Cut} (h : cutOf p = some B) : bankAt p = B.bank := by cases p <;> simp only [bankAt, h, orElse']
theorem bankAt_next (h : cutOf (p + 1) = none) : bankAt (p + 1) = evolve p (bankAt p) := by simp only [bankAt, h, orElse']
theorem mayAt_cut {B : Cut} (h : cutOf p = some B) : mayAt p = B.may := by cases p <;> simp only [mayAt, h]
theorem mayAt_next (h : cutOf (p + 1) = none) : mayAt (p + 1) = mayAt p := by simp only [mayAt, h]

theorem bank_all {B : Cut} {x : Nat} {t : Term} (h : (x, t) ∈ B.bank) : (x, t) ∈ B.all := List.mem_append_left _ h
theorem may_all {B : Cut} {x : Nat} {t : Term} {l : Lit} (h : (x, t, l) ∈ B.may) : (x, t) ∈ B.all := List.mem_append_right _ (List.mem_map.2 ⟨_, h, rfl⟩)

/-- What the check of a block says of its registers. -/
theorem cut_all {B : Cut} (h : cutOk B = true) : (100000 ≤ B.lo ∧ ans B.stop 8 ≤ B.lo) ∧
    (∀ x t, (x, t) ∈ B.all → t.avoids (ans B.pc 0) (ans B.stop 8) = true ∧ ((∃ v, t = .var v ∧ owns B v = true ∧ regOf v B.all = some x) ∨ t.avoids B.lo B.hi = true ∧ ∀ v, t = .var v → owns B v = false)) ∧
    (∀ x t l, (x, t, l) ∈ B.may → l.1.avoids (ans B.pc 0) (ans B.stop 8) = true) ∧ scan B.may 400 B.pc B.bank B.stop = true := by
  simp only [cutOk, Bool.and_eq_true, ble_dec, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, fun x t hx => ⟨(h2 (x, t) hx).1, ?_⟩, fun x t l hx => h3 (x, t, l) hx, h4⟩
  have h5 := (h2 (x, t) hx).2
  cases t with
  | var v =>
    cases ho : owns B v with
    | true =>
      simp only [ho, Bool.cond_true] at h5
      split at h5
      · rename_i y hy
        obtain rfl : x = y := by simpa [beq_dec] using h5
        exact .inl ⟨v, rfl, ho, hy⟩
      · cases h5
    | false =>
      refine .inr ⟨?_, fun w hw => by cases hw; exact ho⟩
      simp only [owns, ble_dec, blt_dec, Bool.and_eq_false_iff, decide_eq_false_iff_not] at ho
      simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; omega
  | _ => exact .inr ⟨h5, nofun⟩

theorem onBlock_cut {B : Cut} (hp : p < len) (h : cutOf p = some B) : OnBlock p := by
  obtain ⟨h1, h2⟩ := head_ok hp h
  subst h1
  obtain ⟨-, h3, h4, h5⟩ := cut_all h2
  refine ⟨400, B.stop, by rw [bankAt_cut h, mayAt_cut h]; exact h5, fun x t hx => ?_, fun x t l hx => ?_⟩
  · rw [bankAt_cut h] at hx; exact (h3 x t (bank_all (mem_of_look hx))).1
  · rw [mayAt_cut h] at hx; exact ⟨(h3 x t (may_all hx)).1, h4 x t l hx⟩

/-- A way from a line on a block to the next. -/
theorem OnBlock.next (h : OnBlock p) {q : Nat} (hq : q ∈ Warp.succs p (line p).1 (line p).2) : OnBlock q ∧ q < len ∧ ((∃ B, cutOf q = some B ∧ edgeOk (evolve p (bankAt p)) (mayAt p) ((fact p q (bankAt p)).map Lit.norm) B = true) ∨ cutOf q = none ∧ q = p + 1) := by
  obtain ⟨f, stop, h, hc, hm⟩ := h
  obtain ⟨g, -, h1, h2, h3, h4⟩ := scan_cases h
  rcases h4 q hq with ⟨B, hB, hl, he⟩ | ⟨hn, rfl, hs⟩
  · exact ⟨onBlock_cut hl hB, hl, .inl ⟨B, hB, he⟩⟩
  · rw [← bankAt_next hn] at hs
    obtain ⟨_, -, -, hl, -⟩ := scan_cases hs
    have ha : ans p 0 ≤ ans (p + 1) 0 := by unfold ans; omega
    exact ⟨⟨g, stop, by rw [mayAt_next hn]; exact hs, by rw [bankAt_next hn]; exact evolve_clear hc h3,
      fun x t l hx => by rw [mayAt_next hn] at hx; exact ⟨avoids_mono ha le_rfl t (hm x t l hx).1, avoids_mono ha le_rfl _ (hm x t l hx).2⟩⟩, hl, .inr ⟨hn, rfl⟩⟩

/-- The two lines at which a thread begins: the text's first, and the wait for the launches before. -/
theorem first_cut : ∀ q, q = 0 ∨ q = 6503 → ∃ B, cutOf q = some B ∧ B.may = [] ∧ (B.bank.all fun (y, u) => sameT u (.var y) && Nat.blt y 4) = true := by
  have h (q : Nat) (h : ((cutOf q).any fun B => B.may.isEmpty && B.bank.all fun (y, u) => sameT u (.var y) && Nat.blt y 4) = true) : ∃ B, cutOf q = some B ∧ B.may = [] ∧ (B.bank.all fun (y, u) => sameT u (.var y) && Nat.blt y 4) = true := by
    cases hc : cutOf q with
    | none => rw [hc] at h; cases h
    | some B =>
      rw [hc] at h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 (show (B.may.isEmpty && _) = true from h)
      exact ⟨B, rfl, List.isEmpty_iff.1 h1, h2⟩
  rintro q (rfl | rfl)
  · exact h 0 (by decide +kernel)
  · exact h 6503 (by decide +kernel)

/-! ## The code of a thread -/

theorem Text.cases (h : Text e) : e.code.length = 6503 ∧ e.entry = 0 ∨ e.code.length = 6505 ∧ e.entry = 6503 := by
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact .inl ⟨by rw [h, List.length_map, List.length_range], h'⟩
  · exact .inr ⟨by rw [h, List.length_map, List.length_range], h'⟩
theorem Text.le (h : Text e) : e.code.length ≤ len := by rcases h.cases with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> decide
theorem Text.start_lt (h : Text e) : e.entry < e.code.length := by rcases h.cases with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> decide
/-- Line `p` of a thread's code is the text's. -/
theorem Text.at (h : Text e) (hp : p < e.code.length) : e.code[p]? = some (line p) := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h, List.length_map, List.length_range] at hp <;> rw [h, List.getElem?_map, List.getElem?_range hp] <;> rfl

theorem succs_in : ((List.range 6503).all fun p => (Warp.succs p (line p).1 (line p).2).all (Nat.blt · 6503)) = true := by decide +kernel

theorem Text.succ (h : Text e) (hp : p < e.code.length) {q : Nat} (hq : q ∈ Warp.succs p (line p).1 (line p).2) (hl : q < len) : q < e.code.length := by
  rcases h.cases with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h] at hp ⊢
    simpa [blt_dec] using List.all_eq_true.1 (List.all_eq_true.1 succs_in p (List.mem_range.2 hp)) q hq
  · rw [h]; exact hl

/-- Past the end, or at a line whose bank holds. -/
def Inv (e : Env Nat Loc) (ρ : Valuation) (s : State) : Prop := s.pc = e.code.length ∨ s.pc < e.code.length ∧ OnBlock s.pc ∧ Has ρ (bankAt s.pc) s ∧ HasM ρ (bankAt s.pc) (mayAt s.pc) s

theorem takes_cases {B : Cut} {u : Term} : ∀ {t : Term}, takes B u t = true → (∃ v, t = .var v ∧ owns B v = true) ∨ u = t
  | .var v, h => by
    simp only [takes, Bool.or_eq_true] at h
    exact h.imp (fun h => ⟨v, rfl, h⟩) sameT_eq
  | .lit _, h | .unary .., h | .binary .., h | .ternary .., h | .part .., h | .disp .., h => .inr (sameT_eq h)

theorem sameL_eq {a b : Lit} (h : sameL a b = true) : a = b := by
  simp only [sameL, Bool.and_eq_true, beq_iff_eq] at h
  exact Prod.ext (sameT_eq h.1) h.2

theorem find_mem : ∀ {m : May} {x : Nat} {t : Term} {l : Lit}, find m x = some (t, l) → (x, t, l) ∈ m
  | [], _, _, _, h => by cases h
  | (y, u, k) :: m, x, t, l, h => by
    simp only [find, beq_dec] at h
    by_cases hy : y = x
    · subst hy; simp at h; obtain ⟨rfl, rfl⟩ := h; exact .head _
    · simp [hy] at h; exact .tail _ (find_mem h)

theorem never_not {f : Option Lit} {l : Lit} (hf : ∀ g, f = some g → g.Holds ρ) (h : never f l = true) : ¬ l.Holds ρ := by
  obtain ⟨t, p⟩ := l
  have key (h : (f.any fun g => sameT g.1 t && (g.2 != p)) = true) : ¬ Lit.Holds ρ (t, p) := by
    cases f with
    | none => cases h
    | some g =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 (show (sameT g.1 t && (g.2 != p)) = true from h)
      have := hf g rfl
      intro hl
      unfold Lit.Holds at this hl
      rw [sameT_eq h1] at this
      exact (bne_iff_ne.1 h2) (this.symm.trans hl)
  cases t with
  | lit n =>
    simp only [never, beq_dec] at h
    simp only [Lit.Holds, Term.eval]
    by_cases hn : n = 0 <;> simp_all
  | _ => exact key h

section
variable {q : Nat} {B : Cut}
theorem enter_own {v x : Nat} (hB : cutOf q = some B) (ho : owns B v = true) (hr : regOf v B.all = some x) : enter q s ρ v = (s.regs x).getD 0 := by
  simp only [enter, hB, ho, Bool.cond_true, hr, Option.bind_some]
theorem enter_same (hB : cutOf q = some B) {t : Term} (h : t.avoids B.lo B.hi = true) : t.eval (enter q s ρ) = t.eval ρ := by
  refine eval_avoids (lo := B.lo) (hi := B.hi) (ρ' := enter q s ρ) (ρ := ρ) (fun v hv => ?_) t h
  simp only [enter, hB, owns, ble_dec, blt_dec]
  rw [show (decide (B.lo ≤ v) && decide (v < B.hi)) = false by simp; omega]; rfl

theorem pull_eval (hB : cutOf q = some B) (h : Has ρ b s) : ∀ {t u : Term}, pull B b t = some u → t.eval (enter q s ρ) = u.eval ρ
  | .lit _, _, hu => by cases hu; rfl
  | .var v, u, hu => by
    simp only [pull] at hu
    cases ho : owns B v with
    | true =>
      simp only [ho, Bool.cond_true, Option.bind_eq_some_iff] at hu
      obtain ⟨y, hy, hu⟩ := hu
      show enter q s ρ v = _
      rw [enter_own hB ho hy, h hu]; rfl
    | false =>
      simp only [ho, Bool.cond_false, Option.some.injEq] at hu
      subst hu
      show enter q s ρ v = ρ v
      simp only [enter, hB, ho, Bool.cond_false]
  | .unary o x, u, hu => by
    simp only [pull, Option.map_eq_some_iff] at hu
    obtain ⟨a, ha, rfl⟩ := hu
    simp only [Term.eval, pull_eval hB h ha]
  | .binary o x y, u, hu => by
    simp only [pull, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hu
    obtain ⟨a, ha, c, hc, rfl⟩ := hu
    simp only [Term.eval, pull_eval hB h ha, pull_eval hB h hc]
  | .ternary o x y z, u, hu => by
    simp only [pull, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hu
    obtain ⟨a, ha, c, hc, d, hd, rfl⟩ := hu
    simp only [Term.eval, pull_eval hB h ha, pull_eval hB h hc, pull_eval hB h hd]
  | .part x l w, u, hu => by
    simp only [pull, Option.map_eq_some_iff] at hu
    obtain ⟨a, ha, rfl⟩ := hu
    simp only [Term.eval, pull_eval hB h ha]
  | .disp x w k, u, hu => by
    simp only [pull, Option.map_eq_some_iff] at hu
    obtain ⟨a, ha, rfl⟩ := hu
    simp only [Term.eval, pull_eval hB h ha]

/-- **On entering a block** its bank holds. -/
theorem enter_has {m : May} {f : Option Lit} (hq : q < len) (h : Has ρ b s) (hm : HasM ρ b m s) (hf : ∀ g, f = some g → g.Holds ρ) (hB : cutOf q = some B) (he : edgeOk b m f B = true) :
    Has (enter q s ρ) B.bank s ∧ HasM (enter q s ρ) B.bank B.may s := by
  obtain ⟨-, h2⟩ := head_ok hq hB
  obtain ⟨-, h3, -, -⟩ := cut_all h2
  simp only [edgeOk, Bool.and_eq_true, List.all_eq_true] at he
  -- a register's value, from its value on the way
  have val {x : Nat} {t u : Term} (hx : (x, t) ∈ B.all) (ht : takes B u t = true) (hu : (s.regs x).getD 0 = u.eval ρ) : (s.regs x).getD 0 = t.eval (enter q s ρ) := by
    rcases (h3 x t hx).2 with ⟨v, rfl, ho, hr⟩ | ⟨ha, ho⟩
    · exact (enter_own hB ho hr).symm
    · rcases takes_cases ht with ⟨v, rfl, ho'⟩ | rfl
      · rw [ho v rfl] at ho'; cases ho'
      · rw [hu, enter_same hB ha]
  have sure {x : Nat} {v : Nat} (h1 : (s.regs x).isSome) (h2 : (s.regs x).getD 0 = v) : s.regs x = some v := by
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 h1; rw [hn] at h2 ⊢; exact congrArg some h2
  constructor
  · intro x t hx
    have hx := mem_of_look hx
    have h1 := he.1 (x, t) hx
    cases hu : look b x with
    | some u =>
      simp only [hu] at h1
      have h4 := h hu
      exact sure (by rw [h4]; rfl) (val (bank_all hx) h1 (by rw [h4]; rfl))
    | none =>
      simp only [hu] at h1
      split at h1
      · rename_i u l hl
        obtain ⟨h5, h6⟩ := Bool.and_eq_true_iff.1 h1
        obtain ⟨h7, h8⟩ := hm x u l (find_mem hl) hu
        cases f with
        | none => cases h6
        | some g => exact sure (h8 (sameL_eq (show sameL g l = true from h6) ▸ hf g rfl)) (val (bank_all hx) h5 h7)
      · cases h1
  · intro x t l hx _
    have h1 := he.2 (x, t, l) hx
    cases hu : look b x with
    | some u =>
      simp only [hu] at h1
      have h4 := h hu
      exact ⟨val (may_all hx) h1 (by rw [h4]; rfl), fun _ => by rw [h4]; rfl⟩
    | none =>
      simp only [hu] at h1
      split at h1
      · cases h1
      · rename_i l' hl
        obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hl
        have hold : l.Holds (enter q s ρ) → (Lit.norm (w, l.2)).Holds ρ := fun h' => Lit.norm_holds.2 (by
          unfold Lit.Holds at h' ⊢; rwa [pull_eval hB h hw] at h')
        split at h1
        · rename_i u k hk
          obtain ⟨h5, h6⟩ := Bool.and_eq_true_iff.1 h1
          obtain ⟨h7, h8⟩ := hm x u k (find_mem hk) hu
          refine ⟨val (may_all hx) h5 h7, fun h' => ?_⟩
          rcases Bool.or_eq_true_iff.1 h6 with h6 | h6
          · exact absurd (hold h') (never_not hf h6)
          · exact h8 (sameL_eq h6 ▸ hold h')
        · obtain ⟨h5, h7⟩ := Bool.and_eq_true_iff.1 h1
          obtain ⟨h5, h6⟩ := Bool.and_eq_true_iff.1 h5
          refine ⟨?_, fun h' => absurd (hold h') (never_not hf h6)⟩
          rcases takes_cases h5 with ⟨v, rfl, ho⟩ | rfl
          · rcases (h3 x _ (may_all hx)).2 with ⟨_, h8, ho, hr⟩ | ⟨-, h8⟩
            · cases h8; exact (enter_own hB ho hr).symm
            · rw [h8 v rfl] at ho; cases ho
          · cases h7
end

theorem enter_low {q v : Nat} (h : v < 100000) (hq : q < len) : enter q s ρ v = ρ v := by
  simp only [enter]
  split
  · rename_i B hB
    obtain ⟨⟨h1, -⟩, -⟩ := cut_all (head_ok hq hB).2
    simp only [owns, ble_dec, blt_dec]
    rw [show (decide (B.lo ≤ v) && decide (v < B.hi)) = false by simp; omega]; rfl
  · rfl

/-- **One step**, whatever the thread is told, or a line that fails. -/
theorem inv_step (hcode : Text e) (hw : ρ 4 = e.window) (hs : e.window < 2 ^ 32) (h : Inv e ρ s) (hv : Next e s r s') :
    Inv e (enter s'.pc s' (bump s.pc s' ρ)) s' ∧ s.pc < e.code.length ∧ (s'.pc ∈ Warp.succs s.pc (line s.pc).1 (line s.pc).2 ∨ s'.pc = e.code.length) := by
  have hlt : s.pc < e.code.length := by
    refine h.elim (fun hn => ?_) (·.1)
    have hnone : e.code[s.pc]? = none := List.getElem?_eq_none (by omega)
    exfalso
    rcases hv with hv | hv
    · unfold Valid at hv; rw [hnone] at hv; exact hv
    · exact hv.noStep.1 hnone
  have hc := hcode.at hlt
  obtain ⟨-, ho, hh, hm⟩ := h.resolve_left (by omega)
  have hf := ho.fine
  obtain ⟨h1, h2⟩ := line_step hw hs rfl hc hh hf.clear hf.ok hv
  have h3 := hm.line hf.may hf.ok (line_frame hw hs hc hh hf.ok hv)
  refine ⟨?_, hlt, h2⟩
  rcases h2 with h2 | h2
  · obtain ⟨ho', hl, ⟨B, hB, he⟩ | ⟨hn, hp⟩⟩ := ho.next h2
    · refine .inr ⟨hcode.succ hlt h2 hl, ho', ?_⟩
      rw [bankAt_cut hB, mayAt_cut hB]
      refine enter_has hl h1 h3 (fun g hg => ?_) hB he
      obtain ⟨g', hg', rfl⟩ := Option.map_eq_some_iff.1 hg
      refine Lit.norm_holds.2 ?_
      have h4 := fact_holds rfl hc (hh.bump hf.clear s') hv rfl hg'
      exact h4
    · refine .inr ⟨hcode.succ hlt h2 hl, ho', ?_⟩
      have : enter s'.pc s' (bump s.pc s' ρ) = bump s.pc s' ρ := by funext v; simp only [enter, hn]
      rw [this]
      have e2 : bankAt s'.pc = evolve s.pc (bankAt s.pc) := by rw [hp]; exact bankAt_next (hp ▸ hn)
      have e3 : mayAt s'.pc = mayAt s.pc := by rw [hp]; exact mayAt_next (hp ▸ hn)
      rw [e2, e3]; exact ⟨h1, h3⟩
  · exact .inl h2

/-- The first valuation: the launch's registers, and the window. -/
def first (e : Env Nat Loc) : Valuation := fun v => if v < 4 then (e.initial v).getD 0 else if v = 4 then e.window else 0

/-- **The states of a thread on what it issues**, and the valuations of its banks. -/
structure Tape (e : Env Nat Loc) (rs : List Rec) (z : State) (st : Nat → State) (ρ : Nat → Valuation) : Prop where
  start : st 0 = e.start ∧ ρ 0 = first e
  last : st rs.length = z
  step : ∀ {i r}, rs[i]? = some r → Next e (st i) r (st (i + 1))
  move : ∀ {i}, i < rs.length → ρ (i + 1) = enter (st (i + 1)).pc (st (i + 1)) (bump (st i).pc (st (i + 1)) (ρ i))
  inv : ∀ {i}, i ≤ rs.length → Inv e (ρ i) (st i) ∧ ρ i 4 = e.window ∧ ∀ v < 4, ρ i v = (e.initial v).getD 0
  run : ∀ {i}, i ≤ rs.length → Issues e e.start (rs.take i) (st i)

theorem issues_append {z : State} : ∀ {rs : List Rec} {s : State}, Issues e s (rs ++ [r]) z → ∃ y, Issues e s rs y ∧ ∃ z', Next e y r z' ∧ z = z'
  | [], _, ⟨z', h1, h2⟩ => ⟨_, rfl, z', h1, h2⟩
  | _ :: _, _, ⟨u, h1, h2⟩ => let ⟨y, h3, h4⟩ := issues_append h2; ⟨y, ⟨u, h1, h3⟩, h4⟩

theorem issues_snoc {y z : State} : ∀ {rs : List Rec} {s : State}, Issues e s rs y → Next e y r z → Issues e s (rs ++ [r]) z
  | [], _, h, hv => ⟨z, h ▸ hv, rfl⟩
  | _ :: _, _, ⟨u, h1, h2⟩, hv => ⟨u, h1, issues_snoc h2 hv⟩

/-- One record more, from the state that the tape ends in. -/
theorem Tape.snoc (hcode : Text e) (hs : e.window < 2 ^ 32) {rs : List Rec} {r : Rec} {y z : State} {st : Nat → State} {ρ : Nat → Valuation} (T : Tape e rs y st ρ) (hv : Next e y r z) : ∃ st' ρ', Tape e (rs ++ [r]) z st' ρ' ∧ st' rs.length = y := by
  have h : Issues e e.start (rs ++ [r]) z := by
    have := T.run le_rfl
    rw [List.take_length, T.last] at this
    exact issues_snoc this hv
  obtain ⟨h3, h4, h5⟩ := T.inv le_rfl
  rw [T.last] at h3
  obtain ⟨g1, g2, g3⟩ := inv_step hcode h4 hs h3 hv
  set ρ' := enter z.pc z (bump y.pc z (ρ rs.length)) with hρ
  have low : ∀ v < 5, ρ' v = ρ rs.length v := fun v hv => by
    by_cases hl : z.pc < len
    · rw [hρ, enter_low (by omega) hl, bump_low (by omega)]
    · rw [hρ, ← bump_low (p := y.pc) (z := z) (ρ := ρ rs.length) (v := v) (by omega)]
      have h6 : z.pc = len := by
        rcases g1 with g1 | ⟨g1, -⟩ <;> have := hcode.le <;> omega
      simp only [enter, h6, show cutOf len = none by decide +kernel]
  refine ⟨fun i => if i ≤ rs.length then st i else z, fun i => if i ≤ rs.length then ρ i else ρ', ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by simp [T.last]⟩
  · simpa using T.start
  · simp
  · intro i q hq
    by_cases hi : i < rs.length
    · rw [List.getElem?_append_left hi] at hq
      simp only [show i ≤ rs.length by omega, show i + 1 ≤ rs.length by omega, ↓reduceIte]
      exact T.step hq
    · obtain rfl : i = rs.length := by have := (List.getElem?_eq_some_iff.1 hq).1; simp at this; omega
      simp at hq; subst hq
      simp [T.last, hv]
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hi' : i < rs.length
    · simp only [show i ≤ rs.length by omega, show i + 1 ≤ rs.length by omega, ↓reduceIte]
      exact T.move hi'
    · obtain rfl : i = rs.length := by omega
      simp [T.last, hρ]
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hi' : i ≤ rs.length
    · simp only [hi', ↓reduceIte]; exact T.inv hi'
    · simp only [hi', ↓reduceIte]
      exact ⟨g1, by rw [low 4 (by decide), h4], fun v hv => by rw [low v (by omega), h5 v hv]⟩
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hi' : i ≤ rs.length
    · simp only [hi', ↓reduceIte]; rw [List.take_append_of_le_length hi']; exact T.run hi'
    · simp only [hi', ↓reduceIte]; rw [List.take_of_length_le (by simp; omega)]; exact h

/-- **What a thread of the text issues has a tape**. -/
theorem tape (hcode : Text e) (hs : e.window < 2 ^ 32) (hin : ∀ v < 4, (e.initial v).isSome) {rs : List Rec} {z : State} (h : Issues e e.start rs z) : ∃ st ρ, Tape e rs z st ρ := by
  induction rs using List.reverseRecOn generalizing z with
  | nil =>
    obtain rfl : z = e.start := h
    have hen : e.entry = 0 ∨ e.entry = 6503 := hcode.cases.imp (·.2) (·.2)
    have hlt : e.entry < len := by rcases hen with h | h <;> rw [h] <;> decide
    obtain ⟨B, hB, hm, key⟩ := first_cut _ hen
    refine ⟨fun _ => e.start, fun _ => first e, ⟨rfl, rfl⟩, rfl, by simp, by simp, fun _ => ⟨.inr ⟨hcode.start_lt, onBlock_cut hlt hB, ?_, ?_⟩, by simp [first], fun v hv => by simp [first, hv]⟩, fun hi => by simp at hi; subst hi; exact rfl⟩
    · rw [show e.start.pc = e.entry from rfl, bankAt_cut hB]
      intro x t hx
      have := List.all_eq_true.1 key (x, t) (mem_of_look hx)
      simp only [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at this
      obtain ⟨h1, hlt⟩ := this
      obtain rfl := sameT_eq h1
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (hin x hlt)
      change e.initial x = some _
      simp [Term.eval, first, hlt, hn]
    · rw [show e.start.pc = e.entry from rfl, mayAt_cut hB, hm]; exact fun _ _ _ h => by cases h
  | append_singleton rs r ih =>
    obtain ⟨y, h1, _, hv, rfl⟩ := issues_append h
    obtain ⟨st, ρ, T⟩ := ih h1
    obtain ⟨st', ρ', T', -⟩ := T.snoc hcode hs hv
    exact ⟨st', ρ', T'⟩

end Lachesis.MegaMoeEightGpus
