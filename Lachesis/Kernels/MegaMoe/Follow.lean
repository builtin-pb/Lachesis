import Kernels.MegaMoe.Scan

/-! # A thread's states, and the numbers that its registers are terms of -/

namespace Lachesis.MegaMoe
open Front Flow

abbrev Rec := StepOut Loc

def orElse' (o : Option Cut) (b : Bk) : Bk := match o with | some B => B.bank | none => b

/-- The bank at line `p`. -/
def bankAt : Nat → Bk
  | 0 => orElse' (cutOf 0) []
  | p + 1 => orElse' (cutOf (p + 1)) (evolve p (bankAt p))

/-- The valuation on entering line `q` in state `s`: a block's own numbers are its registers'. -/
def enter (q : Nat) (s : State) (ρ : Valuation) : Valuation := fun v => match cutOf q with
  | some B => bif own B v then ((regOf v B.bank).bind s.regs).getD 0 else ρ v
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

/-- Line `p` lies on a block that the check has run. -/
def OnBlock (p : Nat) : Prop := ∃ f stop, scan f p (bankAt p) stop = true ∧ Clear (ans p 0) (ans stop 8) (bankAt p)

theorem scan_cases {f stop : Nat} (h : scan f p b stop = true) : ∃ g, f = g + 1 ∧ p ≤ stop ∧ p < len ∧ lineOk p b = true ∧ ∀ q ∈ Warp.succs p (line p).1 (line p).2,
    (∃ B, cutOf q = some B ∧ q < len ∧ edgeOk (evolve p b) B = true) ∨ cutOf q = none ∧ q = p + 1 ∧ scan g q (evolve p b) stop = true := by
  cases f with
  | zero => cases h
  | succ g =>
    simp only [scan, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, List.all_eq_true] at h
    refine ⟨g, rfl, h.1.1.1, h.1.1.2, h.1.2, fun q hq => ?_⟩
    have := h.2 q hq
    cases hc : cutOf q with
    | some B => rw [hc] at this; exact .inl ⟨B, rfl, by simpa using this⟩
    | none => rw [hc] at this; exact .inr ⟨rfl, by simpa [beq_dec] using this⟩

theorem OnBlock.fine (h : OnBlock p) : Fine p := by
  obtain ⟨f, stop, h, hc⟩ := h
  obtain ⟨g, -, h1, h2, h3, -⟩ := scan_cases h
  refine ⟨h2, h3, fun x t hx => ?_⟩
  have := hc x t hx
  clear hx h
  have hle : ans p 8 ≤ ans stop 8 := by unfold ans; omega
  induction t <;> simp_all [Term.avoids, blt_dec, ble_dec]
  omega

theorem bankAt_cut {B : Cut} (h : cutOf p = some B) : bankAt p = B.bank := by cases p <;> simp only [bankAt, h, orElse']
theorem bankAt_next (h : cutOf (p + 1) = none) : bankAt (p + 1) = evolve p (bankAt p) := by simp only [bankAt, h, orElse']

theorem onBlock_cut {B : Cut} (hp : p < len) (h : cutOf p = some B) : OnBlock p := by
  obtain ⟨h1, h2⟩ := head_ok hp h
  subst h1
  simp only [cutOk, Bool.and_eq_true, ble_dec, decide_eq_true_eq, List.all_eq_true] at h2
  refine ⟨400, B.stop, by rw [bankAt_cut h]; exact h2.2, fun x t hx => ?_⟩
  rw [bankAt_cut h] at hx
  exact (h2.1.2 (x, t) (mem_of_look hx)).1

/-- A way from a line on a block to the next. -/
theorem OnBlock.next (h : OnBlock p) {q : Nat} (hq : q ∈ Warp.succs p (line p).1 (line p).2) : OnBlock q ∧ q < len ∧ ((∃ B, cutOf q = some B ∧ edgeOk (evolve p (bankAt p)) B = true) ∨ cutOf q = none ∧ q = p + 1) := by
  obtain ⟨f, stop, h, hc⟩ := h
  obtain ⟨g, -, h1, h2, h3, h4⟩ := scan_cases h
  rcases h4 q hq with ⟨B, hB, hl, he⟩ | ⟨hn, rfl, hs⟩
  · exact ⟨onBlock_cut hl hB, hl, .inl ⟨B, hB, he⟩⟩
  · rw [← bankAt_next hn] at hs
    obtain ⟨_, -, -, hl, -⟩ := scan_cases hs
    exact ⟨⟨g, stop, hs, by rw [bankAt_next hn]; exact evolve_clear hc h3⟩, hl, .inr ⟨hn, rfl⟩⟩

theorem onBlock_zero : OnBlock 0 := by
  cases h : cutOf 0 with
  | some B => exact onBlock_cut (by decide) h
  | none => exact absurd h (by decide +kernel)

/-- Past the end, or at a line whose bank holds. -/
def Inv (ρ : Valuation) (s : State) : Prop := s.pc = len ∨ OnBlock s.pc ∧ Has ρ (bankAt s.pc) s

theorem regOf_mem {v x : Nat} : ∀ {b : Bk}, regOf v b = some x → (x, Term.var v) ∈ b
  | [], h => by cases h
  | (y, t) :: b, h => by
    cases t with
    | var w =>
      simp only [regOf, beq_dec] at h
      by_cases hv : v = w
      · subst hv; simp at h; subst h; exact .head _
      · simp [hv] at h; exact .tail _ (regOf_mem h)
    | _ => exact .tail _ (regOf_mem h)

/-- **On entering a line** its bank holds. -/
theorem enter_has {q : Nat} {B : Cut} (hq : q < len) (h : Has ρ b s) (hB : cutOf q = some B) (he : edgeOk b B = true) : Has (enter q s ρ) B.bank s := by
  intro x t hx
  have hm := mem_of_look hx
  have h1 := List.all_eq_true.1 he (x, t) hm
  obtain ⟨-, h2⟩ := head_ok hq hB
  simp only [cutOk, Bool.and_eq_true, ble_dec, decide_eq_true_eq, List.all_eq_true] at h2
  obtain ⟨⟨-, h2⟩, -⟩ := h2
  have h3 := (h2 (x, t) hm).2
  have hav : ∀ {u : Term}, look b x = some u → u.avoids B.lo B.hi = true → s.regs x = some (u.eval (enter q s ρ)) := fun {u} hu ha => by
    rw [h hu]
    refine congrArg some (eval_avoids (lo := B.lo) (hi := B.hi) (ρ' := enter q s ρ) (ρ := ρ) ?_ u ha).symm
    intro v hv
    simp only [enter, hB, own, ble_dec, blt_dec]
    rw [show (decide (B.lo ≤ v) && decide (v < B.hi)) = false by simp; omega]; rfl
  cases hu : look b x with
  | none => simp [hu] at h1
  | some u =>
    simp only [hu] at h1
    cases t with
    | var v =>
      by_cases ho : own B v = true
      · simp only [ho, Bool.cond_true] at h3
        split at h3
        · rename_i y hy
          obtain rfl : x = y := by simpa [beq_dec] using h3
          simp only [Term.eval, enter, hB, ho, Bool.cond_true, hy, Option.bind_some, h hu, Option.getD_some]
        · cases h3
      · simp only [ho, Bool.false_or] at h1
        obtain rfl := sameT_eq h1
        refine hav hu ?_
        simp only [own, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at ho
        simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; omega
    | _ => obtain rfl := sameT_eq h1; exact hav hu h3

theorem enter_low {q v : Nat} (h : v < 100000) (hq : q < len) : enter q s ρ v = ρ v := by
  simp only [enter]
  split
  · rename_i B hB
    obtain ⟨-, h2⟩ := head_ok hq hB
    simp only [cutOk, Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h2
    simp only [own, ble_dec, blt_dec]
    rw [show (decide (B.lo ≤ v) && decide (v < B.hi)) = false by simp; omega]; rfl
  · rfl

/-- **One step**, whatever the thread is told, or a line that fails. -/
theorem inv_step (hcode : e.code = (List.range len).map line) (hw : ρ 4 = e.window) (hs : e.window < 2 ^ 32) (h : Inv ρ s) (hv : Next e s r s') :
    Inv (enter s'.pc s' (bump s.pc s' ρ)) s' ∧ s.pc < len ∧ (s'.pc < len → s'.pc ∈ Warp.succs s.pc (line s.pc).1 (line s.pc).2) := by
  have hlen : e.code.length = len := by rw [hcode]; simp
  have hlt : s.pc < len := by
    by_contra hn
    have hnone : e.code[s.pc]? = none := List.getElem?_eq_none (by omega)
    rcases hv with hv | hv
    · unfold Valid at hv; rw [hnone] at hv; exact hv
    · exact hv.noStep.1 hnone
  have hc : e.code[s.pc]? = some (line s.pc) := by rw [hcode]; simp [hlt]
  obtain ⟨ho, hh⟩ := h.resolve_left (by omega)
  have hf := ho.fine
  obtain ⟨h1, h2⟩ := line_step hw hs rfl hc hh hf.clear hf.ok hv
  rw [hlen] at h2
  refine ⟨?_, hlt, fun hl => h2.resolve_right (by omega)⟩
  rcases h2 with h2 | h2
  · obtain ⟨ho', hl, ⟨B, hB, he⟩ | ⟨hn, hp⟩⟩ := ho.next h2
    · exact .inr ⟨ho', by rw [bankAt_cut hB]; exact enter_has hl h1 hB he⟩
    · refine .inr ⟨ho', ?_⟩
      have : enter s'.pc s' (bump s.pc s' ρ) = bump s.pc s' ρ := by funext v; simp only [enter, hn]
      rw [this]
      have e2 : bankAt s'.pc = evolve s.pc (bankAt s.pc) := by rw [hp]; exact bankAt_next (hp ▸ hn)
      rw [e2]; exact h1
  · exact .inl h2

/-- The first valuation: the launch's registers, and the window. -/
def first (e : Env Nat Loc) : Valuation := fun v => if v < 4 then (e.initial v).getD 0 else if v = 4 then e.window else 0

/-- **The states of a thread on what it issues**, and the valuations of its banks. -/
structure Tape (e : Env Nat Loc) (rs : List Rec) (z : State) (st : Nat → State) (ρ : Nat → Valuation) : Prop where
  start : st 0 = e.start ∧ ρ 0 = first e
  last : st rs.length = z
  step : ∀ {i r}, rs[i]? = some r → Next e (st i) r (st (i + 1))
  move : ∀ {i}, i < rs.length → ρ (i + 1) = enter (st (i + 1)).pc (st (i + 1)) (bump (st i).pc (st (i + 1)) (ρ i))
  inv : ∀ {i}, i ≤ rs.length → Inv (ρ i) (st i) ∧ ρ i 4 = e.window ∧ ∀ v < 4, ρ i v = (e.initial v).getD 0
  run : ∀ {i}, i ≤ rs.length → Issues e e.start (rs.take i) (st i)

theorem issues_append {z : State} : ∀ {rs : List Rec} {s : State}, Issues e s (rs ++ [r]) z → ∃ y, Issues e s rs y ∧ ∃ z', Next e y r z' ∧ z = z'
  | [], _, ⟨z', h1, h2⟩ => ⟨_, rfl, z', h1, h2⟩
  | _ :: _, _, ⟨u, h1, h2⟩ => let ⟨y, h3, h4⟩ := issues_append h2; ⟨y, ⟨u, h1, h3⟩, h4⟩

theorem issues_snoc {y z : State} : ∀ {rs : List Rec} {s : State}, Issues e s rs y → Next e y r z → Issues e s (rs ++ [r]) z
  | [], _, h, hv => ⟨z, h ▸ hv, rfl⟩
  | _ :: _, _, ⟨u, h1, h2⟩, hv => ⟨u, h1, issues_snoc h2 hv⟩

/-- One record more, from the state that the tape ends in. -/
theorem Tape.snoc (hcode : e.code = (List.range len).map line) (hs : e.window < 2 ^ 32) {rs : List Rec} {r : Rec} {y z : State} {st : Nat → State} {ρ : Nat → Valuation} (T : Tape e rs y st ρ) (hv : Next e y r z) : ∃ st' ρ', Tape e (rs ++ [r]) z st' ρ' ∧ st' rs.length = y := by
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
      simp only [enter]
      have : cutOf z.pc = none := by
        rcases g1 with g1 | ⟨g1, -⟩
        · rw [g1]; decide +kernel
        · exact absurd g1.fine.lt hl
      rw [this]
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

theorem tape (hcode : e.code = (List.range len).map line) (hs : e.window < 2 ^ 32) (hen : e.entry = 0) (hin : ∀ v < 4, (e.initial v).isSome) {rs : List Rec} {z : State} (h : Issues e e.start rs z) : ∃ st ρ, Tape e rs z st ρ := by
  induction rs using List.reverseRecOn generalizing z with
  | nil =>
    obtain rfl : z = e.start := h
    refine ⟨fun _ => e.start, fun _ => first e, ⟨rfl, rfl⟩, rfl, by simp, by simp, fun _ => ⟨.inr ⟨?_, ?_⟩, by simp [first], fun v hv => by simp [first, hv]⟩, fun hi => by simp at hi; subst hi; exact rfl⟩
    · rw [show e.start.pc = 0 from hen]; exact onBlock_zero
    · rw [show e.start.pc = 0 from hen]
      intro x t hx
      have key : (bankAt 0).all (fun (y, u) => sameT u (.var y) && Nat.blt y 4) = true := by decide +kernel
      have := List.all_eq_true.1 key (x, t) (mem_of_look hx)
      simp only [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at this
      obtain ⟨h1, hlt⟩ := this
      obtain rfl := sameT_eq h1
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (hin x hlt)
      change e.initial x = some _
      simp [Term.eval, first, hlt, hn]
  | append_singleton rs r ih =>
    obtain ⟨y, h1, _, hv, rfl⟩ := issues_append h
    obtain ⟨st, ρ, T⟩ := ih h1
    obtain ⟨st', ρ', T', -⟩ := T.snoc hcode hs hv
    exact ⟨st', ρ', T'⟩

end Lachesis.MegaMoe
