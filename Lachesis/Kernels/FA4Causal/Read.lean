import Kernels.FA4Causal.RulesV

/-! # What a stretch of arithmetic leaves, as expressions

`Go.seg` hands back, of every line of a stretch, what the model says that it leaves (`Line`). `ex` puts the lines together: the expression that a register holds in terms of others (`ex_has`). A walk compares it with the expression that is wanted, by `decide +kernel`.
-/

namespace Lachesis.FA4Causal.V
open Front Flow

section
variable {S S1 : Nat} {s z : State} {e : Env Nat Loc}
/-- What a line has left. -/
def Rests (e : Env Nat Loc) (z : State) : Instr Nat → Prop
  | .alu o x as => ∃ ns v, as.mapM (z.val e) = some ns ∧ z.regs x = some v ∧ o.gives ns v = true
  | .approx g ftz x as => ∃ ns v, as.mapM (z.val e) = some ns ∧ z.regs x = some v ∧ Float.Holds g ftz ns v
  | .unpack w [x, y] a => ∃ v, z.val e a = some v ∧ z.regs x = some (bits v 0 w) ∧ z.regs y = some (bits v w w)
  | _ => True

/-- One line of a stretch. -/
theorem line_ok {i : Instr Nat} {g : Guard Nat} (hc : lineOk S (g, i) = some S1) (hs : Held S s) :
    g = none ∧ Can e s i ∧ (∀ r, S.testBit r = true → S1.testBit r = true) ∧
      ∀ r z, Took e s i r z → r = ⟨[], []⟩ ∧ z.pc = s.pc + 1 ∧ z.meets = s.meets ∧ ({ z with pc := 0, regs := fun _ => none } : State) = { s with pc := 0, regs := fun _ => none } ∧
        Held S1 z ∧ Same S s z ∧ ∀ y, Same S1 z y → Rests e y i := by
  unfold lineOk at hc
  split at hc
  · rename_i o x as heq
    cases heq
    split at hc
    · rename_i hk
      cases hc
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hk
      obtain ⟨⟨⟨hl, hg⟩, ha⟩, hx⟩ := hk
      obtain ⟨ns, hn⟩ := hs.vals (e := e) ha
      obtain ⟨v, hv⟩ := gives_some hg ns
      refine ⟨rfl, ⟨.all, .all v, ⟨[], []⟩, (s.set x v).adv, by simp [Instr.step, hn, hl, guard, hv]⟩, fun r hr => bit_or.2 (.inl hr), ?_⟩
      rintro r z ⟨_, c, hc⟩
      simp only [Instr.step, hn, hl, Option.bind_eq_bind, Option.bind_some, true_and, Option.bind_eq_some_iff, Option.guard_eq_some', Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨_, hg, rfl, rfl⟩ := hc
      have h1 : Same S s (s.set x (c.num 0)).adv := Same.set hx
      refine ⟨rfl, rfl, rfl, rfl, hs.set _ _, h1, fun y hy => ⟨ns, c.num 0, ?_, ?_, hg⟩⟩
      · rw [(h1.trans (hy.sub fun r hr => bit_or.2 (.inl hr))).vals ha, hn]
      · rw [hy x (bit_or.2 (.inr rfl))]; simp [TState.set, TState.adv]
    · cases hc
  · rename_i g ftz x as heq
    cases heq
    split at hc
    · rename_i hk
      cases hc
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hk
      obtain ⟨⟨hl, ha⟩, hx⟩ := hk
      obtain ⟨ns, hn⟩ := hs.vals (e := e) ha
      refine ⟨rfl, ⟨.all, { num := fun _ => 0, approx := fun g ftz xs => some ⟨_, (Float.holds_total g ftz xs).choose_spec⟩ }, ⟨[], []⟩, _, by simp [Instr.step, hn, hl, guard]; rfl⟩,
        fun r hr => bit_or.2 (.inl hr), ?_⟩
      rintro r z ⟨_, c, hc⟩
      simp [Instr.step, hn, hl, guard, Option.bind_eq_some_iff] at hc
      obtain ⟨m, hm, rfl, rfl⟩ := hc
      have hm : Float.Holds g ftz ns m := by
        cases e : c.approx g ftz ns with
        | none => rw [e] at hm; cases hm
        | some y => rw [e] at hm; obtain rfl : y.1 = m := Option.some.inj hm; exact y.2
      have h1 : Same S s (s.set x m).adv := Same.set hx
      refine ⟨rfl, rfl, rfl, rfl, hs.set _ _, h1, fun y hy => ⟨ns, m, ?_, ?_, hm⟩⟩
      · rw [(h1.trans (hy.sub fun r hr => bit_or.2 (.inl hr))).vals ha, hn]
      · rw [hy x (bit_or.2 (.inr rfl))]; simp [TState.set, TState.adv]
    · cases hc
  · rename_i w x y a heq
    cases heq
    split at hc
    · rename_i hk
      cases hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hk
      obtain ⟨⟨⟨ha, hx⟩, hy⟩, hxy⟩ := hk
      obtain ⟨v, hv⟩ := hs.val (e := e) ha
      have key : ∀ told pick, Instr.step e s told pick (.unpack w [x, y] a) = some (⟨[], []⟩, ((s.set x (bits v 0 w)).set y (bits v w w)).adv) := fun _ _ => by
        simp [Instr.step, hv]
      refine ⟨rfl, ⟨.all, .all, _, _, key _ _⟩, fun r hr => bit_or.2 (.inl (bit_or.2 (.inl hr))), ?_⟩
      rintro r z ⟨_, _, hc⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((key _ _).symm.trans hc))
      have h1 : Same S s ((s.set x (bits v 0 w)).set y (bits v w w)).adv := (Same.set hx).trans (Same.set hy)
      refine ⟨rfl, rfl, rfl, rfl, (hs.set _ _).set _ _, h1, fun u hu => ⟨v, ?_, ?_, ?_⟩⟩
      · rw [(h1.trans (hu.sub fun r hr => bit_or.2 (.inl (bit_or.2 (.inl hr))))).val ha, hv]
      · rw [hu x (bit_or.2 (.inl (bit_or.2 (.inr rfl))))]; simp [TState.set, TState.adv, hxy]
      · rw [hu y (bit_or.2 (.inr rfl))]; simp [TState.set, TState.adv]
    · cases hc
  · cases hc
end

section
variable {po : Post} {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k} {n pc m : Nat} {b : Regs} {F : List Entry}
/-- The stretch, state by state. -/
theorem seg_run (h : Setup k d q) : ∀ {len pc S S' : Nat} {s : State}, segOk line len pc S = some S' → pc + len ≤ 5840 → At s pc m [] → Held S s →
    (∀ z, At z (pc + len) m [] → Held S' z → Same S s z → (∀ p, pc ≤ p → p < pc + len → Rests (env k d t) z (line p).2) → Sim k d q t n z (F, po)) → Sim k d q t (n + len) s (F, po)
  | 0, pc, S, S', s, hc, _, ha, hs, cont => by
    cases hc
    exact cont s ha hs (fun _ _ => rfl) fun p h1 h2 => by omega
  | len + 1, pc, S, S', s, hc, hp, ha, hs, cont => by
    unfold segOk at hc
    split at hc
    · rename_i S1 h1
      have hl := ha.fetch (h.text t) (Nat.ble_eq_true_of_le (by omega)) rfl
      obtain ⟨hg, can, hS, did⟩ := line_ok (e := env k d t) (g := (line pc).1) (i := (line pc).2) h1 hs
      have hg' : (line pc).1.eval (env k d t) s = some true := by rw [hg]; rfl
      refine .inr (.inr ⟨can.valid hl hg', fun r z hv _ => .inl ?_⟩)
      obtain ⟨rfl, e1, e2, e3, hz, h2, hL⟩ := did r z (took hl hg' hv)
      refine ⟨none, (F, po), by rw [e2]; exact (script k d q t).idles _ (F, po), ?_⟩
      refine seg_run h hc (by omega) ⟨by rw [e1, ha.pc], by rw [e2, ha.mt], fun _ _ hx => (by cases hx), by rw [e3]; exact ha.rest⟩ hz fun y hy hy1 hy2 hy3 => ?_
      refine cont y (by rwa [show pc + (len + 1) = pc + 1 + len by omega]) hy1 (h2.trans (hy2.sub hS)) fun p h1 h2 => ?_
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · exact hL y hy2
      · exact hy3 p h1 (by omega)
    · cases hc
end

/-- What line `p` leaves in its register, the registers `b` being known and the others' numbers `f`. -/
def Fact (b : Regs) (f : Nat → Nat) (p : Nat) : Prop := match (line p).2 with
  | .alu o x as => match sure o with
    | true => f x = o.apply (as.map (look b f))
    | false => o.gives (as.map (look b f)) (f x) = true
  | .approx g ftz x as => Float.Holds g ftz (as.map (look b f)) (f x)
  | .unpack w [x, y] a => f x = bits (look b f a) 0 w ∧ f y = bits (look b f a) w w
  | _ => True

section
variable {po : Post} {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k} {n pc m len : Nat} {b : Regs} {F : List Entry} {z : State} {f : Nat → Nat}
theorem left_eq (h : Setup k d q) (hk : Knows z b) (hf : ∀ r v, z.regs r = some v → f r = v) {p : Nat} (hl : Rests (env k d t) z (line p).2) : Fact b f p := by
  unfold Fact
  unfold Rests at hl
  split
  · rename_i o x as e
    rw [e] at hl
    obtain ⟨ns, v, h1, h2, h3⟩ := hl
    rw [look_vals h hk hf h1, hf x v h2]
    split
    · rename_i hs; exact (gives_apply (sure_none hs ns)).1 h3
    · exact h3
  · rename_i g ftz x as e
    rw [e] at hl
    obtain ⟨ns, v, h1, h2, h3⟩ := hl
    rw [look_vals h hk hf h1, hf x v h2]; exact h3
  · rename_i w x y a e
    rw [e] at hl
    obtain ⟨v, h1, h2, h3⟩ := hl
    rw [look_val h hk hf h1, hf x _ h2, hf y _ h3]
    exact ⟨rfl, rfl⟩
  · trivial

/-- What the lines `pc`, ..., `pc + len - 1` leave. -/
def Facts (b : Regs) (f : Nat → Nat) (pc len : Nat) : Prop := ∀ p, (Nat.ble pc p && Nat.blt p (pc + len)) = true → Fact b f p

/-- **A stretch of arithmetic**: the registers `want` that it writes are kept; `f` gives every register's number, also those known before. -/
theorem Go.seg (h : Setup k d q) (len : Nat) (ks want : List Nat) (hk : b.map Prod.fst = ks)
    (hc : (Nat.ble (pc + len) 5840 && (segOk line len pc (bitsOf ks)).any fun S => want.all fun r => S.testBit r && !(bitsOf ks).testBit r) = true)
    (cont : ∀ f : Nat → Nat, Facts b f pc len → (∀ r v, b.lookup r = some v → f r = v) → Go po k d q t n (pc + len) m (fr want f ++ b) F) : Go po k d q t (n + len) pc m b F := fun s hs => by
  subst hk
  simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, Option.any_eq_true] at hc
  obtain ⟨hp, S, hS, hw⟩ := hc
  refine seg_run h hS hp ⟨hs.pc, hs.mt, fun _ _ hx => (by cases hx), hs.rest⟩ (fun r hr => ?_) fun z hz h1 h2 h3 => ?_
  · obtain ⟨v, hv⟩ := lookup_mem.2 (bitsOf_mem.1 hr)
    rw [hs.kn hv]; rfl
  have kn : Knows z b := fun r v hr => (h2 r (bitsOf_mem.2 (lookup_mem.1 ⟨v, hr⟩))).trans (hs.kn hr)
  have hf : ∀ r v, z.regs r = some v → (fun r => (z.regs r).getD 0) r = v := fun r v hr => by change (z.regs r).getD 0 = v; rw [hr]; rfl
  refine cont (fun r => (z.regs r).getD 0) (fun p hp => ?_) (fun r v hr => hf r v (kn hr)) z ⟨hz.pc, hz.mt, ?_, hz.rest⟩
  · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hp
    exact left_eq h kn hf (h3 p hp.1 hp.2)
  intro r v hr
  clear hS hp cont
  induction want with
  | nil => exact kn hr
  | cons x xs ih =>
    change List.lookup r ((x, _) :: (fr xs _ ++ b)) = _ at hr
    rw [List.lookup_cons] at hr
    split at hr
    · rename_i e
      cases hr; cases beq_iff_eq.1 e
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (h1 r (hw r (.head _)).1)
      change z.regs r = some ((z.regs r).getD 0)
      rw [hu]; rfl
    · exact ih (fun y hy => hw y (.tail _ hy)) hr

/-- A part of the known registers whose numbers a function gives: from place `i` on. -/
theorem Keeps.part {b : Regs} {f : Nat → Nat} (i : Nat) (all ks before : List Nat) (e : (b.drop i).take all.length = fr all f) (hb : (b.take i).map Prod.fst = before) (h : ks.all (fun r => all.contains r && !before.contains r) = true) : Keeps b (fr ks f) := by
  have key : ∀ r ∈ ks, b.lookup r = some (f r) := fun r hr => by
    have := List.all_eq_true.1 h r hr
    simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true', ← Bool.not_eq_true] at this
    obtain ⟨h1, h2⟩ := this
    subst hb
    rw [← List.take_append_drop i b, List.lookup_append, ← List.take_append_drop all.length (b.drop i), e, List.lookup_append]
    rw [show (b.take i).lookup r = none from Option.eq_none_iff_forall_ne_some.2 fun v hv => h2 (lookup_mem.1 ⟨v, hv⟩)]
    clear e h
    generalize List.lookup r (List.drop all.length (List.drop i b)) = w
    rw [Option.none_or]
    induction all with
    | nil => cases h1
    | cons x xs ih =>
      change (((x, f x) :: fr xs f).lookup r |>.or w) = _
      rw [List.lookup_cons]
      split
      · rename_i e; rw [beq_iff_eq.1 e]; rfl
      · rename_i e
        have : r ∈ xs := (List.mem_cons.1 h1).resolve_left (by simpa using e)
        exact ih this
  clear h
  induction ks with
  | nil => trivial
  | cons x xs ih => exact ⟨key x (.head _), ih fun r hr => key r (.tail _ hr)⟩
theorem known_part {b : Regs} {f g : Nat → Nat} {ks : List Nat} (h : Keeps b (fr ks f)) (hg : ∀ r v, b.lookup r = some v → g r = v) : ∀ r ∈ ks, g r = f r := by
  induction ks with
  | nil => nofun
  | cons x xs ih => intro r hr; rcases List.mem_cons.1 hr with rfl | hr; exacts [hg _ _ h.1, ih h.2 r hr]
end

/-! ## Expressions -/

/-- What a register holds, in terms of others. -/
inductive Ex
  | var (r : Nat)
  | imm (n : Nat)
  | a1 (o : AluOp) (x : Ex)
  | a2 (o : AluOp) (x y : Ex)
  | a3 (o : AluOp) (x y z : Ex)
  /-- On more registers. -/
  | many (o : AluOp) (rs : List Nat)
  | apx (g : Float.Fn) (ftz : Bool) (x : Ex)
  /-- The `i`-th `w` bits. -/
  | part (w i : Nat) (x : Ex)
  deriving DecidableEq

/-- `n` is a value of the expression, the registers' numbers being `f`. -/
def Has (f : Nat → Nat) : Ex → Nat → Prop
  | .var r, n => n = f r
  | .imm k, n => n = k
  | .a1 o x, n => ∃ u, Has f x u ∧ o.gives [u] n = true
  | .a2 o x y, n => ∃ u v, Has f x u ∧ Has f y v ∧ o.gives [u, v] n = true
  | .a3 o x y z, n => ∃ u v w, Has f x u ∧ Has f y v ∧ Has f z w ∧ o.gives [u, v, w] n = true
  | .many o rs, n => o.gives (rs.map f) n = true
  | .apx g ftz x, n => ∃ u, Has f x u ∧ Float.Holds g ftz [u] n
  | .part w i x, n => ∃ u, Has f x u ∧ n = bits u (w * i) w

/-- The registers among the operands, where all are. -/
def regs? : List (Src Nat) → Option (List Nat)
  | [] => some []
  | .reg r :: as => (regs? as).map (r :: ·)
  | _ :: _ => none

/-- The expression in register `r`: the lines `pc`, ..., `pc + len - 1` put together, each found by the table `tab` of the lines that write the registers, down to the registers that `cut` names or that are not written there. -/
noncomputable def ex (pc len : Nat) (tab : List (Nat × Nat)) (cut : List Nat) : Nat → Nat → Ex
  | 0, r => .var r
  | n + 1, r => if cut.contains r then .var r else match tab.lookup r with
    | none => .var r
    | some p => if Nat.ble pc p && Nat.blt p (pc + len) then
        let of : Src Nat → Option Ex := fun | .reg r => some (ex pc len tab cut n r) | .imm n => some (.imm n) | _ => none
        match (line p).2 with
        | .alu o x [a] => if x == r then ((of a).map (.a1 o)).getD (.var r) else .var r
        | .alu o x [a, a'] => if x == r then (do pure (Ex.a2 o (← of a) (← of a'))).getD (.var r) else .var r
        | .alu o x [a, a', a''] => if x == r then (do pure (Ex.a3 o (← of a) (← of a') (← of a''))).getD (.var r) else .var r
        | .alu o x as => if x == r then ((regs? as).map (.many o)).getD (.var r) else .var r
        | .approx g ftz x [a] => if x == r then ((of a).map (.apx g ftz)).getD (.var r) else .var r
        | .unpack w [x, y] a => if x == r then ((of a).map (.part w 0)).getD (.var r) else if y == r then ((of a).map (.part w 1)).getD (.var r) else .var r
        | _ => .var r
      else .var r

section
variable {b : Regs} {f : Nat → Nat} {pc len : Nat} {tab : List (Nat × Nat)} {cut : List Nat}

theorem look_reg (hb : ∀ r v, b.lookup r = some v → f r = v) (r : Nat) : look b f (.reg r) = f r := by
  change (b.lookup r).getD (f r) = f r
  cases e : b.lookup r with
  | none => rfl
  | some v => exact (hb r v e).symm

/-- A line's value is one that the operation gives. -/
theorem Fact.gives {p x : Nat} {o : AluOp} {as : List (Src Nat)} (h : Fact b f p) (e : (line p).2 = .alu o x as) : o.gives (as.map (look b f)) (f x) = true := by
  unfold Fact at h; rw [e] at h
  dsimp only at h
  split at h
  · rename_i hs; exact (gives_apply (sure_none hs _)).2 h
  · exact h

theorem regs_look (hb : ∀ r v, b.lookup r = some v → f r = v) : ∀ {as : List (Src Nat)} {rs : List Nat}, regs? as = some rs → as.map (look b f) = rs.map f
  | [], _, h => by cases h; rfl
  | a :: as, rs, h => by
    cases a <;> simp only [regs?, Option.map_eq_some_iff, reduceCtorEq] at h
    obtain ⟨rs', h1, rfl⟩ := h
    rw [List.map_cons, List.map_cons, look_reg hb, regs_look hb h1]

/-- **A register holds a value of its expression.** -/
theorem ex_has (hF : Facts b f pc len) (hb : ∀ r v, b.lookup r = some v → f r = v) : ∀ n r, Has f (ex pc len tab cut n r) (f r)
  | 0, r => rfl
  | n + 1, r => by
    have ih := ex_has hF hb n
    have arg : ∀ {a : Src Nat} {x : Ex}, (match a with | .reg r => some (ex pc len tab cut n r) | .imm n => some (Ex.imm n) | _ => none) = some x → Has f x (look b f a) := fun {a x} h => by
      cases a <;> simp only [Option.some.injEq, reduceCtorEq] at h
      · subst h; rw [look_reg hb]; exact ih _
      · subst h; rfl
    unfold ex
    split
    · rfl
    split
    · rfl
    rename_i p _
    split
    swap
    · rfl
    rename_i hp
    have hl := hF p hp
    dsimp only
    split
    · rename_i o x a e
      split
      swap
      · rfl
      rename_i hx; cases beq_iff_eq.1 hx
      cases h1 : (match a with | .reg r => some (ex pc len tab cut n r) | .imm n => some (Ex.imm n) | _ => none) with
      | none => rfl
      | some u => exact ⟨_, arg h1, hl.gives e⟩
    · rename_i o x a a' e
      split
      swap
      · rfl
      rename_i hx; cases beq_iff_eq.1 hx
      cases h1 : (match a with | .reg r => some (ex pc len tab cut n r) | .imm n => some (Ex.imm n) | _ => none) with
      | none => rfl
      | some u =>
        cases h2 : (match a' with | .reg r => some (ex pc len tab cut n r) | .imm n => some (Ex.imm n) | _ => none) with
        | none => rfl
        | some u' => exact ⟨_, _, arg h1, arg h2, hl.gives e⟩
    · rename_i o x a a' a'' e
      split
      swap
      · rfl
      rename_i hx; cases beq_iff_eq.1 hx
      cases h1 : (match a with | .reg r => some (ex pc len tab cut n r) | .imm n => some (Ex.imm n) | _ => none) with
      | none => rfl
      | some u =>
        cases h2 : (match a' with | .reg r => some (ex pc len tab cut n r) | .imm n => some (Ex.imm n) | _ => none) with
        | none => rfl
        | some u' =>
          cases h3 : (match a'' with | .reg r => some (ex pc len tab cut n r) | .imm n => some (Ex.imm n) | _ => none) with
          | none => rfl
          | some u'' => exact ⟨_, _, _, arg h1, arg h2, arg h3, hl.gives e⟩
    · rename_i o x as _ _ _ e
      split
      swap
      · rfl
      rename_i hx; cases beq_iff_eq.1 hx
      cases h1 : regs? as with
      | none => rfl
      | some rs => change o.gives (rs.map f) (f _) = true; rw [← regs_look hb h1]; exact hl.gives e
    · rename_i g ftz x a e
      split
      swap
      · rfl
      rename_i hx; cases beq_iff_eq.1 hx
      cases h1 : (match a with | .reg r => some (ex pc len tab cut n r) | .imm n => some (Ex.imm n) | _ => none) with
      | none => rfl
      | some u => unfold Fact at hl; rw [e] at hl; exact ⟨_, arg h1, hl⟩
    · rename_i w x y a e
      unfold Fact at hl; rw [e] at hl
      split
      · rename_i hx; cases beq_iff_eq.1 hx
        cases h1 : (match a with | .reg r => some (ex pc len tab cut n r) | .imm n => some (Ex.imm n) | _ => none) with
        | none => rfl
        | some u => exact ⟨_, arg h1, hl.1.trans (by rw [Nat.mul_zero])⟩
      split
      · rename_i hx; cases beq_iff_eq.1 hx
        cases h1 : (match a with | .reg r => some (ex pc len tab cut n r) | .imm n => some (Ex.imm n) | _ => none) with
        | none => rfl
        | some u => exact ⟨_, arg h1, hl.2.trans (by rw [Nat.mul_one])⟩
      · rfl
    · rfl

/-- Registers `reg m`, for `m` below `N`, hold values of the expressions `want m`. -/
theorem has_all (hF : Facts b f pc len) (hb : ∀ r v, b.lookup r = some v → f r = v) (n N : Nat) (reg : Nat → Nat) (want : Nat → Ex) (hc : (List.range N).all (fun m => decide (ex pc len tab cut n (reg m) = want m)) = true) :
    ∀ m < N, Has f (want m) (f (reg m)) := fun m hm => by
  have := of_decide_eq_true (List.all_eq_true.1 hc m (List.mem_range.2 hm))
  rw [← this]; exact ex_has hF hb n _
end
end Lachesis.FA4Causal.V
