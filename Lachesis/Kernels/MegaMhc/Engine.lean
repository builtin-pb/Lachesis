import Kernels.MegaMhc.Walk

/-! # What a path says of a run

`move_ok`: a thread whose registers hold what the bank says does at its next step what `move` says, whether its line has a step or fails, as long as what `move` owes is so. The numbers `ρ` are the run's own: `told o k` is the `k`-th register that step `o` has written. -/

namespace Lachesis.MegaMhc
open Front Flow

variable {L : Type} {e : Env Nat L} {ρ : Valuation} {b b' : Bank} {s s' : State} {r : StepOut L} {code : Nat → Line} {cfg : Cfg} {o pc q : Nat} {i : Instr Nat}

theorem beq_dec (x y : Nat) : Nat.beq x y = decide (x = y) := Bool.eq_iff_iff.2 (by rw [Nat.beq_eq]; simp)

/-- The text's search for a set bit starts at bit 0. -/
def fromZero : AluOp → List (Src Nat) → Bool
  | .fns, [_, .imm 0, _] => true
  | _, _ => false

/-- The forms of a line that the text has. -/
def formed : Instr Nat → Bool
  | .alu o _ xs => (o.supports AluOp.bounded || fromZero o xs) && Nat.beq xs.length o.arity
  | .approx g _ _ xs => Nat.beq xs.length g.arity
  | .spin _ _ _ d _ body _ _ => go [d] body
  | .waitLoop _ _ _ _ _ _ body _ _ _ => body.isEmpty
  | .brx .. | .casSpin .. | .multimem .. | .tmapReplace .. | .cpFenceProxy .. | .tmapAcquire _ | .createPolicy .. | .clcQuery .. | .ldmatrix .. | .mmaSync .. | .activemask _ | .test .. => false
  | .bar _ _ f => match f with | .red .. => false | _ => true
  | .tcLd _ pk .. => !pk
  | .unpack _ ds _ => decide ds.Nodup
  | _ => true
where go (ws : List Nat) : LoopBody Nat → Bool
  | [] => true
  | (o, d, xs) :: body => detOp o && Nat.beq xs.length o.arity && xs.all (fun x => match x with | .reg r => ws.contains r | .imm _ => true | _ => false) && go (d :: ws) body

/-- The registers hold what the bank says. -/
def Has (ρ : Valuation) (b : Bank) (s : State) : Prop := ∀ ⦃x t⦄, b.get x = some t → s.regs x = some (t.eval ρ)

/-! ## Banks -/

theorem Bank.get_node {v : Option Term} {l r : Bank} {m : Nat} : (node v l r).get (m + 1) = if m % 2 = 0 then l.get (m / 2) else r.get (m / 2) := by
  simp only [get, beq_dec]; by_cases h : m % 2 = 0 <;> simp [h]

theorem Bank.get_nil {n : Nat} : nil.get n = none := by cases n <;> rfl

theorem Bank.get_set : ∀ {f : Nat} {b : Bank} {n x : Nat} {t : Term}, n < 2 ^ f - 1 → (set f b n t).get x = if x = n then some t else b.get x
  | 0, _, _, _, _, h => by simp at h
  | f + 1, b, n, x, t, h => by
    have h2 : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [Nat.pow_succ]; omega
    cases n with
    | zero => cases b <;> cases x <;> simp [set, get_node, get_nil, get]
    | succ m =>
      have hm : m / 2 < 2 ^ f - 1 := by omega
      cases b <;> cases x with
      | zero => simp only [set, beq_dec]; by_cases h0 : m % 2 = 0 <;> simp [h0, get]
      | succ y =>
        simp only [set, beq_dec]
        by_cases h0 : m % 2 = 0 <;> by_cases h1 : y % 2 = 0 <;> simp only [h0, h1, decide_true, decide_false, Bool.cond_true, Bool.cond_false, get_node, get_nil, ↓reduceIte, get_set hm] <;>
          (first
            | (by_cases h3 : y / 2 = m / 2
               · rw [ite_eq_left h3, ite_eq_left (by omega)]
               · rw [ite_eq_right h3, ite_eq_right (by omega)])
            | rw [ite_eq_right (by omega)]) 

/-! ## Operands -/

theorem rd_ok (hw : e.window = 0) (h : Has ρ b s) {a : Src Nat} {t : Term} (hr : rd b a = some t) : s.val e a = some (t.eval ρ) := by
  cases a with
  | reg x => exact h hr
  | imm n => cases hr; rfl
  | shared n => cases hr; change some (e.window + n) = _; rw [hw, Nat.zero_add]; rfl
  | disp x w k =>
    simp only [rd, Option.map_eq_some_iff] at hr
    obtain ⟨u, hu, rfl⟩ := hr
    have := h hu
    simp only [TState.val, this, Option.map_some]
    cases u <;> rfl

theorem rds_ok (hw : e.window = 0) (h : Has ρ b s) : ∀ {as : List (Src Nat)} {ts : List Term}, rds b as = some ts → as.mapM (s.val e) = some (ts.map (Term.eval ρ))
  | [], ts, hr => by cases hr; rfl
  | a :: as, ts, hr => by
    simp only [rds] at hr
    split at hr
    · cases hr
    · rename_i t ht
      split at hr
      · cases hr
      · rename_i us hu; cases hr
        simp [rd_ok hw h ht, rds_ok hw h hu]

theorem vals_set : ∀ {as : List (Src Nat)} {ns : List Nat}, as.mapM (s.val e) = some ns → ∀ a ∈ as, (s.val e a).isSome
  | a :: as, ns, h, x, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨n, h1, ms, h2, -⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [h1]; rfl
    · exact vals_set h2 x hx

/-! ## What a step does to the registers -/

theorem fold_some {α : Type} (k : α → Nat) (v : α → Nat) : ∀ (l : List α) (s : State) (d : Nat), (d ∈ l.map k ∨ (s.regs d).isSome) → ((l.foldl (fun t p => t.set (k p) (v p)) s).regs d).isSome
  | [], s, d, h => by simpa using h
  | a :: l, s, d, h => by
    refine fold_some k v l _ d ?_
    by_cases hd : d = k a
    · right; simp [TState.set, hd]
    · rcases h with h | h
      · left; simpa [hd] using h
      · right; simpa [TState.set, hd] using h

theorem meet_some {i : Instr Nat} {x : Nat} {ord ok : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev L))} {o : Option State}
    (h : meetStep e s i x ord told pick rest o ok = some (r, s')) (ho : ∀ s0, o = some s0 → ∀ d ∈ Instr.dsts i, (s0.regs d).isSome) : ∀ d ∈ Instr.dsts i, (s'.regs d).isSome := by
  intro d hd
  rcases Sym.meetStep_frame h with ⟨s0, h0, rfl⟩ | rfl
  · exact ho s0 h0 d hd
  · simp [TState.past, hd]

/-- The registers of a loop's body, which reads only what it has written. -/
theorem body_some : ∀ (body : LoopBody Nat) (ws : List Nat) (s : State), formed.go ws body = true → (∀ x ∈ ws, (s.regs x).isSome) →
    ∃ z, runBody (TState.val e) s body = some z ∧ ∀ x, x ∈ ws ∨ x ∈ body.map (·.2.1) → (z.regs x).isSome
  | [], ws, s, _, h2 => ⟨s, rfl, fun x hx => h2 x (by simpa using hx)⟩
  | (o, d, xs) :: body, ws, s, hf, h2 => by
    simp only [formed.go, Bool.and_eq_true, beq_dec, decide_eq_true_eq] at hf
    obtain ⟨⟨⟨ho, hl⟩, hx⟩, hg⟩ := hf
    have hv : ∃ ns, xs.mapM (s.val e) = some ns := by
      clear hl hg
      induction xs with
      | nil => exact ⟨[], rfl⟩
      | cons a xs ih =>
        rw [List.all_cons, Bool.and_eq_true] at hx
        obtain ⟨ns, hn⟩ := ih hx.2
        obtain ⟨n, hn'⟩ : ∃ n, s.val e a = some n := by
          have ha := hx.1
          cases a with
          | reg x => exact Option.isSome_iff_exists.1 (h2 x (by simpa using ha))
          | imm n => exact ⟨n, rfl⟩
          | shared => cases ha
          | disp => cases ha
        exact ⟨n :: ns, by simp [hn, hn']⟩
    obtain ⟨ns, hn⟩ := hv
    obtain ⟨z, hz, hz'⟩ := body_some body (d :: ws) (s.set d (o.apply ns)) hg
      (fun x hx => by by_cases hd : x = d <;> simp [TState.set, hd]; exact h2 x ((List.mem_cons.1 hx).resolve_left hd))
    refine ⟨z, by simp [runBody, hn, hl, detOp_unspec ho, hz], fun x hx => hz' x ?_⟩
    simp only [List.mem_cons, List.map_cons] at hx ⊢
    tauto

theorem took_some {i : Instr Nat} (hf : formed i = true) (ht : Took e s i r s') : ∀ d ∈ Instr.dsts i, (s'.regs d).isSome := by
  obtain ⟨told, pick, hst⟩ := ht
  intro d hd
  cases i <;> simp only [Instr.dsts, List.not_mem_nil, List.mem_singleton, formed, Bool.false_eq_true] at hd hf
  case bar f => cases f <;> simp at hd hf
  case ld => 
    simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨_, _, _, _, _, rfl⟩ := hst
    exact fold_some _ _ _ _ _ (.inl (by simpa using hd))
  case ldNc => 
    simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨_, _, _, _, _, rfl⟩ := hst
    exact fold_some _ _ _ _ _ (.inl (by simpa using hd))
  case unpack => 
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨_, _, _, rfl⟩ := hst
    exact fold_some _ _ _ _ _ (.inl (by simpa using hd))
  case alu | arrive | approx | atom | mapa =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
    (try casesm* _ ∧ _, ∃ _, _); subst_vars
    simp [TState.adv, TState.set]
  case waitLoop body _ _ _ =>
    obtain rfl := List.isEmpty_iff.1 hf
    simp only [Instr.step, iter, runBody, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
    (try casesm* _ ∧ _, ∃ _, _); subst_vars
    simp only [List.map_nil, List.mem_singleton] at hd
    simp [TState.adv, TState.set, hd]
  case spin sem sp k x a body p pos =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := hst
    obtain ⟨z, h1, h2⟩ := body_some (e := e) body [x] (s.set x ((told.own 1).loaded k (pick.num 1))) hf (fun y hy => by simp at hy; simp [TState.set, hy])
    simp only [iter, h1, Option.getD_some]
    exact h2 d (by simpa using hd)
  case shfl =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
    (try casesm* _ ∧ _, ∃ _, _)
    refine meet_some ‹_› (fun s0 h0 d hd => ?_) d (by simpa [Instr.dsts] using hd)
    obtain ⟨o, -, rfl⟩ := Option.map_eq_some_iff.1 h0
    simp only [Instr.dsts, List.mem_cons, List.not_mem_nil, or_false] at hd
    simp only [TState.set]; split <;> simp_all
  case vote | redux =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
    (try casesm* _ ∧ _, ∃ _, _)
    refine meet_some ‹_› (fun s0 h0 d hd => ?_) d (by simpa [Instr.dsts] using hd)
    cases h0
    simp only [Instr.dsts, List.mem_singleton] at hd
    simp [TState.set, hd]
  case elect =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
    (try casesm* _ ∧ _, ∃ _, _)
    refine meet_some ‹_› (fun s0 h0 d hd => ?_) d (by simpa [Instr.dsts] using hd)
    cases h0
    simp only [Instr.dsts, List.mem_cons, List.not_mem_nil, or_false] at hd
    simp only [TState.set]; split <;> simp_all
  case tcLd sh pk ds t o h' =>
    simp only [Instr.step, tcIssue, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨_, _, ls, hl, ⟨r1, z1⟩, hm, rfl, rfl⟩ := hst
    refine meet_some hm (fun s0 h0 d hd => ?_) d hd
    cases h0
    have hlen := tcCells_length hl
    obtain rfl : pk = false := by simpa using hf
    refine fold_some _ _ _ _ _ (.inl ?_)
    rw [show List.map (fun p : Nat × Nat => p.1) _ = _ from List.map_fst_zip (by simp [tcPack, hlen])]
    exact hd

/-- The lines whose steps go on to the next line, whatever they do. -/
def plain : Instr Nat → Bool
  | .bra _ | .exit | .trap => false
  | _ => true

theorem took_frame {i : Instr Nat} (hf : formed i = true) (hp : plain i = true) (ht : Took e s i r s') :
    (s'.pc = s.pc + 1 ∨ s'.pc = e.code.length) ∧ ∀ x ∉ Instr.dsts i, s'.regs x = s.regs x := by
  obtain ⟨told, pick, hst⟩ := ht
  by_cases ha : ∃ k a xs mb, i = .stAsync k a xs mb
  · obtain ⟨k, a, xs, mb, rfl⟩ := ha
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
    casesm* _ ∧ _, ∃ _, _; subst_vars
    exact ⟨.inl rfl, fun _ _ => rfl⟩
  by_cases ha' : ∃ sem k o a x mb, i = .redAsync sem k o a x mb
  · obtain ⟨sem, k, o, a, x, mb, rfl⟩ := ha'
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
    casesm* _ ∧ _, ∃ _, _; subst_vars
    exact ⟨.inl rfl, fun _ _ => rfl⟩
  · have hw : Sym.writes i = some (Instr.dsts i) := by
      cases i <;> simp only [plain, formed, Bool.false_eq_true] at hp hf <;> first | rfl | exact absurd ⟨_, _, _, _, rfl⟩ ha | exact absurd ⟨_, _, _, _, _, _, rfl⟩ ha'
    rcases Sym.step_frame hw hst with ⟨h1, h2⟩ | ⟨-, h1, h2⟩
    · exact ⟨.inl h1, h2⟩
    · exact ⟨.inr h1, h2⟩

theorem unpack_regs {n w : Nat} : ∀ (ds : List Nat) (j : Nat) (s : State), ds.Nodup → ∀ i d, ds[i]? = some d → ((ds.zipIdx j).foldl (fun t (d, i) => t.set d (bits n (i * w) w)) s).regs d = some (bits n ((j + i) * w) w)
  | [], _, _, _, i, d, h => by simp at h
  | x :: ds, j, s, hn, i, d, h => by
    rw [List.nodup_cons] at hn
    simp only [List.zipIdx_cons, List.foldl_cons]
    cases i with
    | zero =>
      obtain rfl : x = d := by simpa using h
      rw [(Sym.set_frame (fun p : Nat × Nat => p.1) (fun p => bits n (p.2 * w) w) (ds := ds) (ds.zipIdx (j + 1)) (fun p hp => List.fst_mem_of_mem_zipIdx hp) _).2 x hn.1]
      simp [TState.set]
    | succ i =>
      rw [unpack_regs ds (j + 1) _ hn.2 i d (by simpa using h)]
      congr 3; omega

theorem gives_some {o : AluOp} {xs : List (Src Nat)} {ns : List Nat} (h : (o.supports AluOp.bounded || fromZero o xs) = true) (hn : xs.mapM (s.val e) = some ns) : ∃ n, o.gives ns n := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact o.exists_result h ns
  · match o, xs, h with
    | .fns, [a, .imm 0, c], _ =>
      simp only [List.mapM_cons, List.mapM_nil, TState.val, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hn
      obtain ⟨x, -, _, ⟨_, rfl, _, ⟨y, -, _, rfl, rfl⟩, rfl⟩, rfl⟩ := hn
      cases hu : AluOp.unspec .fns [x, 0, y] with
      | none => exact ⟨AluOp.apply .fns [x, 0, y], by simp only [AluOp.gives, hu, beq_self_eq_true]⟩
      | some ok =>
        refine ⟨0, ?_⟩
        simp only [AluOp.gives, hu]
        simp only [AluOp.unspec, AluOp.lanes] at hu
        split at hu
        · simp at *
        · split at hu <;> simp at hu; subst hu; decide


/-! ## One step -/

def isEnd : Instr Nat → Bool | .exit | .trap => true | _ => false

/-- A line as the text has them: an end is under no guard. -/
def lineOk (l : Line) : Bool := formed l.2 && (l.1.isNone || !isEnd l.2) && Nat.ble l.2.dsts.length 8 && l.2.dsts.all fun d => Nat.blt d 8191

theorem fold_ok {op : AluOp} {ts : List Term} {t : Term} (h : fold op ts = some t) : t.eval ρ = op.apply (ts.map (Term.eval ρ)) := by
  have hf {n : Nat} {k : Nat → Option Term} : force n k = k n := by cases n <;> rfl
  unfold fold at h
  split at h <;> (try simp only [hf] at h) <;> (try (split at h)) <;> (try cases h) <;> (try rfl) <;> simp [Term.eval, AluOp.apply]

theorem comp_ok {op : AluOp} {ts : List Term} {t : Term} (h : comp o op ts = (t, true)) : detOp op = true ∧ t.eval ρ = op.apply (ts.map (Term.eval ρ)) := by
  unfold comp at h
  cases hd : detOp op with
  | false => rw [hd] at h; simp at h
  | true =>
    refine ⟨rfl, ?_⟩
    rw [hd] at h; simp only [Bool.cond_true] at h
    split at h
    · rename_i n hf; cases h; exact fold_ok hf
    · rename_i u _ hf
      split at h
      · cases h; exact fold_ok hf
      · simp at h
    · simp at h

theorem comp_told {op : AluOp} {ts : List Term} {t : Term} (h : comp o op ts = (t, false)) : t = .var (told o 0) := by
  unfold comp at h
  cases hd : detOp op with
  | false => rw [hd] at h; simp at h; exact h.symm
  | true =>
    rw [hd] at h; simp only [Bool.cond_true] at h
    split at h
    · simp at h
    · split at h <;> simp at h; exact h.symm
    · simp at h; exact h.symm

theorem get_putAll {f : Nat → Term} : ∀ {ds : List Nat} {b : Bank} {j x : Nat} {t : Term}, (∀ d ∈ ds, d < 8191) →
    ((ds.zipIdx j).foldl (fun b (d, k) => b.put d (f k)) b).get x = some t → (∃ k, ds[k]? = some x ∧ t = f (j + k)) ∨ x ∉ ds ∧ b.get x = some t
  | [], _, _, _, _, _, h => .inr ⟨by simp, h⟩
  | d :: ds, b, j, x, t, hd, h => by
    simp only [List.zipIdx_cons, List.foldl_cons] at h
    rcases get_putAll (fun d h => hd d (.tail _ h)) h with ⟨k, h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨k + 1, by simpa using h1, by rw [h2]; congr 1; omega⟩
    · rw [Bank.put, Bank.get_set (by have := hd d (.head _); omega)] at h2
      split at h2
      · rename_i he; cases h2; exact .inl ⟨0, by simp [he], by simp⟩
      · rename_i he; exact .inr ⟨by simp [he, h1], h2⟩

def Owe.holds (ρ : Valuation) : Owe → Prop
  | .way t on => (t.eval ρ != 0) = on
  | .same t u => t.eval ρ = u.eval ρ

/-- The numbers that step `o` has written are the registers' past it. -/
def Told (ρ : Valuation) (o : Nat) (i : Instr Nat) (s' : State) : Prop := ∀ (k d n : Nat), i.dsts[k]? = some d → s'.regs d = some n → ρ (told o k) = n

/-- An item is what the thread finds at its line. -/
structure Item.Is (e : Env Nat L) (ρ : Valuation) (l : Line) (it : Item) (s : State) : Prop where
  pc : s.pc = it.pc
  guard : Guard.eval e s l.1 = some (it.on.elim true fun p => (p.1.eval ρ != 0) == p.2)
  args : l.2.srcs.mapM (s.val e) = some (it.args.map (Term.eval ρ))

theorem Has.put (h : Has ρ b s) {d n : Nat} {t : Term} (hd : d < 8191) (ht : t.eval ρ = n) : Has ρ (b.put d t) (s.set d n).adv := by
  intro x u hx
  rw [Bank.put, Bank.get_set (by omega)] at hx
  simp only [TState.adv, TState.set]
  split at hx
  · rename_i he; cases hx; subst he; simp [ht]
  · rename_i he; rw [ite_eq_right he]; exact h hx

/-- What a line that does something leaves. -/
theorem effect (hw : e.window = 0) {g : Guard Nat} {i : Instr Nat} (hc : e.code[s.pc]? = some (g, i)) (hf : lineOk (g, i) = true) (hp : plain i = true)
    {ns ms : List Nat} (hg : (Guard.srcs g).mapM (s.val e) = some ms) (ha : i.srcs.mapM (s.val e) = some ns) (hn : Next e s r s') :
    (s'.pc = s.pc + 1 ∨ s'.pc = e.code.length) ∧ (∀ x ∉ i.dsts, s'.regs x = s.regs x) ∧
      (Guard.eval e s g = some true → ∀ x ∈ i.dsts, (s'.regs x).isSome) ∧
      (Guard.eval e s g ≠ some true → s'.regs = s.regs ∨ ∀ x ∈ i.dsts, (s'.regs x).isSome) := by
  simp only [lineOk, Bool.and_eq_true] at hf
  rcases hn with hv | hv
  · unfold Valid at hv; rw [hc] at hv
    obtain ⟨told, pick, hst⟩ := hv
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
    obtain ⟨g0, hg0, hst⟩ := hst
    cases g0 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
      obtain ⟨-, rfl⟩ := hst
      refine ⟨.inl rfl, fun _ _ => rfl, fun h => ?_, fun _ => .inl rfl⟩
      have h : Guard.eval e s g = some true := h
      rw [hg0] at h; cases h
    | true =>
      have ht : Took e s i r s' := ⟨told, pick, by simpa using hst⟩
      obtain ⟨h1, h2⟩ := took_frame hf.1.1.1 hp ht
      exact ⟨h1, h2, fun _ => took_some hf.1.1.1 ht, fun _ => .inr (took_some hf.1.1.1 ht)⟩
  · obtain ⟨-, hu, hr⟩ := hv.of_set hc (fun a h => (List.mem_append.1 h).elim (vals_set hg a) (vals_set ha a))
    refine ⟨by rw [hu]; dsimp only; split <;> simp, fun x hx => ?_, fun _ x hx => ?_, fun _ => .inr fun x hx => ?_⟩ <;>
    · have := hr x
      first | rwa [ite_eq_right hx] at this | rwa [ite_eq_left hx] at this

theorem Has.putAll (h : Has ρ b s) {ds : List Nat} {f : Nat → Term} (hd : ∀ d ∈ ds, d < 8191) (h1 : ∀ x ∉ ds, s'.regs x = s.regs x) (h2 : ∀ (k d : Nat), ds[k]? = some d → s'.regs d = some ((f k).eval ρ)) : Has ρ (putAll b ds f) s' := by
  intro x t hx
  rcases get_putAll hd hx with ⟨k, h3, rfl⟩ | ⟨h3, h4⟩
  · rw [Nat.zero_add]; exact h2 k x h3
  · rw [h1 x h3]; exact h h4

/-- A line of arithmetic of a sure result, or one that takes a number apart, or a branch, has a step and records nothing. -/
theorem quiet (hc : e.code[s.pc]? = some (none, i)) (hcan : Can e s i) (hr : ∀ r s', Took e s i r s' → r = ⟨[], []⟩) (hn : Next e s r s') : Took e s i r s' ∧ r = ⟨[], []⟩ := by
  rcases hn with hv | hv
  · have := took hc rfl hv; exact ⟨this, hr _ _ this⟩
  · obtain ⟨r, z, hz⟩ := hcan.valid hc rfl
    exact (hv.noStep.2 r z hz).elim

/-- What a step of a path gives: its items are the thread's line and operands, a step of no item records nothing, and where all that it owes is so the thread goes on along the path, or has come to its end. -/
structure Moved (e : Env Nat L) (ρ : Valuation) (l : Line) (o q : Nat) (b' : Bank) (is : List Item) (ws : List (Nat × Owe)) (s : State) (r : StepOut L) (s' : State) : Prop where
  items : ∀ it ∈ is, it.o = o ∧ it.Is e ρ l s
  quiet : is = [] → r = ⟨[], []⟩
  on : (∀ w ∈ ws, w.2.holds ρ) → s'.pc = q ∧ Has ρ b' s' ∨ s'.pc = e.code.length

theorem alu_can {op : AluOp} {d : Nat} {xs : List (Src Nat)} {ns : List Nat} (hf : formed (.alu op d xs) = true) (hn : xs.mapM (s.val e) = some ns) : Can e s (.alu op d xs) := by
  simp only [formed, Bool.and_eq_true, beq_dec, decide_eq_true_eq] at hf
  obtain ⟨y, hy⟩ := gives_some hf.1 hn
  exact ⟨.all, .all y, ⟨[], []⟩, (s.set d y).adv, by simp [Instr.step, hn, hf.2, hy, guard]⟩

theorem alu_took {op : AluOp} {d : Nat} {xs : List (Src Nat)} {ns : List Nat} (hn : xs.mapM (s.val e) = some ns) (ht : Took e s (.alu op d xs) r s') : r = ⟨[], []⟩ ∧ ∃ y, op.gives ns y ∧ s' = (s.set d y).adv := by
  obtain ⟨told, pick, hst⟩ := ht
  simp only [Instr.step, hn, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.guard_eq_some', Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
  obtain ⟨-, ⟨-, hg⟩, rfl, rfl⟩ := hst
  exact ⟨rfl, _, hg, rfl⟩

theorem gives_det {op : AluOp} (h : detOp op = true) {ns : List Nat} {y : Nat} (hg : op.gives ns y) : y = op.apply ns := by
  simpa [AluOp.gives, detOp_unspec h] using hg

theorem mapM_some {α β : Type} {f : α → Option β} : ∀ {l : List α} {bs : List β}, l.mapM f = some bs → ∀ a ∈ l, ∃ b, f a = some b
  | a :: l, bs, h, x, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, h1, ys, h2, -⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨y, h1⟩
    · exact mapM_some h2 x hx

theorem lineOk_parts {g : Guard Nat} {i : Instr Nat} (hf : lineOk (g, i) = true) : formed i = true ∧ i.dsts.length ≤ 8 ∧ ∀ d ∈ i.dsts, d < 8191 := by
  unfold lineOk at hf
  simp only [Bool.and_eq_true, List.all_eq_true, Nat.blt_eq, Nat.ble_eq] at hf
  exact ⟨hf.1.1.1, hf.1.2, hf.2⟩

theorem next_took {g : Guard Nat} (hc : e.code[s.pc]? = some (g, i)) (hg : Guard.eval e s g = some true) (hn : Next e s r s') (hcan : Can e s i) : Took e s i r s' := by
  rcases hn with hv | hv
  · exact took hc hg hv
  · obtain ⟨r, z, hz⟩ := hcan.valid hc hg
    exact (hv.noStep.2 r z hz).elim

theorem next_skip {g : Guard Nat} (hc : e.code[s.pc]? = some (g, i)) (hg : Guard.eval e s g = some false) (hn : Next e s r s') : r = ⟨[], []⟩ ∧ s' = s.adv := by
  obtain ⟨h1, h2⟩ := skip (e := e) (s := s) hc hg
  rcases hn with hv | hv
  · exact h2 _ _ hv
  · exact (hv.noStep.2 _ _ h1).elim

theorem adv_same {d n : Nat} (h : s.regs d = some n) : s.adv = (s.set d n).adv := by
  simp only [TState.adv, TState.set]; congr 1; funext x; split
  · rename_i he; rw [he, h]
  · rfl

section
variable {g : Guard Nat} (hw : e.window = 0) (hc : e.code[s.pc]? = some (g, i)) (hf : lineOk (g, i) = true) (h : Has ρ b s) (hn : Next e s r s') (hρ : Told ρ o i s') {ts : List Term} {t : Term} {pos : Bool}
include hw hc hf h hn hρ

theorem alu_moved {op : AluOp} {d : Nat} {xs : List (Src Nat)} (hi : i = .alu op d xs) (hG : Guard.eval e s g = some true) (hts : rds b xs = some ts) {u : Term} {ok : Bool} (hcm : comp o op ts = (u, ok)) :
    Moved e ρ (g, i) o (s.pc + 1) (b.put d u) (bif ok then [] else [⟨o, s.pc, none, ts⟩]) [] s r s' ∧ ∀ v, u.eval ρ = v.eval ρ → Has ρ (b.put d v) s' := by
  subst hi
  obtain ⟨hfm, h8, hd⟩ := lineOk_parts hf
  have hv := rds_ok hw h hts
  obtain ⟨rfl, y, hy, rfl⟩ := alu_took hv (next_took hc hG hn (alu_can hfm hv))
  have hd := hd d (.head _)
  have hu : u.eval ρ = y := by
    cases ok with
    | true => obtain ⟨h1, h2⟩ := comp_ok (ρ := ρ) hcm; rw [h2, gives_det h1 hy]
    | false => rw [comp_told hcm]; exact hρ 0 d y rfl (by simp [TState.adv, TState.set])
  refine ⟨⟨?_, fun _ => rfl, fun _ => .inl ⟨rfl, h.put hd hu⟩⟩, fun v hv => h.put hd (hv.symm.trans hu)⟩
  cases ok with
  | true => simp
  | false => intro it hit; obtain rfl := List.mem_singleton.1 hit; exact ⟨rfl, rfl, hG, hv⟩

theorem alu_moved_if {op : AluOp} {d : Nat} {xs : List (Src Nat)} (hi : i = .alu op d xs) (hG : Guard.eval e s g = some ((t.eval ρ != 0) == pos)) (hts : rds b xs = some ts) {old : Term} (hold : b.get d = some old) {u : Term} {ok : Bool} (hcm : comp o op ts = (u, ok)) :
    Moved e ρ (g, i) o (s.pc + 1) (b.put d (bif ok then (bif pos then .ternary .selp u old t else .ternary .selp old u t) else .var (told o 0))) (bif ok then [] else [⟨o, s.pc, some (t, pos), ts⟩]) [] s r s' := by
  subst hi
  obtain ⟨hfm, h8, hd⟩ := lineOk_parts hf
  have hv := rds_ok hw h hts
  have hd := hd d (.head _)
  have hreg := h hold
  have hcase : r = ⟨[], []⟩ ∧ ∃ y, s' = (s.set d y).adv ∧ (((t.eval ρ != 0) == pos) = true ∧ op.gives (ts.map (Term.eval ρ)) y ∨ ((t.eval ρ != 0) == pos) = false ∧ y = old.eval ρ) := by
    cases hg : ((t.eval ρ != 0) == pos) with
    | false => obtain ⟨h1, h2⟩ := next_skip hc (by rw [hG, hg]) hn; exact ⟨h1, _, h2.trans (adv_same hreg), .inr ⟨rfl, rfl⟩⟩
    | true => obtain ⟨h1, y, h2, h3⟩ := alu_took hv (next_took hc (by rw [hG, hg]) hn (alu_can hfm hv)); exact ⟨h1, y, h3, .inl ⟨rfl, h2⟩⟩
  obtain ⟨hr, y, rfl, hy⟩ := hcase
  cases ok with
  | true =>
    refine ⟨nofun, fun _ => hr, fun _ => .inl ⟨rfl, h.put hd ?_⟩⟩
    obtain ⟨h1, h2⟩ := comp_ok (ρ := ρ) hcm
    simp only [Bool.cond_true]
    have hy' : y = if ((t.eval ρ != 0) == pos) = true then u.eval ρ else old.eval ρ := by
      rcases hy with ⟨hg, hy⟩ | ⟨hg, hy⟩ <;> rw [hg]
      · rw [gives_det h1 hy, h2]; rfl
      · exact hy
    rw [hy']
    cases pos <;> by_cases h0 : t.eval ρ = 0 <;> simp [Term.eval, AluOp.apply, h0]
  | false =>
    refine ⟨fun it hit => ?_, fun _ => hr, fun _ => .inl ⟨rfl, h.put hd (hρ 0 d y rfl (by simp [TState.adv, TState.set]))⟩⟩
    obtain rfl := List.mem_singleton.1 hit; exact ⟨rfl, rfl, hG, hv⟩

theorem other_moved (hp : plain i = true) (hG : Guard.eval e s g = some true) (hts : rds b i.srcs = some ts) :
    Moved e ρ (g, i) o (s.pc + 1) (putAll b i.dsts fun k => (cfg.say s.pc k ts).getD (.var (told o k))) [⟨o, s.pc, none, ts⟩]
      (i.dsts.zipIdx.filterMap fun (_, k) => (cfg.say s.pc k ts).map fun t => (o, Owe.same (.var (told o k)) t)) s r s' := by
  obtain ⟨hfm, h8, hd⟩ := lineOk_parts hf
  have hms : ∃ ms, (Guard.srcs g).mapM (s.val e) = some ms := by
    cases g with
    | none => exact ⟨[], rfl⟩
    | some p => simp only [Guard.eval, Option.map_eq_some_iff] at hG; obtain ⟨v, h1, -⟩ := hG; exact ⟨[v], by simp [Guard.srcs, h1]⟩
  obtain ⟨ms, hms⟩ := hms
  obtain ⟨h1, h2, h3, -⟩ := effect hw hc hf hp hms (rds_ok hw h hts) hn
  refine ⟨fun it hit => ?_, nofun, fun how => ?_⟩
  · obtain rfl := List.mem_singleton.1 hit; exact ⟨rfl, rfl, hG, rds_ok hw h hts⟩
  rcases h1 with h1 | h1
  · refine .inl ⟨h1, h.putAll hd h2 fun k d hk => ?_⟩
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (h3 hG d (List.mem_of_getElem? hk))
    rw [hn, ← hρ k d n hk hn]
    cases hsay : cfg.say s.pc k ts with
    | none => rfl
    | some u =>
      refine congrArg some (how (o, .same (.var (told o k)) u) ?_)
      exact List.mem_filterMap.2 ⟨(d, k), List.mem_zipIdx_iff_getElem?.2 hk, by simp [hsay]⟩
  · exact .inr h1

theorem other_moved_if (hp : plain i = true) (hG : Guard.eval e s g = some ((t.eval ρ != 0) == pos)) (hts : rds b i.srcs = some ts) {olds : List Term} (hold : i.dsts.mapM b.get = some olds) :
    Moved e ρ (g, i) o (s.pc + 1) (putAll b i.dsts fun k => .var (told o k)) [⟨o, s.pc, some (t, pos), ts⟩] [] s r s' := by
  obtain ⟨hfm, h8, hd⟩ := lineOk_parts hf
  have hms : ∃ ms, (Guard.srcs g).mapM (s.val e) = some ms := by
    cases g with
    | none => exact ⟨[], rfl⟩
    | some p => simp only [Guard.eval, Option.map_eq_some_iff] at hG; obtain ⟨v, h1, -⟩ := hG; exact ⟨[v], by simp [Guard.srcs, h1]⟩
  obtain ⟨ms, hms⟩ := hms
  obtain ⟨h1, h2, h3, h4⟩ := effect hw hc hf hp hms (rds_ok hw h hts) hn
  refine ⟨fun it hit => ?_, nofun, fun how => ?_⟩
  · obtain rfl := List.mem_singleton.1 hit; exact ⟨rfl, rfl, hG, rds_ok hw h hts⟩
  rcases h1 with h1 | h1
  · refine .inl ⟨h1, h.putAll hd h2 fun k d hk => ?_⟩
    have hset : (s'.regs d).isSome := by
      have hm := List.mem_of_getElem? hk
      by_cases hg : Guard.eval e s g = some true
      · exact h3 hg d hm
      · rcases h4 hg with h4 | h4
        · rw [h4]
          obtain ⟨t, ht⟩ := mapM_some hold d hm
          rw [h ht]; rfl
        · exact h4 d hm
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hset
    rw [hn, ← hρ k d n hk hn]; rfl
  · exact .inr h1
end

theorem move_ok (hw : e.window = 0) {g : Guard Nat} {i : Instr Nat} (hc : e.code[s.pc]? = some (g, i)) (hf : lineOk (g, i) = true) (h : Has ρ b s) {is : List Item} {ws : List (Nat × Owe)}
    (hm : move cfg o s.pc b (g, i) = some (q, b', is, ws)) (hn : Next e s r s') (hρ : Told ρ o i s') : Moved e ρ (g, i) o q b' is ws s r s' := by
  unfold move at hm
  simp only [Option.bind_eq_some_iff] at hm
  obtain ⟨⟨known, t, pos⟩, hgd, hm⟩ := hm
  have hG : Guard.eval e s g = some (known.getD ((t.eval ρ != 0) == pos)) := by
    cases g with
    | none => cases hgd; rfl
    | some p =>
      obtain ⟨p, pos'⟩ := p
      simp only [Option.map_eq_some_iff] at hgd
      obtain ⟨u, hu, hgd⟩ := hgd
      simp only [Guard.eval, TState.val, h hu, Option.map_some]
      split at hgd <;> cases hgd <;> rfl
  cases known with
  | some a =>
    cases a with
    | false => cases hm; obtain ⟨rfl, rfl⟩ := next_skip hc hG hn; exact ⟨nofun, fun _ => rfl, fun _ => .inl ⟨rfl, h⟩⟩
    | true =>
      by_cases hp : plain i = true
      swap
      · cases i <;> simp only [plain, not_true_eq_false] at hp
        case bra q' =>
          cases hm
          obtain ⟨told, pick, hst⟩ := next_took hc hG hn ⟨.all, .all, _, _, rfl⟩
          cases hst
          exact ⟨nofun, fun _ => rfl, fun _ => .inl ⟨rfl, h⟩⟩
        case exit =>
          cases hm
          obtain ⟨told, pick, hst⟩ := next_took hc hG hn ⟨.all, .all, _, _, rfl⟩
          cases hst
          exact ⟨fun it hit => by obtain rfl := List.mem_singleton.1 hit; exact ⟨rfl, rfl, hG, rfl⟩, nofun, fun _ => .inr rfl⟩
        case trap =>
          cases hm
          refine ⟨fun it hit => by obtain rfl := List.mem_singleton.1 hit; exact ⟨rfl, rfl, hG, rfl⟩, nofun, fun _ => .inr ?_⟩
          rcases hn with hv | hv
          · obtain ⟨_, _, hst⟩ := took hc hG hv; cases hst
          · obtain ⟨-, hu, -⟩ := hv.of_set hc (by cases g with
              | none => simp [Guard.srcs, Instr.srcs]
              | some p => simp only [Guard.eval, Option.map_eq_some_iff] at hG; obtain ⟨v, h1, -⟩ := hG; simp [Guard.srcs, Instr.srcs, h1])
            rw [hu]; rfl
      · cases i
        case alu op d xs =>
          simp only [Option.map_eq_some_iff] at hm
          obtain ⟨ts, hts, hm⟩ := hm
          cases hcm : comp o op ts with
          | mk u ok =>
            obtain ⟨h1, h2⟩ := alu_moved hw hc hf h hn hρ rfl hG hts hcm
            rw [hcm] at hm
            simp only at hm
            split at hm <;> cases hm
            · exact ⟨h1.items, h1.quiet, fun how => (h1.on nofun).imp_left fun h3 => ⟨h3.1, h2 _ (how _ (.head _))⟩⟩
            · exact h1
        case unpack w ds a =>
          obtain ⟨hfm, h8, hd⟩ := lineOk_parts hf
          simp only [Option.map_eq_some_iff] at hm
          obtain ⟨u, hu, hm⟩ := hm
          cases hm
          have hv := rd_ok hw h hu
          obtain ⟨told, pick, hst⟩ := next_took hc hG hn ⟨.all, .all, _, _, by simp only [Instr.step, hv]; rfl⟩
          simp only [Instr.step, hv, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
          obtain ⟨rfl, rfl⟩ := hst
          have hfr := Sym.set_frame (fun p : Nat × Nat => p.1) (fun p => bits (u.eval ρ) (p.2 * w) w) (ds := ds) ds.zipIdx (fun p hp => List.fst_mem_of_mem_zipIdx hp) s
          refine ⟨nofun, fun _ => rfl, fun _ => .inl ⟨congrArg (· + 1) hfr.1, h.putAll hd hfr.2 fun k d hk => ?_⟩⟩
          refine (unpack_regs ds 0 s (by simpa [formed] using hfm) k d hk).trans ?_
          rw [Nat.zero_add]
          cases u <;> simp [Flow.part, Term.eval]
        case bra | exit | trap => cases hp
        all_goals
          simp only [Option.bind_eq_some_iff] at hm
          obtain ⟨ts, hts, hm⟩ := hm
          cases hm
          exact other_moved hw hc hf h hn hρ hp hG hts
  | none =>
    simp only [Option.getD_none] at hG
    by_cases hp : plain i = true
    swap
    · cases i <;> simp only [plain, not_true_eq_false] at hp
      case bra q' =>
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hm
        obtain ⟨a, ha, rfl, rfl, rfl, rfl⟩ := hm
        have h2 : r = ⟨[], []⟩ ∧ (s'.pc = if (t.eval ρ != 0) == pos then q' else s.pc + 1) ∧ s'.regs = s.regs := by
          cases hv : ((t.eval ρ != 0) == pos) with
          | false => obtain ⟨rfl, rfl⟩ := next_skip hc (by rw [hG, hv]) hn; exact ⟨rfl, rfl, rfl⟩
          | true =>
            obtain ⟨told, pick, hst⟩ := next_took hc (by rw [hG, hv]) hn ⟨.all, .all, _, _, rfl⟩
            cases hst; exact ⟨rfl, rfl, rfl⟩
        refine ⟨nofun, fun _ => h2.1, fun how => .inl ⟨?_, fun x t hx => by rw [h2.2.2]; exact h hx⟩⟩
        have := how _ (.head _)
        simp only [Owe.holds] at this
        rw [h2.2.1, this]
        cases a <;> cases pos <;> rfl
      case exit | trap =>
        cases g with
        | none => cases hgd
        | some p => simp [lineOk, isEnd] at hf
    · cases i
      case alu op d xs =>
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
        obtain ⟨ts, hts, old, hold, hm⟩ := hm
        cases hcm : comp o op ts with
        | mk u ok =>
          have h1 := alu_moved_if hw hc hf h hn hρ rfl hG hts hold hcm
          rw [hcm] at hm
          cases ok <;> cases hm <;> exact h1
      case bra | exit | trap => cases hp
      all_goals
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
        obtain ⟨ts, hts, olds, hold, hm⟩ := hm
        cases hm
        exact other_moved_if hw hc hf h hn hρ hp hG hts hold

end Lachesis.MegaMhc
