import Kernels.MegaMoeEightGpus.Code
import Proofs.Kit.Flow.Silent
import Proofs.Kit.Sym
import Proofs.Kit.Ordinary
import Proofs.Kit.Warp.Uniform

/-!
# The text run symbolically

At the head of each block of lines a bank gives the registers that are still read as terms over named numbers: the launch's registers, what a line was told or picked (`ans p k`, the `k`-th register that line `p` writes), and, where paths meet with different terms, a number of the block's own. `scan` runs the lines on the banks; one check of all lines (`Checked`) gives every thread, whatever it is told and past lines that fail, registers that hold what the terms say (`Engine.follow`).
-/

namespace Lachesis.MegaMoeEightGpus
open Front Flow

abbrev Bk := List (Nat × Term)

theorem beq_dec (x y : Nat) : Nat.beq x y = decide (x = y) := Bool.eq_iff_iff.2 (by rw [Nat.beq_eq]; simp)
theorem blt_dec (x y : Nat) : Nat.blt x y = decide (x < y) := Bool.eq_iff_iff.2 (by rw [Nat.blt_eq]; simp)
theorem ble_dec (x y : Nat) : Nat.ble x y = decide (x ≤ y) := Bool.eq_iff_iff.2 (by rw [Nat.ble_eq]; simp)

def look : Bk → Nat → Option Term
  | [], _ => none
  | (x, t) :: b, r => bif Nat.beq x r then some t else look b r

/-- The number of register `k` that line `p` writes. -/
def ans (p k : Nat) : Nat := 100 + 8 * p + k

def rd (b : Bk) : Src Nat → Option Term
  | .reg r => look b r
  | .imm n => some (.lit n)
  | .shared n => bif Nat.blt n (2 ^ 32) then some (.disp (.var 4) 64 n) else none
  | .disp r w k => (look b r).map fun
    | .lit n => .lit (ofInt w (n + k))
    | t => .disp t w k

def _root_.Lachesis.Flow.Term.avoids (lo hi : Nat) : Term → Bool
  | .lit _ => true
  | .var i => Nat.blt i lo || Nat.ble hi i
  | .unary _ x | .part x _ _ | .disp x _ _ => avoids lo hi x
  | .binary _ x y => avoids lo hi x && avoids lo hi y
  | .ternary _ x y z => avoids lo hi x && avoids lo hi y && avoids lo hi z

/-- A term of at most `n` parts. -/
def _root_.Lachesis.Flow.Term.fuel : Term → Nat → Option Nat
  | .lit _, n | .var _, n => bif Nat.beq n 0 then none else some (n - 1)
  | .unary _ x, n | .part x _ _, n | .disp x _ _, n => bif Nat.beq n 0 then none else fuel x (n - 1)
  | .binary _ x y, n => bif Nat.beq n 0 then none else (fuel x (n - 1)).bind (fuel y)
  | .ternary _ x y z, n => bif Nat.beq n 0 then none else ((fuel x (n - 1)).bind (fuel y)).bind (fuel z)

def told (p : Nat) (ds : List Nat) : Bk := ds.zipIdx.map fun (d, i) => (d, .var (ans p i))

def comp (p : Nat) (o : AluOp) (ts : List Term) : Term :=
  match compute id o (ts.map some) with
  | some t => if (t.fuel 40).isSome then t else .var (ans p 0)
  | none => .var (ans p 0)

/-- The bank past line `p`. -/
def evolve (p : Nat) (b : Bk) : Bk :=
  match line p with
  | (none, .alu o d xs) => match xs.mapM (rd b) with
    | some ts => (d, comp p o ts) :: b
    | none => b
  | (none, .unpack w ds a) => match rd b a with
    | some t => (ds.zipIdx.map fun (d, i) => (d, .part t (i * w) w)) ++ b
    | none => b
  | (_, i) => told p (Instr.dsts i) ++ b

def isJump : Instr Nat → Bool | .bra _ => true | _ => false

/-- The text's search for a set bit starts at bit 0. -/
def fromZero : AluOp → List (Src Nat) → Bool
  | .fns, [_, .imm 0, _] => true
  | _, _ => false

/-- What the check asks of a line: every operand a number, and a form that the text has. -/
def formed (b : Bk) : Instr Nat → Bool
  | .alu o _ xs => (o.supports AluOp.bounded || fromZero o xs) && Nat.beq xs.length o.arity
  | .approx g _ _ xs => Nat.beq xs.length g.arity
  | .spin _ _ _ d _ body _ _ => go b [d] body
  | .waitLoop _ _ _ _ _ _ body _ _ _ => body.isEmpty
  | .brx .. | .casSpin .. | .multimem .. | .redAsync .. | .tmapReplace .. | .cpFenceProxy .. | .tmapAcquire _ | .createPolicy .. | .clcQuery .. | .ldmatrix .. | .mmaSync .. | .activemask _ | .test .. => false
  | .bar _ _ f => match f with | .red .. => false | _ => true
  | .tcLd _ pk .. => !pk
  | .unpack _ ds _ => decide ds.Nodup
  | _ => true
where go (b : Bk) (ws : List Nat) : LoopBody Nat → Bool
  | [] => true
  | (o, d, xs) :: body => detOp o && Nat.beq xs.length o.arity && xs.all (fun x => match x with | .reg r => ws.contains r || (look b r).isSome | .imm _ => true | _ => false) && go b (d :: ws) body

def lineOk (p : Nat) (b : Bk) : Bool :=
  let (g, i) := line p
  (Guard.srcs g ++ i.srcs).all (fun a => (rd b a).isSome) && formed b i && Nat.ble (Instr.dsts i).length 8 &&
    (g.isNone || isJump i || (Instr.dsts i).all fun d => (look b d).isSome)

/-- The valuation past line `p`, the thread's state there being `s`. -/
def bump (p : Nat) (s : State) (ρ : Valuation) : Valuation := fun v =>
  if ans p 0 ≤ v ∧ v < ans p 8 then (((Instr.dsts (line p).2)[v - ans p 0]?).bind s.regs).getD 0 else ρ v

def Has (ρ : Valuation) (b : Bk) (s : State) : Prop := ∀ ⦃x t⦄, look b x = some t → s.regs x = some (t.eval ρ)

def Clear (lo hi : Nat) (b : Bk) : Prop := ∀ x t, look b x = some t → t.avoids lo hi = true

variable {e : Env Nat Loc} {ρ ρ' : Valuation} {b : Bk} {s s' : State} {r : StepOut Loc} {p : Nat}

theorem look_cons {x r : Nat} {t : Term} : look ((x, t) :: b) r = if x = r then some t else look b r := by
  simp only [look, beq_dec]
  by_cases h : x = r <;> simp [h]

theorem look_append {a : Bk} {r : Nat} : look (a ++ b) r = (look a r).or (look b r) := by
  induction a with
  | nil => simp [look]
  | cons z a ih => obtain ⟨x, t⟩ := z; rw [List.cons_append, look_cons, look_cons, ih]; split <;> simp

theorem eval_avoids {lo hi : Nat} (h : ∀ v, v < lo ∨ hi ≤ v → ρ' v = ρ v) : ∀ t : Term, t.avoids lo hi = true → t.eval ρ' = t.eval ρ
  | .lit _, _ => rfl
  | .var i, ha => h i (by simpa [Term.avoids, blt_dec, ble_dec] using ha)
  | .unary _ x, ha => by simp only [Term.eval, eval_avoids h x ha]
  | .part x _ _, ha => by simp only [Term.eval, eval_avoids h x ha]
  | .disp x _ _, ha => by simp only [Term.eval, eval_avoids h x ha]
  | .binary _ x y, ha => by
    simp only [Term.avoids, Bool.and_eq_true] at ha
    simp only [Term.eval, eval_avoids h x ha.1, eval_avoids h y ha.2]
  | .ternary _ x y z, ha => by
    simp only [Term.avoids, Bool.and_eq_true] at ha
    simp only [Term.eval, eval_avoids h x ha.1.1, eval_avoids h y ha.1.2, eval_avoids h z ha.2]

theorem rd_ok (hw : ρ 4 = e.window) (hs : e.window < 2 ^ 32) (h : Has ρ b s) {a : Src Nat} {t : Term} (hr : rd b a = some t) : s.val e a = some (t.eval ρ) := by
  cases a with
  | reg x => exact h hr
  | imm n => cases hr; rfl
  | shared n =>
    simp only [rd] at hr
    by_cases hn : n < 2 ^ 32
    · rw [blt_dec, decide_eq_true hn] at hr
      cases hr
      change some (e.window + n) = some (ofInt 64 _)
      simp only [Term.eval, hw]
      congr 1
      rw [show ((e.window : Int) + (n : Int)) = ((e.window + n : Nat) : Int) by push_cast; rfl]
      simp only [ofInt]
      omega
    · rw [blt_dec, decide_eq_false hn] at hr
      cases hr
  | disp x w k =>
    simp only [rd, Option.map_eq_some_iff] at hr
    obtain ⟨u, hu, rfl⟩ := hr
    have := h hu
    simp only [TState.val, this, Option.map_some]
    cases u <;> rfl

theorem rds_ok (hw : ρ 4 = e.window) (hs : e.window < 2 ^ 32) (h : Has ρ b s) : ∀ {as : List (Src Nat)} {ts : List Term}, as.mapM (rd b) = some ts → as.mapM (s.val e) = some (ts.map (Term.eval ρ))
  | [], ts, hr => by cases hr; rfl
  | a :: as, ts, hr => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hr
    obtain ⟨t, h1, us, h2, rfl⟩ := hr
    simp [rd_ok hw hs h h1, rds_ok hw hs h h2]

theorem reads (hw : ρ 4 = e.window) (hs : e.window < 2 ^ 32) (h : Has ρ b s) {as : List (Src Nat)} (hr : as.all (fun a => (rd b a).isSome) = true) : ∀ a ∈ as, (s.val e a).isSome := by
  intro a ha
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hr a ha)
  rw [rd_ok hw hs h ht]; rfl

theorem reads_ts {as : List (Src Nat)} (hr : ∀ a ∈ as, (rd b a).isSome) : ∃ ts, as.mapM (rd b) = some ts := by
  induction as with
  | nil => exact ⟨[], rfl⟩
  | cons a as ih =>
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (hr a (.head _))
    obtain ⟨ts, hts⟩ := ih fun a h => hr a (.tail _ h)
    exact ⟨t :: ts, by simp [ht, hts]⟩

theorem told_look {ds : List Nat} : ∀ {j d : Nat} {t : Term}, look (ds.zipIdx j |>.map fun (d, i) => (d, .var (ans p i))) d = some t → ∃ i, ds[i]? = some d ∧ t = .var (ans p (j + i)) := by
  induction ds with
  | nil => intro j d t h; cases h
  | cons x ds ih =>
    intro j d t h
    simp only [List.zipIdx_cons, List.map_cons, look_cons] at h
    split at h
    · rename_i he; cases h; exact ⟨0, by simp [he], rfl⟩
    · obtain ⟨i, h1, h2⟩ := ih h
      exact ⟨i + 1, by simpa using h1, by rw [h2]; congr 2; omega⟩
theorem told_none {ds : List Nat} : ∀ {j d : Nat}, look (ds.zipIdx j |>.map fun (d, i) => (d, Term.var (ans p i))) d = none → d ∉ ds := by
  induction ds with
  | nil => intro j d _ h; cases h
  | cons x ds ih =>
    intro j d h
    simp only [List.zipIdx_cons, List.map_cons, look_cons] at h
    split at h
    · cases h
    · rename_i he; exact fun hm => (List.mem_cons.1 hm).elim (fun h => he h.symm) (ih h)

/-- A step that leaves alone what its line does not write, and gives what it writes a number. -/
theorem told_has (h : Has ρ b s) (hc : Clear (ans p 0) (ans p 8) b) (h8 : (Instr.dsts (line p).2).length ≤ 8)
    (hk : ∀ x ∉ Instr.dsts (line p).2, s'.regs x = s.regs x) (hd : ∀ x ∈ Instr.dsts (line p).2, (s'.regs x).isSome) : Has (bump p s' ρ) (told p (Instr.dsts (line p).2) ++ b) s' := by
  intro x t hx
  rw [look_append] at hx
  cases ht : look (told p (Instr.dsts (line p).2)) x with
  | some u =>
    rw [ht] at hx; cases hx
    obtain ⟨i, h1, rfl⟩ := told_look ht
    have hi := (List.getElem?_eq_some_iff.1 h1).1
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (hd x (List.mem_of_getElem? h1))
    simp only [Term.eval, bump]
    rw [ite_eq_left (by unfold ans; omega), show ans p (0 + i) - ans p 0 = i by unfold ans; omega, h1]
    simp [hn]
  | none =>
    rw [ht] at hx
    rw [hk x (told_none ht), h hx, eval_avoids (lo := ans p 0) (hi := ans p 8) _ t (hc x t hx)]
    intro v hv
    simp only [bump]; rw [ite_eq_right (by omega)]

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

theorem meet_some {i : Instr Nat} {x : Nat} {ord ok : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev Loc))} {o : Option State}
    (h : meetStep e s i x ord told pick rest o ok = some (r, s')) (ho : ∀ s0, o = some s0 → ∀ d ∈ Instr.dsts i, (s0.regs d).isSome) : ∀ d ∈ Instr.dsts i, (s'.regs d).isSome := by
  intro d hd
  rcases Sym.meetStep_frame h with ⟨s0, h0, rfl⟩ | rfl
  · exact ho s0 h0 d hd
  · simp [TState.past, hd]

/-- The registers of a loop's body, where all that it reads is there. -/
theorem body_some (hw : ρ 4 = e.window) (hs : e.window < 2 ^ 32) : ∀ (body : LoopBody Nat) (ws : List Nat) (s s0 : State), formed.go b ws body = true → Has ρ b s0 → (∀ x, x ∉ ws → s.regs x = s0.regs x) → (∀ x ∈ ws, (s.regs x).isSome) →
    ∃ z, runBody (TState.val e) s body = some z ∧ ∀ x, x ∈ ws ∨ x ∈ body.map (·.2.1) → (z.regs x).isSome
  | [], ws, s, s0, _, _, _, h2 => ⟨s, rfl, fun x hx => h2 x (by simpa using hx)⟩
  | (o, d, xs) :: body, ws, s, s0, hf, h, h1, h2 => by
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
          | reg x =>
            by_cases hxw : x ∈ ws
            · exact Option.isSome_iff_exists.1 (h2 x hxw)
            · simp only [List.contains_eq_mem, hxw, decide_false, Bool.false_or] at ha
              obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 ha
              exact ⟨_, (h1 x hxw).trans (h ht)⟩
          | imm n => exact ⟨n, rfl⟩
          | shared => cases ha
          | disp => cases ha
        exact ⟨n :: ns, by simp [hn, hn']⟩
    obtain ⟨ns, hn⟩ := hv
    obtain ⟨z, hz, hz'⟩ := body_some hw hs body (d :: ws) (s.set d (o.apply ns)) s0 hg h
      (fun x hx => by simp only [List.mem_cons, not_or] at hx; simp [TState.set, hx.1, h1 x hx.2])
      (fun x hx => by by_cases hd : x = d <;> simp [TState.set, hd]; exact h2 x ((List.mem_cons.1 hx).resolve_left hd))
    refine ⟨z, by simp [runBody, hn, hl, detOp_unspec ho, hz], fun x hx => hz' x ?_⟩
    simp only [List.mem_cons, List.map_cons] at hx ⊢
    tauto

theorem took_some (hw : ρ 4 = e.window) (hs : e.window < 2 ^ 32) (h : Has ρ b s) {i : Instr Nat} (hf : formed b i = true) (ht : Took e s i r s') : ∀ d ∈ Instr.dsts i, (s'.regs d).isSome := by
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
    obtain ⟨z, h1, h2⟩ := body_some hw hs body [x] (s.set x ((told.own 1).loaded k (pick.num 1))) s hf h (fun y hy => by simp at hy; simp [TState.set, hy]) (fun y hy => by simp at hy; simp [TState.set, hy])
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

theorem took_frame {i : Instr Nat} (hf : formed b i = true) (hp : plain i = true) (ht : Took e s i r s') :
    (s'.pc = s.pc + 1 ∨ s'.pc = e.code.length) ∧ ∀ x ∉ Instr.dsts i, s'.regs x = s.regs x := by
  obtain ⟨told, pick, hst⟩ := ht
  by_cases ha : ∃ k a xs mb, i = .stAsync k a xs mb
  · obtain ⟨k, a, xs, mb, rfl⟩ := ha
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
    casesm* _ ∧ _, ∃ _, _; subst_vars
    exact ⟨.inl rfl, fun _ _ => rfl⟩
  · have hw : Sym.writes i = some (Instr.dsts i) := by
      cases i <;> simp only [plain, formed, Bool.false_eq_true] at hp hf <;> first | rfl | exact absurd ⟨_, _, _, _, rfl⟩ ha
    rcases Sym.step_frame hw hst with ⟨h1, h2⟩ | ⟨-, h1, h2⟩
    · exact ⟨.inl h1, h2⟩
    · exact ⟨.inr h1, h2⟩

/-! ## A line on a bank -/

theorem Has.bump (h : Has ρ b s) (hc : Clear (ans p 0) (ans p 8) b) (z : State) : Has (bump p z ρ) b s := fun x t hx => by
  rw [h hx, eval_avoids (lo := ans p 0) (hi := ans p 8) _ t (hc x t hx)]
  intro v hv
  simp only [MegaMoeEightGpus.bump]; rw [ite_eq_right (by omega)]

theorem bump_low {v : Nat} (h : v < 100) (z : State) : bump p z ρ v = ρ v := by simp only [bump]; rw [ite_eq_right (by unfold ans; omega)]

theorem fits_all {ρ : Valuation} : ∀ ts : List Term, List.Forall₂ (Fits ρ) (ts.map some) (ts.map (Term.eval ρ))
  | [] => .nil
  | _ :: ts => .cons (by simp) (fits_all ts)

theorem alu_has (hw : ρ 4 = e.window) (hs : e.window < 2 ^ 32) (h : Has ρ b s) {o : AluOp} {d : Nat} {xs : List (Src Nat)} {ts : List Term} (hl : line p = (none, .alu o d xs)) (hts : xs.mapM (rd b) = some ts)
    (ht : Took e s (.alu o d xs) r s') (hρ : ρ (ans p 0) = (s'.regs d).getD 0) : Has ρ ((d, comp p o ts) :: b) s' := by
  obtain ⟨told, pick, hst⟩ := ht
  simp only [Instr.step, rds_ok hw hs h hts, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.guard_eq_some', Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
  obtain ⟨-, ⟨-, hg⟩, -, rfl⟩ := hst
  have hf := calc_fits (reduce := id) (ρ := ρ) (fun _ => rfl) (fits_all ts) hg
  intro x t hx
  rw [look_cons] at hx
  split at hx
  · rename_i he
    subst he; cases hx
    simp only [TState.adv, TState.set, ↓reduceIte]
    congr 1
    simp only [TState.adv, TState.set, ↓reduceIte, Option.getD_some] at hρ
    simp only [comp]
    split
    · rename_i u hu
      rw [hu, fits_term] at hf
      split
      · exact hf.symm
      · exact hρ.symm
    · exact hρ.symm
  · rename_i he
    rw [show (s.set d (pick.num 0)).adv.regs x = s.regs x from ite_eq_right (Ne.symm he)]
    exact h hx

theorem unpack_look {t : Term} {w : Nat} {ds : List Nat} : ∀ {j d : Nat} {u : Term}, look (ds.zipIdx j |>.map fun (d, i) => (d, .part t (i * w) w)) d = some u → ∃ i, ds[i]? = some d ∧ u = .part t ((j + i) * w) w := by
  induction ds with
  | nil => intro j d t h; cases h
  | cons x ds ih =>
    intro j d t h
    simp only [List.zipIdx_cons, List.map_cons, look_cons] at h
    split at h
    · rename_i he; cases h; exact ⟨0, by simp [he], rfl⟩
    · obtain ⟨i, h1, h2⟩ := ih h
      exact ⟨i + 1, by simpa using h1, by rw [h2]; congr 2; omega⟩

theorem unpack_none {t : Term} {w : Nat} {ds : List Nat} : ∀ {j d : Nat}, look (ds.zipIdx j |>.map fun (d, i) => (d, Term.part t (i * w) w)) d = none → d ∉ ds := by
  induction ds with
  | nil => intro j d _ h; cases h
  | cons x ds ih =>
    intro j d h
    simp only [List.zipIdx_cons, List.map_cons, look_cons] at h
    split at h
    · cases h
    · rename_i he; exact fun hm => (List.mem_cons.1 hm).elim (fun h => he h.symm) (ih h)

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

theorem unpack_has (hw : ρ 4 = e.window) (hs : e.window < 2 ^ 32) (h : Has ρ b s) {w : Nat} {ds : List Nat} {a : Src Nat} {t : Term} (hts : rd b a = some t) (hn : ds.Nodup)
    (ht : Took e s (.unpack w ds a) r s') : Has ρ ((ds.zipIdx.map fun (d, i) => (d, .part t (i * w) w)) ++ b) s' := by
  obtain ⟨told, pick, hst⟩ := ht
  simp only [Instr.step, rd_ok hw hs h hts, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
  obtain ⟨-, rfl⟩ := hst
  intro x u hx
  rw [look_append] at hx
  cases ht : look (ds.zipIdx.map fun (d, i) => (d, Term.part t (i * w) w)) x with
  | some v =>
    rw [ht] at hx; cases hx
    obtain ⟨i, h1, rfl⟩ := unpack_look ht
    exact unpack_regs ds 0 s hn i x h1
  | none =>
    rw [ht] at hx
    exact ((Sym.set_frame (fun p : Nat × Nat => p.1) (fun p => bits (t.eval ρ) (p.2 * w) w) (ds := ds) ds.zipIdx (fun p hp => List.fst_mem_of_mem_zipIdx hp) s).2 x (unpack_none ht)).trans (h hx)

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

/-- **What a line does to a bank that holds**, whatever it is told, whether it has a step or fails. -/
theorem line_step (hw : ρ 4 = e.window) (hs : e.window < 2 ^ 32) (hpc : s.pc = p) (hc : e.code[p]? = some (line p)) (h : Has ρ b s) (hcl : Clear (ans p 0) (ans p 8) b) (hok : lineOk p b = true) (hv : Next e s r s') :
    Has (bump p s' ρ) (evolve p b) s' ∧ (s'.pc ∈ Warp.succs p (line p).1 (line p).2 ∨ s'.pc = e.code.length) := by
  subst hpc
  have hh := h.bump hcl s'
  have hw' : bump s.pc s' ρ 4 = e.window := (bump_low (by decide) s').trans hw
  have b0 : bump s.pc s' ρ (ans s.pc 0) = (((Instr.dsts (line s.pc).2)[0]?).bind s'.regs).getD 0 := by simp only [bump]; rw [ite_eq_left (by unfold ans; omega), Nat.sub_self]
  unfold lineOk at hok
  have hT : Has ρ b s → (∀ x ∉ Instr.dsts (line s.pc).2, s'.regs x = s.regs x) → (∀ x ∈ Instr.dsts (line s.pc).2, (s'.regs x).isSome) → Has (bump s.pc s' ρ) (told s.pc (Instr.dsts (line s.pc).2) ++ b) s' := by
    intro h h1 h2
    refine told_has h hcl ?_ h1 h2
    generalize line s.pc = l at hok ⊢; obtain ⟨g, i⟩ := l
    simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at hok; exact hok.1.2
  unfold evolve
  generalize hL : line s.pc = l at hok hc hT b0 ⊢
  obtain ⟨g, i⟩ := l
  simp only [Bool.and_eq_true, Bool.or_eq_true, ble_dec, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hsr, hfm⟩, -⟩, hgd⟩ := hok
  have hset := reads hw hs h hsr
  rcases hv with hv | hv
  · -- the line has a step
    have hv0 := hv
    unfold Valid at hv; rw [hc] at hv
    obtain ⟨told, pick, hst⟩ := hv
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
    obtain ⟨g0, hg0, hst⟩ := hst
    cases g0 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
      obtain ⟨-, rfl⟩ := hst
      obtain ⟨c, rfl⟩ : ∃ c, g = some c := by cases g with | none => cases hg0 | some c => exact ⟨c, rfl⟩
      refine ⟨?_, .inl ?_⟩
      · refine hT h (fun _ _ => rfl) fun x hx => ?_
        rcases hgd with (h0 | h0) | h0
        · cases h0
        · cases i <;> simp [isJump] at h0; simp [Instr.dsts] at hx
        · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 h0 x hx)
          exact Option.isSome_iff_exists.2 ⟨_, h ht⟩
      · cases i <;> simp [Warp.succs, TState.adv]
    | true =>
      have ht : Took e s i r s' := ⟨told, pick, by simpa using hst⟩
      by_cases hp : plain i = true
      · obtain ⟨h1, h2⟩ := took_frame hfm hp ht
        have hd := took_some hw hs h hfm ht
        refine ⟨?_, h1.imp_left fun h => ?_⟩
        · match g, i, hL with
          | none, .alu o d xs, hL =>
            obtain ⟨ts, hts⟩ := reads_ts (b := b) (as := xs) fun a ha => List.all_eq_true.1 hsr a (List.mem_append_right _ (by simpa [Instr.srcs] using ha))
            simp only [hts]
            exact alu_has hw' hs hh hL hts ht (by rw [b0]; simp [Instr.dsts])
          | none, .unpack w ds a, hL =>
            obtain ⟨t, hts⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hsr a (List.mem_append_right _ (by simp [Instr.srcs])))
            simp only [hts]
            exact unpack_has hw' hs hh hts (by simpa [formed] using hfm) ht
          | some c, i, hL => exact hT h h2 hd
          | none, .ld .., _ | none, .ldNc .., _ | none, .st .., _ | none, .approx .., _ | none, .clcQuery .., _ | none, .bra _, _ | none, .brx .., _ | none, .fence _, _ | none, .atom .., _ | none, .red .., _
          | none, .multimem .., _ | none, .redAsync .., _ | none, .stAsync .., _ | none, .mbInit .., _ | none, .mbInval _, _ | none, .arrive .., _ | none, .mbTx .., _ | none, .test .., _ | none, .waitLoop .., _ | none, .spin .., _ | none, .casSpin .., _
          | none, .bar .., _ | none, .cluArrive _, _ | none, .cluWait, _ | none, .barWarp _, _ | none, .shfl .., _ | none, .vote .., _ | none, .elect .., _ | none, .redux .., _ | none, .activemask _, _ | none, .mapa .., _
          | none, .cpBulk .., _ | none, .tryCancel .., _ | none, .cpReduce .., _ | none, .cpAsync .., _ | none, .groupCommit _, _ | none, .launchDependents, _ | none, .asyncWait _, _ | none, .cpArrive .., _ | none, .mma .., _ | none, .tcCp .., _
          | none, .commit .., _ | none, .alloc .., _ | none, .dealloc .., _ | none, .relinquish, _ | none, .tcLd .., _ | none, .tcSt .., _ | none, .tcWait _, _ | none, .ldmatrix .., _ | none, .stmatrix .., _ | none, .prefetchMap _, _
          | none, .tmapReplace .., _ | none, .cpFenceProxy .., _ | none, .tmapAcquire _, _ | none, .createPolicy .., _ | none, .policy _, _ | none, .mmaSync .., _ | none, .setmaxnreg, _ | none, .exit, _ | none, .trap, _ => exact hT h h2 hd
        · rw [h]; cases i <;> simp [plain, formed] at hp hfm <;> simp [Warp.succs]
      · obtain ⟨told, pick, hst⟩ := ht
        cases i <;> simp [plain] at hp
        case bra t =>
          cases hst
          refine ⟨?_, .inl (by simp only [Warp.succs]; split <;> simp)⟩
          have := hT h (fun _ _ => rfl) (fun x hx => by simp [Instr.dsts] at hx)
          cases g <;> exact this
        case exit =>
          cases hst
          refine ⟨?_, .inr rfl⟩
          have := hT h (fun _ _ => rfl) (fun x hx => by simp [Instr.dsts] at hx)
          cases g <;> exact this
        case trap => cases hst
  · -- it fails
    obtain ⟨-, hu, hr⟩ := hv.of_set hc hset
    have hno := hv.noStep.2
    have h1 : ∀ x ∉ Instr.dsts i, s'.regs x = s.regs x := fun x hx => by have := hr x; rwa [ite_eq_right hx] at this
    have h2 : ∀ x ∈ Instr.dsts i, (s'.regs x).isSome := fun x hx => by have := hr x; rwa [ite_eq_left hx] at this
    have hpc : s'.pc = if i.holds then e.code.length else s.pc + 1 := by rw [hu]
    have silent (hg : g = none) : Can e s i → False := fun hcan => by
      subst hg
      obtain ⟨r, z, hz⟩ := hcan.valid hc rfl
      exact hno r z hz
    refine ⟨?_, ?_⟩
    · have := hT h h1 h2
      match g, i, hL with
      | none, .alu o d xs, hL =>
        exfalso
        refine silent rfl ?_
        obtain ⟨ts, hts⟩ := reads_ts (b := b) (as := xs) fun a ha => List.all_eq_true.1 hsr a (List.mem_append_right _ (by simpa [Instr.srcs] using ha))
        simp only [formed, Bool.and_eq_true, beq_dec, decide_eq_true_eq] at hfm
        obtain ⟨y, hy⟩ := gives_some hfm.1 (rds_ok hw hs h hts)
        exact ⟨.all, .all y, ⟨[], []⟩, (s.set d y).adv, by simp [Instr.step, rds_ok hw hs h hts, hfm.2, hy, guard]⟩
      | none, .unpack w ds a, hL =>
        exfalso
        refine silent rfl ?_
        obtain ⟨t, hts⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hsr a (List.mem_append_right _ (by simp [Instr.srcs])))
        exact ⟨.all, .all, _, _, by simp only [Instr.step, rd_ok hw hs h hts]; rfl⟩
      | some c, i, hL => exact this
      | none, .ld .., _ | none, .ldNc .., _ | none, .st .., _ | none, .approx .., _ | none, .clcQuery .., _ | none, .bra _, _ | none, .brx .., _ | none, .fence _, _ | none, .atom .., _ | none, .red .., _
      | none, .multimem .., _ | none, .redAsync .., _ | none, .stAsync .., _ | none, .mbInit .., _ | none, .mbInval _, _ | none, .arrive .., _ | none, .mbTx .., _ | none, .test .., _ | none, .waitLoop .., _ | none, .spin .., _ | none, .casSpin .., _
      | none, .bar .., _ | none, .cluArrive _, _ | none, .cluWait, _ | none, .barWarp _, _ | none, .shfl .., _ | none, .vote .., _ | none, .elect .., _ | none, .redux .., _ | none, .activemask _, _ | none, .mapa .., _
      | none, .cpBulk .., _ | none, .tryCancel .., _ | none, .cpReduce .., _ | none, .cpAsync .., _ | none, .groupCommit _, _ | none, .launchDependents, _ | none, .asyncWait _, _ | none, .cpArrive .., _ | none, .mma .., _ | none, .tcCp .., _
      | none, .commit .., _ | none, .alloc .., _ | none, .dealloc .., _ | none, .relinquish, _ | none, .tcLd .., _ | none, .tcSt .., _ | none, .tcWait _, _ | none, .ldmatrix .., _ | none, .stmatrix .., _ | none, .prefetchMap _, _
      | none, .tmapReplace .., _ | none, .cpFenceProxy .., _ | none, .tmapAcquire _, _ | none, .createPolicy .., _ | none, .policy _, _ | none, .mmaSync .., _ | none, .setmaxnreg, _ | none, .exit, _ | none, .trap, _ => exact this
    · by_cases hh : i.holds = true
      · rw [ite_eq_left hh] at hpc; exact .inr hpc
      · rw [ite_eq_right hh] at hpc
        left; rw [hpc]
        cases g with
        | some c => cases i <;> simp [Warp.succs]
        | none =>
          cases i <;> simp [Warp.succs, formed, Instr.holds] at hfm hh ⊢
          · exact (silent rfl ⟨.all, .all, _, _, rfl⟩).elim
          · exact (silent rfl ⟨.all, .all, _, _, rfl⟩).elim

end Lachesis.MegaMoeEightGpus
