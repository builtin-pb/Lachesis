import Kernels.AllReduceSglOneFence.Places
import Kernels.TopkMask.Bar

/-! # From a line to an action

One rule for each kind of line that makes a record. Following a text, a thread needs the parameters' numbers; where a load of one gives another number, the walk ends (`Refused`): in an execution there is no such load. -/

namespace Lachesis.AllReduceSglOneFence
open Front Flow

variable {S : Launches}

/-- A load of a parameter that does not give the host's number. -/
def Refused (t : S.Thread) (r : Rec) : Prop := ∃ j p w off v, S.launches[t.1].d.params[j]? = some p ∧ off + w ≤ p.size ∧
  r = arg t.1 p.name w off v ∧ v ≠ .num ((S.launches[t.1].ℓ.arg j).field off w)
/-- A meeting that failed. -/
def Fails (r : Rec) : Prop := r.own[1]? = some [.fail]
/-- What is known of an answer: a round's sums are sums. -/
def Fair (a : Nat) (w : Answer) : Prop := 400 ≤ a → a < far → a % 2 = 0 → Adds w

/-- From line `pc`, within `n` steps, thread `t` does what is left of its script, `s`, at labels from `lo` on. -/
abbrev Walk (t : S.Thread) (n pc m : Nat) (b : Regs) (lo : Nat) (s : Script (Option Nat × Loc)) : Prop :=
  Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) Fair (Refused t) Fails) (fun _ => True) n pc m b (some (lo, s))

variable {t : S.Thread} {line : Nat → Flow.Line} {N n pc m lo a x k off : Nat} {b : Regs} {s s' : Script (Option Nat × Loc)} {R : Answer → Script (Option Nat × Loc)}
    {i : Instr Nat} {p : Src Nat} {g : Nat} {fp : List (Option Nat × Loc)}

/-- A line that always has a step. -/
theorem act {f : Answer → Rec} {regs : Answer → Regs} (h : OfText (S.prog.env t) line N 0) (live : Nat.blt pc N = true) (hc : line pc = (none, i))
    (step : ∀ z, Flow.At (fun _ => True) z pc m b → ∀ v p, ∃ y, i.step (S.prog.env t) z v p = some (f (v, p), y) ∧ Flow.At (fun _ => True) y (pc + 1) m (regs (v, p)))
    (hl : lo ≤ a) (hg : ∀ w, Fair a w) (hs : ∀ o, s o = (a, f (o a)) :: R (o a) o) (cont : ∀ w, Walk t n (pc + 1) m (regs w) (a + 1) (R w)) (nf : ∀ w, ¬Fails (f w) := by exact fun _ => nofun) : Walk t (n + 1) pc m b lo s := by
  refine Go.step h live hc (fun z hz => ?_) ?_
  · obtain ⟨y, hy, _⟩ := step z hz .all .all; exact ⟨.all, .all, _, _, hy⟩
  · rintro z r y hz ⟨v, p, hy⟩ -
    obtain ⟨y', h1, h2⟩ := step z hz v p
    rw [h1] at hy; cases hy
    rw [h2.mt]
    exact .inl ⟨some a, _, _, _, _, Script.did (v, p) hl (hg _) (fun o ho => by rw [hs, ho]) (nf _), h2, cont (v, p)⟩

theorem fair (h : a < 400 ∨ far ≤ a ∨ a % 2 = 1) (w : Answer) : Fair a w := fun _ _ _ => by omega

/-- A line whose record is one event that asks nothing. -/
theorem say {y : Ev (Option Nat × Loc)} (h : OfText (S.prog.env t) line N 0) (live : Nat.blt pc N = true) (hc : line pc = (none, i))
    (step : ∀ z v p, i.step (S.prog.env t) z v p = some (one y, z.adv)) (hl : lo ≤ a) (hg : a < 400 ∨ far ≤ a ∨ a % 2 = 1) (hs : ∀ o, s o = (a, one y) :: s' o)
    (cont : Walk t n (pc + 1) m b (a + 1) s') : Walk t (n + 1) pc m b lo s :=
  act (f := fun _ => one y) (regs := fun _ => b) (R := fun _ => s') h live hc (fun z hz v p => ⟨_, step z v p, hz.next⟩) hl (fair hg) hs fun _ => cont

/-- A parameter's load. -/
theorem load {j w d X : Nat} {q : Var} (h : OfText (S.prog.env t) line N 0) (live : Nat.blt pc N = true) (hc : line pc = (none, Instr.ld .weak (.sp .param) w [d] p))
    (ha : opd 0 b p = some (q.base + off)) (hq : S.launches[t.1].d.params[j]? = some q) (hw : off + w ≤ q.size)
    (el : (S.prog.env t).elems (.sp .param) w 1 (q.base + off) = some [par t.1 (Host.pname t j) w off]) (hX : (S.launches[t.1].ℓ.arg j).field off w = X)
    (hl : lo ≤ a) (hg : a < 400 ∨ far ≤ a ∨ a % 2 = 1) (hs : ∀ o, s o = (a, arg t.1 (Host.pname t j) w off (.num X)) :: s' o)
    (cont : Walk t n (pc + 1) m ((d, X) :: b) (a + 1) s') : Walk t (n + 1) pc m b lo s := by
  have e : Host.pname t j = q.name := by unfold Host.pname; rw [hq]; rfl
  have take : ∀ (z : State), Flow.At (fun _ => True) z pc m b → ∀ v p', Instr.step (S.prog.env t) z v p' (Instr.ld .weak (.sp .param) w [d] p) = some (arg t.1 (Host.pname t j) w off (v.own 0), (z.set d ((v.own 0).loaded w (p'.num 0))).adv) := by
    intro z hz v p'
    simp only [Instr.step, loadStep, hz.kn.opd h ha, Option.bind_eq_bind, Option.bind_some, List.length_singleton, el]; rfl
  refine Go.step h live hc (fun z hz => ⟨.all, .all, _, _, take z hz .all .all⟩) ?_
  rintro z r y hz ⟨v, p', hy⟩ -
  rw [take z hz] at hy; cases hy
  by_cases ok : v.own 0 = .num X
  · have e : (v.own 0).loaded w (p'.num 0) = X := by
      rw [ok, Val.loaded, ← hX, Nat.field, pow_mul]; exact Nat.mod_mod _ _
    rw [e, show (z.set d X).adv.meets = m from hz.mt]
    exact .inl ⟨some a, _, _, _, _, Script.did (v, p') hl (fair hg _) fun o _ => by rw [hs, ok], (hz.set d _).next, cont⟩
  · exact .inr ⟨some a, j, q, w, off, _, hq, hw, by rw [e], by rw [hX]; exact ok⟩

theorem arrives {ord : Wr} (h : OfText (S.prog.env t) line N 0) (live : Nat.blt pc N = true) (hc : line pc = (none, .red (.strong (.relaxed, ord) .sys) (.sp .global) 4 1 (.alu (.add 32)) p [.reg x]))
    (ha : opd 0 b p = some g) (hx : b.lookup x = some 1) (el : (S.prog.env t).bytes (.sp .global) 4 4 g = some fp) (hl : lo ≤ a) (hg : a < 400 ∨ far ≤ a ∨ a % 2 = 1)
    (hs : ∀ o, s o = (a, arrive ord fp (o a)) :: s' o) (cont : Walk t n (pc + 1) m b (a + 1) s') : Walk t (n + 1) pc m b lo s := by
  refine act (f := arrive ord fp) (regs := fun _ => b) (R := fun _ => s') h live hc (fun z hz v p' => ⟨_, ?_, hz.next⟩) hl (fair hg) hs fun _ => cont
  simp only [Instr.step, hz.kn.opd h ha, hz.kn.opds h (as := [.reg x]) (ns := [1]) (by simp [vals, opd, hx]), Env.elems_one, el, Option.map_some, Option.bind_eq_bind, Option.bind_some]
  simp [guard, AtomOp.arity, AluOp.arity, arrive, add, one, bits]

theorem takes {d : Nat} (h : OfText (S.prog.env t) line N 0) (live : Nat.blt pc N = true) (hc : line pc = (none, .atom (.strong (.acquire, .relaxed) .sys) (.sp .global) 4 (.alu (.add 32)) d p [.reg x]))
    (ha : opd 0 b p = some g) (hx : b.lookup x = some 4294967288) (el : (S.prog.env t).bytes (.sp .global) 4 4 g = some fp) (hl : lo ≤ a) (hg : a < 400 ∨ far ≤ a ∨ a % 2 = 1)
    (hs : ∀ o, s o = (a, take fp (o a)) :: R (o a) o) (cont : ∀ w : Answer, Walk t n (pc + 1) m ((d, (w.1.own 0).loaded 4 (w.2.num 0)) :: b) (a + 1) (R w)) : Walk t (n + 1) pc m b lo s := by
  refine act (f := take fp) (regs := fun w => (d, (w.1.own 0).loaded 4 (w.2.num 0)) :: b) h live hc (fun z hz v p' => ⟨_, ?_, (hz.set _ _).next⟩) hl (fair hg) hs cont
  simp only [Instr.step, hz.kn.opd h ha, hz.kn.opds h (as := [.reg x]) (ns := [4294967288]) (by simp [vals, opd, hx]), el, Option.bind_eq_bind, Option.bind_some]
  rfl

theorem looks {d : Nat} (h : OfText (S.prog.env t) line N 0) (live : Nat.blt pc N = true)
    (hc : line pc = (none, .spin (.strong .acquire .sys) (.sp .global) 4 d p [(.setp .lt 32 true, d + 1, [.reg d, .imm 0])] (d + 1) true))
    (ha : opd 0 b p = some g) (el : (S.prog.env t).bytes (.sp .global) 4 4 g = some fp) (hl : lo ≤ a) (hg : a < 400 ∨ far ≤ a ∨ a % 2 = 1)
    (hs : ∀ o, s o = (a, look fp (o a)) :: s' o) (cont : ∀ v v', Walk t n (pc + 1) m ((d + 1, v') :: (d, v) :: b) (a + 1) s') : Walk t (n + 1) pc m b lo s := by
  have step : ∀ (z : State), Flow.At (fun _ => True) z pc m b → ∀ v p', Instr.step (S.prog.env t) z v p' (.spin (.strong .acquire .sys) (.sp .global) 4 d p [(.setp .lt 32 true, d + 1, [.reg d, .imm 0])] (d + 1) true) =
      (do guard (p'.num 0 < 2 ^ 32 ∧ owed.eval (.num (p'.num 0)) = some false)
          let v' := (v.own 1).loaded 4 (p'.num 1)
          pure (look fp (v, p'), ((z.set d v').set (d + 1) (AluOp.apply (.setp .lt 32 true) [v', 0])).adv)) := by
    intro z hz v p'
    have diff : (Src.imm 0 : Src Nat).reg? ≠ some d := by simp [Src.reg?]
    have h0 : z.val (S.prog.env t) (.imm 0) = some 0 := rfl
    simp only [Instr.step, hz.kn.opd h ha, el, Cond.loop_cmp (by omega : d + 1 ≠ d) diff, iter_cmp diff, h0, Option.map_some, Option.bind_some, Option.getD_some, Option.bind_eq_bind]
    rfl
  refine Go.step h live hc (fun z hz => ⟨.all, ⟨fun _ => 2147483648, fun _ _ _ => none⟩, ?_⟩) ?_
  · rw [step z hz]
    have : (2147483648 < 2 ^ 32 ∧ owed.eval (.num 2147483648) = some false) := by decide
    simp [guard, this]
  · rintro z r y hz ⟨v, p', hy⟩ -
    rw [step z hz] at hy
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hy
    obtain ⟨_, -, rfl, rfl⟩ := hy
    have hm := ((hz.set d ((v.own 1).loaded 4 (p'.num 1))).set (d + 1) (AluOp.apply (.setp .lt 32 true) [(v.own 1).loaded 4 (p'.num 1), 0])).next
    rw [hm.mt]
    exact .inl ⟨some a, _, _, _, _, Script.did (v, p') hl (fair hg _) (fun o ho => by rw [hs, ho]) (by simp [Fails, look]), hm, cont _ _⟩

theorem ends {n : Nat} (hs : ∀ o, s o = []) : Walk t (n + 1) (S.prog.env t).code.length m b lo s := by
  intro z hz
  have hx : Exited (S.prog.env t) z := by simp [Exited, hz.pc]
  exact .inl ⟨⟨hx, fun _ _ h => by cases h; exact hs⟩, fun r y => Exited.stuck hx r y⟩

theorem exits (h : OfText (S.prog.env t) line N 0) (live : Nat.blt pc N = true) (hc : line pc = (none, .exit)) (hl : lo ≤ a) (hg : a < 400 ∨ far ≤ a ∨ a % 2 = 1)
    (hs : ∀ o, s o = [(a, one .exit)]) : Walk t (n + 2) pc m b lo s := by
  refine Go.step h live hc (fun _ _ => ⟨.all, .all, _, _, rfl⟩) ?_
  rintro z r y hz ⟨v, p', hy⟩ -
  cases hy
  exact .inl ⟨some a, _, (S.prog.env t).code.length, b, _, Script.did (s' := fun _ => []) (v, p') hl (fair hg _) fun o _ => hs o, ⟨rfl, rfl, hz.kn, trivial⟩, by
    rw [show ({ z with pc := (S.prog.env t).code.length } : State).meets = m from hz.mt]; exact ends fun _ => rfl⟩

theorem bar_step (hc : (S.prog.env t).barCount 0 true = some 512) (hp : (S.prog.env t).peers full = 32) (z : State) (v : Told) (p : Pick) :
    (Instr.bar (.imm 0) (.imm 0) .sync).step (S.prog.env t) z v p = some
      (if agrees z.pc (v, p) then (met (S.prog.env t) z.pc z.meets (v, p), { z.adv with meets := z.meets + 1 })
       else (unmet (S.prog.env t) z.pc z.meets (v, p), { z.past (S.prog.env t) (.bar (.imm 0) (.imm 0) .sync) p with meets := z.meets + 1 })) := by
  have i0 : z.barId (S.prog.env t) (.imm 0) = some 0 := rfl
  have imm (n : Nat) : z.val (S.prog.env t) (.imm n) = some n := rfl
  have hw : weight (S.prog.env t) = 1 := by simp [weight, hp]
  simp only [Instr.step, i0, imm, Option.bind_eq_bind, Option.bind_some, Nat.zero_mod, show ((BarForm.sync : BarForm Nat) != .arrive) = true from rfl, hc, hw, Option.pure_def]
  simp only [meetStep, Instr.mask, imm, Option.bind_eq_bind, Option.bind_some, show full % 2 ^ 32 = full from rfl, full_names, guard, ↓reduceIte, Option.pure_def]
  change _ = some (if MeetOk z v.ins && ArgOk 0 v.ins then _ else _)
  simp only [show (0 : BarId).val = 0 from rfl]
  split <;> rfl

theorem meets (h : OfText (S.prog.env t) line N 0) (live : Nat.blt pc N = true) (hc : line pc = (none, .bar (.imm 0) (.imm 0) .sync)) (cnt : (S.prog.env t).barCount 0 true = some 512) (hp : (S.prog.env t).peers full = 32)
    (hl : lo ≤ a) (hg : a < 400 ∨ far ≤ a ∨ a % 2 = 1) (hs : ∀ o, s o = (a, bar (S.prog.env t) pc m (o a)) :: s' o) (cont : Walk t (n + 1) (pc + 1) (m + 1) b (a + 1) s') : Walk t (n + 2) pc m b lo s := by
  refine Go.step h live hc (fun z _ => ⟨.all, .all, by rw [bar_step cnt hp]; exact ⟨_, _, rfl⟩⟩) ?_
  rintro z r y hz ⟨v, p', hy⟩ -
  rw [bar_step cnt hp, hz.pc, hz.mt] at hy
  split at hy <;> rename_i ok <;> cases hy
  · exact .inl ⟨some a, _, pc + 1, b, (fun _ => True), Script.did (v, p') hl (fair hg _) (fun o ho => by rw [hs, ho, bar, ite_eq_left ok]) (by simp [Fails, met, syncEvs]), ⟨congrArg (· + 1) hz.pc, rfl, hz.kn, trivial⟩, cont⟩
  · refine .inl ⟨some a, none, (S.prog.env t).code.length, [], (fun _ => True), ⟨lo, s, (v, p'), rfl, hl, fair hg _, .inr ⟨rfl, rfl, fun o ho => ⟨s' o, by rw [hs, ho, bar, ite_eq_right ok]⟩⟩⟩, ⟨rfl, rfl, (fun _ _ h => nomatch h), trivial⟩, ?_⟩
    intro z hz
    have hx : Exited (S.prog.env t) z := by simp [Exited, hz.pc]
    exact .inl ⟨⟨hx, (fun _ _ h => nomatch h)⟩, fun r y => Exited.stuck hx r y⟩

end Lachesis.AllReduceSglOneFence
