import Kernels.FA4Backward.Main.Mask
import Kernels.FA4Backward.Main.Dispatch
import Kernels.FA4Causal.RulesSeg

/-! # Register equations over an interval without side effects

Reuse the forward kernel's bitset check for a straight interval in
single assignment form. The launch has a shared window, so arithmetic
facts use the environment for shared literals. Keep the full allowed
result relation for both floating point instructions and approximate
exponentials. -/

namespace Lachesis.Backward.Main.Segment
open Front Lachesis.Flow
open FA4Causal (lineOk segOk Held Same gives_some bitsOf bitsOf_mem lookup_mem
  setIn setIn_cons bit_or)

variable {S S1 n m pc : Nat} {s z : State} {e : Env Nat Place} {b : Regs}

def Left (e : Env Nat Place) (z : State) : Instr Nat → Prop
  | .alu o x as => ∃ ns v, as.mapM (z.val e) = some ns ∧ z.regs x = some v ∧ o.gives ns v = true
  | .unpack w [x, y] a => ∃ v, z.val e a = some v ∧ z.regs x = some (bits v 0 w) ∧ z.regs y = some (bits v w w)
  | .approx g ftz x as => ∃ ns v, as.mapM (z.val e) = some ns ∧ z.regs x = some v ∧ Float.Holds g ftz ns v
  | _ => True

theorem sameVal (h : Same S s z) {a : Src Nat} (ha : setIn S [a] = true) : z.val e a = s.val e a := by
  cases a <;> simp only [setIn, List.all_cons, List.all_nil, Bool.and_true] at ha <;> simp only [TState.val] <;> rw [h _ ha]
theorem sameVals (h : Same S s z) : ∀ {as : List (Src Nat)}, setIn S as = true → as.mapM (z.val e) = as.mapM (s.val e)
  | [], _ => rfl
  | a :: as, ha => by rw [List.mapM_cons, List.mapM_cons, sameVal h (setIn_cons ha).1, sameVals h (setIn_cons ha).2]
theorem heldVal (h : Held S s) {a : Src Nat} (ha : setIn S [a] = true) : ∃ v, s.val e a = some v := by
  cases a <;> simp only [setIn, List.all_cons, List.all_nil, Bool.and_true] at ha <;> simp only [TState.val]
  case reg => exact Option.isSome_iff_exists.1 (h _ ha)
  case disp => obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h _ ha); exact ⟨_, by rw [hv]; rfl⟩
  all_goals exact ⟨_, rfl⟩
theorem heldVals (h : Held S s) : ∀ {as : List (Src Nat)}, setIn S as = true → ∃ ns, as.mapM (s.val e) = some ns
  | [], _ => ⟨[], rfl⟩
  | a :: as, ha => by
    obtain ⟨v, hv⟩ := heldVal h (e := e) (setIn_cons ha).1
    obtain ⟨ns, hn⟩ := heldVals h (setIn_cons ha).2
    exact ⟨v :: ns, by rw [List.mapM_cons, hv, hn]; rfl⟩

theorem line_ok {i : Instr Nat} {g : Guard Nat} (hc : lineOk S (g, i) = some S1) (hs : Held S s) :
    g = none ∧ Can e s i ∧ (∀ r, S.testBit r = true → S1.testBit r = true) ∧
      ∀ r z, Took e s i r z → r = ⟨[], []⟩ ∧ z.pc = s.pc + 1 ∧ z.meets = s.meets ∧ ({ z with pc := 0, regs := fun _ => none } : State) = { s with pc := 0, regs := fun _ => none } ∧
        Held S1 z ∧ Same S s z ∧ ∀ y, Same S1 z y → Left e y i := by
  unfold lineOk at hc
  split at hc
  · rename_i o x as heq
    cases heq
    split at hc
    · rename_i hk
      cases hc
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hk
      obtain ⟨⟨⟨hl, hg⟩, ha⟩, hx⟩ := hk
      obtain ⟨ns, hn⟩ := heldVals hs (e := e) ha
      obtain ⟨v, hv⟩ := gives_some hg ns
      refine ⟨rfl, ⟨.all, .all v, ⟨[], []⟩, (s.set x v).adv, by simp [Instr.step, hn, hl, guard, hv]⟩, fun r hr => bit_or.2 (.inl hr), ?_⟩
      rintro r z ⟨_, c, hc⟩
      simp only [Instr.step, hn, hl, Option.bind_eq_bind, Option.bind_some, true_and, Option.bind_eq_some_iff, Option.guard_eq_some', Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨_, hg, rfl, rfl⟩ := hc
      have h1 : Same S s (s.set x (c.num 0)).adv := Same.set hx
      refine ⟨rfl, rfl, rfl, rfl, hs.set _ _, h1, fun y hy => ⟨ns, c.num 0, ?_, ?_, hg⟩⟩
      · rw [sameVals (h1.trans (hy.sub fun r hr => bit_or.2 (.inl hr))) ha, hn]
      · rw [hy x (bit_or.2 (.inr rfl))]; simp [TState.set, TState.adv]
    · cases hc
  · rename_i g ftz x as heq
    cases heq
    split at hc
    · rename_i hk
      cases hc
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hk
      obtain ⟨⟨hl, ha⟩, hx⟩ := hk
      obtain ⟨ns, hn⟩ := heldVals hs (e := e) ha
      refine ⟨rfl, ⟨.all, { num := fun _ => 0, approx := fun g ftz xs => some ⟨_, (Float.holds_total g ftz xs).choose_spec⟩ }, ⟨[], []⟩, _, by simp [Instr.step, hn, hl, guard]; rfl⟩,
        fun r hr => bit_or.2 (.inl hr), ?_⟩
      rintro r z ⟨_, c, hc⟩
      simp [Instr.step, hn, hl, guard, Option.bind_eq_some_iff] at hc
      obtain ⟨m, hm, rfl, rfl⟩ := hc
      have good : Float.Holds g ftz ns m := by
        cases he : c.approx g ftz ns with
        | none => rw [he] at hm; cases hm
        | some v =>
          rw [he] at hm
          cases hm
          exact v.2
      have h1 : Same S s (s.set x m).adv := Same.set hx
      refine ⟨rfl,rfl,rfl,rfl,hs.set _ _,h1,fun y hy => ⟨ns,m,?_,?_,good⟩⟩
      · rw [sameVals (h1.trans (hy.sub fun r hr => bit_or.2 (.inl hr))) ha,hn]
      · rw [hy x (bit_or.2 (.inr rfl))]; simp [TState.set,TState.adv]
    · cases hc
  · rename_i w x y a heq
    cases heq
    split at hc
    · rename_i hk
      cases hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hk
      obtain ⟨⟨⟨ha, hx⟩, hy⟩, hxy⟩ := hk
      obtain ⟨v, hv⟩ := heldVal hs (e := e) ha
      have key : ∀ told pick, Instr.step e s told pick (.unpack w [x, y] a) = some (⟨[], []⟩, ((s.set x (bits v 0 w)).set y (bits v w w)).adv) := fun _ _ => by
        simp [Instr.step, hv]
      refine ⟨rfl, ⟨.all, .all, _, _, key _ _⟩, fun r hr => bit_or.2 (.inl (bit_or.2 (.inl hr))), ?_⟩
      rintro r z ⟨_, _, hc⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((key _ _).symm.trans hc))
      have h1 : Same S s ((s.set x (bits v 0 w)).set y (bits v w w)).adv := (Same.set hx).trans (Same.set hy)
      refine ⟨rfl, rfl, rfl, rfl, (hs.set _ _).set _ _, h1, fun u hu => ⟨v, ?_, ?_, ?_⟩⟩
      · rw [sameVal (h1.trans (hu.sub fun r hr => bit_or.2 (.inl (bit_or.2 (.inl hr))))) ha, hv]
      · rw [hu x (bit_or.2 (.inl (bit_or.2 (.inr rfl))))]; simp [TState.set, TState.adv, hxy]
      · rw [hu y (bit_or.2 (.inr rfl))]; simp [TState.set, TState.adv]
    · cases hc
  · cases hc

variable {X : Launches} {D : Setup X} {t : X.Thread} {K : State → Prop}
  {f : List Act} {log : List Record} {done : List Record → Prop}

theorem seg_run (h : Active D t) : ∀ {len pc S S' : Nat} {s : State}, segOk backward.line len pc S = some S' → pc + len ≤ 3164 → At K s pc m [] → Held S s →
    (∀ z, At K z (pc + len) m [] → Held S' z → Same S s z → (∀ p, pc ≤ p → p < pc + len → Left (X.prog.env t) z (backward.line p).2) → Sim (X.prog.env t) (fun _ _ => True) ((script t done).plan t) n z (f,log)) → Sim (X.prog.env t) (fun _ _ => True) ((script t done).plan t) (n+len) s (f,log)
  | 0, pc, S, S', s, hc, _, ha, hs, cont => by
    cases hc
    exact cont s ha hs (fun _ _ => rfl) fun p h1 h2 => by omega
  | len + 1, pc, S, S', s, hc, hp, ha, hs, cont => by
    unfold segOk at hc
    split at hc
    · rename_i S1 h1
      have hl := ha.fetch h.text (Nat.blt_eq.mpr (by omega)) rfl
      obtain ⟨hg, can, hS, did⟩ := line_ok (e := X.prog.env t) (g := (backward.line pc).1) (i := (backward.line pc).2) h1 hs
      have hg' : Guard.eval (X.prog.env t) s (backward.line pc).1 = some true := by rw [hg]; rfl
      refine .inr (.inr ⟨can.valid hl hg', fun r z hv _ => .inl ?_⟩)
      obtain ⟨rfl, e1, e2, e3, hz, h2, hL⟩ := did r z (took hl hg' hv)
      let P := (script t done).plan t
      refine ⟨P.idle,(f,log),by rw [e2]; exact P.idles _ _,?_⟩
      refine seg_run h hc (by omega) ⟨by rw [e1, ha.pc], by rw [e2, ha.mt], fun _ _ hx => (by cases hx), by rw [e3]; exact ha.rest⟩ hz fun y hy hy1 hy2 hy3 => ?_
      refine cont y (by rwa [show pc + (len + 1) = pc + 1 + len by omega]) hy1 (h2.trans (hy2.sub hS)) fun p h1 h2 => ?_
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · exact hL y hy2
      · exact hy3 p h1 (by omega)
    · cases hc

/-- Keep the requested registers, with one consistent witness for
the values in the interval. Existing sources remain available too. -/
theorem run (h : Active D t) (len : Nat) (ks want : List Nat) (hk : b.map Prod.fst = ks)
    (hc : (Nat.ble (pc+len) 3164 && (segOk backward.line len pc (bitsOf ks)).any
      fun R => want.all fun r => R.testBit r) = true)
    (cont : ∀ z : State, Knows z b →
      (∀ p, pc ≤ p → p < pc+len → Left (X.prog.env t) z (backward.line p).2) →
      (script t done).Walk t K n (pc+len) m
        (want.map (fun r => (r,(z.regs r).getD 0)) ++ b) f log) :
    (script t done).Walk t K (n+len) pc m b f log := fun s hs => by
  subst hk
  simp only [Bool.and_eq_true,Nat.ble_eq,List.all_eq_true,Option.any_eq_true] at hc
  obtain ⟨hp,R,hS,hw⟩ := hc
  refine seg_run h hS hp ⟨hs.pc,hs.mt,fun _ _ hx => (by cases hx),hs.rest⟩
    (fun r hr => ?_) fun z hz h1 h2 h3 => ?_
  · obtain ⟨v,hv⟩ := lookup_mem.2 (bitsOf_mem.1 hr)
    rw [hs.kn hv]; rfl
  have kn : Knows z b :=
    fun r v hr => (h2 r (bitsOf_mem.2 (lookup_mem.1 ⟨v,hr⟩))).trans (hs.kn hr)
  refine cont z kn h3 z ⟨hz.pc,hz.mt,?_,hz.rest⟩
  intro r v hr
  clear hS hp cont
  induction want with
  | nil => exact kn hr
  | cons x xs ih =>
    rw [List.map_cons,List.cons_append,List.lookup_cons] at hr
    split at hr
    · rename_i e
      cases hr; cases beq_iff_eq.1 e
      obtain ⟨u,hu⟩ := Option.isSome_iff_exists.1 (h1 r (hw r (.head _)))
      rw [hu]; rfl
    · exact ih (fun y hy => hw y (.tail _ hy)) hr

end Lachesis.Backward.Main.Segment
#print axioms Lachesis.Backward.Main.Segment.run
