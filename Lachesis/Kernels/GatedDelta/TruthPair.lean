import Kernels.GatedDelta.TruthRun
import Kernels.GatedDelta.TruthUnison

/-! # The lanes of a warp go through the text together

Two lanes of a warp that have made as many meetings are at one line and share their numbers, but for
what loads and shuffles give, which is a premise. -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

structure Together (p : Nat) (g : Guard Nat) (i : Instr Nat) : Prop where
  gives : told p i = true ∨ (∀ d ∈ Instr.dsts i, shared d = false) ∨
    ((∃ o d xs, i = .alu o d xs ∧ detOp o = true) ∨ ∃ w ds a, i = .unpack w ds a) ∧ ∀ r ∈ regsOf i.srcs, shared r = true
  meets : i.mask = none ∨ i.mask = some (.imm full) ∧ plain i = true
  parts : ∀ c b, g = some (c, b) → shared c = true ∨ ∀ q ∈ succs p g i, into (joinAt p) q = true

structure Alone (p : Nat) (g : Guard Nat) (i : Instr Nat) : Prop where
  mute : i.mask = none
  gives : ∀ d ∈ Instr.dsts i, shared d = false
  stays : ∀ q ∈ succs p g i, into (joinAt p) q = true

theorem line_pair {p : Nat} (hp : p < Site.length) : (together p = true → Together p (line p).1 (line p).2) ∧ (together p = false → Alone p (line p).1 (line p).2) := by
  have h := pair_ok hp
  have hl := (line_is hp).fits
  unfold pairOk at h
  generalize line p = l at h hl; obtain ⟨g, i⟩ := l
  constructor <;> intro ht <;> simp only [ht, Bool.cond_true, Bool.cond_false, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  · obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨?_, ?_, fun c b hg => ?_⟩
    · rcases h1 with (h1 | h1) | ⟨h1, h4⟩
      · exact .inl h1
      · exact .inr (.inl h1)
      · refine .inr (.inr ⟨?_, h4⟩)
        split at h1
        · exact .inl ⟨_, _, _, rfl, h1⟩
        · exact .inr ⟨_, _, _, rfl⟩
        · cases h1
    · split at h2
      · rename_i hm; exact .inl hm
      · rename_i n hm; simp only [Bool.and_eq_true, Nat.beq_eq] at h2; exact .inr ⟨by rw [hm, h2.1]; rfl, h2.2⟩
      · cases h2
    · subst hg; simpa using h3
  · exact ⟨h.1.1.1, h.1.2, h.2⟩

/-- How often a thread has been at a line. -/
def cnt (st : Nat → State) (K : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => cnt st K i + if (st i).pc = K then 1 else 0

/-- Where a lane may be while the others wait at `j`. -/
def Hd (j q : Nat) : Prop := into j q = true ∨ Site.length ≤ q

def Same (s s' : State) : Prop := ∀ r, shared r = true → s.regs r = s'.regs r

/-- Two lanes that are together, or of which one waits where the other will come. -/
structure Tog (st st' : Nat → State) (i i' : Nat) : Prop where
  meets : (st i).meets = (st' i').meets
  same : Same (st i) (st' i')
  cnt : ∀ K, together K = true → cnt st K i = cnt st' K i'
  hd : ∃ j, Hd j (st i).pc ∧ Hd j (st' i').pc

theorem Tog.symm {st st' : Nat → State} {i i' : Nat} (h : Tog st st' i i') : Tog st' st i' i :=
  ⟨h.meets.symm, fun r hr => (h.same r hr).symm, fun K hK => (h.cnt K hK).symm, let ⟨j, a, b⟩ := h.hd; ⟨j, b, a⟩⟩

variable {k : KLaunch} {d : KDecoded} {t t' : Thread k} {rs rs' : List Rec} {st st' : Nat → State}

/-- Each line of a lane that is a meeting has one. -/
def Fine (rs : List Rec) (st : Nat → State) (I : Nat) : Prop := ∀ {i r}, i < I → rs[i]? = some r → (line (st i).pc).2.mask.isSome →
  ∃ l o ins, MeetR r l o ins

/-- What the lines `told` give both lanes is the same. -/
def Told2 (st st' : Nat → State) (I I' : Nat) : Prop := ∀ {i i'}, i < I → i' < I' → Tog st st' i i' → (st i).pc = (st' i').pc → told (st i).pc (line (st i).pc).2 = true →
  ∀ x ∈ Instr.dsts (line (st i).pc).2, shared x = true → (st (i + 1)).regs x = (st' (i' + 1)).regs x

section
variable (h : Setup k d) (T : Tape t (env k d t) rs st) (T' : Tape t' (env k d t') rs' st')
include h T

theorem Tog.apart {i i' : Nat} (hi : i < rs.length) (g : Tog st st' i i') (hn : together (st i).pc = false) : Tog st st' (i + 1) i' := by
  have hr := List.getElem?_eq_getElem (l := rs) (i := i) hi
  have hp := T.lt h hr
  have A := (line_pair hp).2 hn
  have w := T.went h hr
  obtain ⟨j, h1, h2⟩ := g.hd
  have hj : joinAt (st i).pc = j := by
    rcases h1 with h1 | h1
    · simpa [into, hn] using h1
    · omega
  refine ⟨(T.mute h hr A.mute).1.trans g.meets, fun r hr => ?_, fun K hK => ?_, j, ?_, h2⟩
  · rw [w.keep r fun hm => by rw [A.gives r hm] at hr; cases hr]; exact g.same r hr
  · rw [← g.cnt K hK]; simp only [GatedDelta.cnt]
    rw [ite_eq_right (by rintro rfl; rw [hn] at hK; cases hK), Nat.add_zero]
  · rcases w.goes with h6 | h6
    · rw [← hj]; exact .inl (A.stays _ h6)
    · exact .inr (by rw [h6, h.length t])

theorem vals_same {s s' : State} (hs : Same s s') : ∀ {xs : List (Src Nat)}, (∀ r ∈ regsOf xs, shared r = true) → xs.mapM (s.val (env k d t)) = xs.mapM (s'.val (env k d t')) := by
  intro xs hx
  have key : ∀ a ∈ xs, s.val (env k d t) a = s'.val (env k d t') a := by
    intro a ha
    cases a with
    | reg r => exact hs r (hx r (mem_regsOf ha (.inl rfl)))
    | disp r w k => simp only [TState.val]; rw [hs r (hx r (mem_regsOf ha (.inr ⟨w, k, rfl⟩)))]
    | imm n => rfl
    | shared n => simp only [TState.val]; rw [h.window t, h.window t']
  clear hx
  induction xs with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons]; rw [key a (.head _), ih fun b hb => key b (.tail _ hb)]

omit h T in
theorem unpack_step {e : Env Nat Loc} {s s' : State} {r : Rec} {w v : Nat} {ds : List Nat} {a : Src Nat} (hc : e.code[s.pc]? = some (none, .unpack w ds a)) (hv : s.val e a = some v) (hn : Next e s r s') :
    s'.regs = (ds.zipIdx.foldl (fun t (d, i) => t.set d (bits v (i * w) w)) s).regs := by
  have hs : ∀ a z, Valid e s a z → z.regs = (ds.zipIdx.foldl (fun t (d, i) => t.set d (bits v (i * w) w)) s).regs := fun a z hx => by
    obtain ⟨_, _, h⟩ := Flow.took hc rfl hx
    simp only [Instr.step, hv, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; rfl
  rcases hn with hx | hn
  · exact hs _ _ hx
  · exfalso
    refine hn.noStep.2 ⟨[], []⟩ (ds.zipIdx.foldl (fun t (d, i) => t.set d (bits v (i * w) w)) s).adv ?_
    unfold Valid; rw [hc]
    exact ⟨.all, .all, by simp only [step, Guard.eval, Instr.step, hv, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl⟩

omit h T in
theorem fold_same {α : Type} (k : α → Nat) (v : α → Nat) {x : Nat} : ∀ (l : List α) (s s' : State), (x ∈ l.map k ∨ s.regs x = s'.regs x) → (l.foldl (fun t p => t.set (k p) (v p)) s).regs x = (l.foldl (fun t p => t.set (k p) (v p)) s').regs x
  | [], s, s', h => by simpa using h
  | a :: l, s, s', h => by
    refine fold_same k v l _ _ ?_
    by_cases hd : x = k a
    · right; simp [TState.set, hd]
    · rcases h with h | h
      · left; simpa [hd] using h
      · right; simpa [TState.set, hd] using h

include T' in
theorem Tog.both {I I' i i' : Nat} (hi : i < I) (hi' : i' < I') (hI : I < rs.length) (hI' : I' < rs'.length) (g : Tog st st' i i') (hp : (st i).pc = (st' i').pc) (hc : together (st i).pc = true)
    (F : Fine rs st I) (F' : Fine rs' st' I') (S : Told2 st st' I I') : Tog st st' (i + 1) (i' + 1) := by
  have hr := List.getElem?_eq_getElem (l := rs) (i := i) (by omega)
  have hr' := List.getElem?_eq_getElem (l := rs') (i := i') (by omega)
  have hlt := T.lt h hr
  have A := (line_pair hlt).1 hc
  have w := T.went h hr
  have w' := T'.went h hr'
  have hl := line_is hlt
  have hcd := T.fetch h hr
  have hcd' := T'.fetch h hr'
  have hv := fun x => T.some_ h hr (x := x)
  have hu := T.mute h hr
  have hu' := T'.mute h hr'
  have F := F hi hr
  have F' := F' hi' hr'
  have S := S hi hi' g hp
  have on1 := T.on' h hr
  have on2 := T'.on' h hr'
  have ex1 := T.exits h hr
  have ex2 := T'.exits h hr'
  have ju1 := fun q => T.jumps h (q := q) hr
  have ju2 := fun q => T'.jumps h (q := q) hr'
  rw [← hp] at w' hcd' hu' F' on2 ex2 ju2
  have hm : (st (i + 1)).meets = (st' (i' + 1)).meets := by
    cases hk : (line (st i).pc).2.mask with
    | none => rw [(hu hk).1, (hu' hk).1, g.meets]
    | some m => rw [T.counts h hr (F (by rw [hk]; rfl)), T'.counts h hr' (F' (by rw [hk]; rfl)), g.meets]
  have hs : Same (st (i + 1)) (st' (i' + 1)) := by
    intro x hx
    by_cases hd : x ∈ Instr.dsts (line (st i).pc).2
    · rcases A.gives with h1 | h1 | ⟨h1, h2⟩
      · exact S h1 x hd hx
      · rw [h1 x hd] at hx; cases hx
      · generalize line (st i).pc = l at h1 h2 hcd hcd' hv hl hd; obtain ⟨g0, a⟩ := l
        have hg : g0 = none := hl.bare.resolve_right (by rintro ⟨q, rfl⟩; rcases h1 with ⟨_, _, _, h1, -⟩ | ⟨_, _, _, h1⟩ <;> cases h1)
        subst hg
        have e1 := vals_same (t := t) (t' := t') h T g.same h2
        have hs := srcs_some (e := env k d t) (s := st i) (l := a.srcs) fun x hx => hv x (by simpa [Guard.srcs] using hx)
        rcases h1 with ⟨o, y, xs, rfl, ho⟩ | ⟨b, ys, a, rfl⟩
        · obtain ⟨ns, hns⟩ := Option.isSome_iff_exists.1 (mapM_isSome (f := (st i).val (env k d t)) hs)
          have hl2 : Nat.beq xs.length o.arity = true := by have := hl.fits; simp only [fits, Bool.and_eq_true] at this; exact this.2
          obtain rfl : x = y := by simpa [Instr.dsts] using hd
          rw [alu_step hcd hl2 ho hns (T.next hr), alu_step (hp ▸ hcd') hl2 ho (e1 ▸ hns) (T'.next hr')]
        · have h0 : (st i).val (env k d t) a = (st' i').val (env k d t') a := by
            have := e1; simp only [Instr.srcs, List.mapM_cons, List.mapM_nil] at this
            revert this; cases (st i).val (env k d t) a <;> cases (st' i').val (env k d t') a <;> simp
          obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.1 (hs a (by simp [Instr.srcs]))
          rw [unpack_step hcd hv' (T.next hr), unpack_step (hp ▸ hcd') (h0 ▸ hv') (T'.next hr')]
          exact fold_same (fun p : Nat × Nat => p.1) _ _ _ _ (.inl (by simpa [Instr.dsts] using hd))
    · rw [w.keep x hd, w'.keep x hd]; exact g.same x hx
  refine ⟨hm, hs, fun K hK => by simp only [GatedDelta.cnt, g.cnt K hK, hp], ?_⟩
  have key : (st (i + 1)).pc = (st' (i' + 1)).pc → ∃ j, Hd j (st (i + 1)).pc ∧ Hd j (st' (i' + 1)).pc := by
    intro hq; rw [← hq]
    cases ht : together (st (i + 1)).pc with
    | true => exact ⟨(st (i + 1)).pc, .inl (by simp [into, ht]), .inl (by simp [into, ht])⟩
    | false => exact ⟨joinAt (st (i + 1)).pc, .inl (by simp [into, ht]), .inl (by simp [into, ht])⟩
  have g1 := w.goes
  have g2 := w'.goes
  rw [h.length] at g1 g2
  generalize hln : line (st i).pc = l at A hcd hcd' hl on1 on2 ex1 ex2 ju1 ju2 F F' g1 g2 hv; obtain ⟨g0, a⟩ := l
  cases g0 with
  | some c =>
    obtain ⟨c, b⟩ := c
    obtain ⟨q, rfl⟩ := hl.bare.resolve_left (by simp)
    rcases A.parts c b rfl with h1 | h1
    · obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.1 (hv c (by simp [Guard.srcs, regsOf]))
      refine key ?_
      rw [(bra_step hcd hv' (T.next hr)).1, (bra_step (hp ▸ hcd') (g.same c h1 ▸ hv') (T'.next hr')).1, hp]
    · refine ⟨joinAt (st i).pc, ?_, ?_⟩
      · exact g1.imp (h1 _) (·.ge)
      · rw [← hp] at g2; exact g2.imp (h1 _) (·.ge)
  | none =>
    refine key ?_
    by_cases hpl : plain a = true
    · rw [on1 hpl (T.lt h (List.getElem?_eq_getElem (l := rs) (i := i + 1) (by omega))), on2 hpl (T'.lt h (List.getElem?_eq_getElem (l := rs') (i := i' + 1) (by omega))), hp]
    · have := hl.fits
      cases a <;> simp [plain, fits] at hpl this
      · rw [ju1 _ rfl, ju2 _ rfl]
      · rw [ex1 rfl rfl, ex2 rfl rfl]
include T' in
theorem Tog.zero (hc : t'.1 = t.1) (hw : wp t' = wp t) : Tog st st' 0 0 := by
  have e : ∀ u : Thread k, (env k d u).start.meets = 0 := fun _ => rfl
  have e' : ∀ u : Thread k, (env k d u).start.pc = 0 := fun _ => rfl
  refine ⟨by rw [T.zero, T'.zero]; rfl, fun r hr => ?_, fun _ _ => rfl, 0, .inl ?_, .inl ?_⟩
  · rw [T.zero, T'.zero, show (env k d t).start.regs = _ from h.initial t, show (env k d t').start.regs = _ from h.initial t', hc]
    rcases r with _ | r
    · exact absurd hr (by decide +kernel)
    · rfl
  · rw [T.zero, e']; decide +kernel
  · rw [T'.zero, e']; decide +kernel

include T' in
/-- **Two lanes of a warp that come to a meeting with one count** come to it at one line and with the same
shared numbers, and were together all the way. -/
theorem agree (hc : t'.1 = t.1) (hw : wp t' = wp t) {I I' : Nat} (hI : I < rs.length) (hI' : I' < rs'.length)
    (hm : (line (st I).pc).2.mask.isSome) (hm' : (line (st' I').pc).2.mask.isSome) (hmt : (st I).meets = (st' I').meets)
    (F : Fine rs st I) (F' : Fine rs' st' I') (S : Told2 st st' I I') :
    (Tog st st' I I' ∧ (st I).pc = (st' I').pc) ∧ (∀ i ≤ I, ∃ i' ≤ I', Tog st st' i i') ∧ ∀ i' ≤ I', ∃ i ≤ I, Tog st st' i i' := by
  have get : ∀ {i}, i ≤ I → rs[i]? = some (rs.getD i ⟨[], []⟩) := fun hi => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (l := rs) (show _ < rs.length by omega)]; rfl
  have get' : ∀ {i}, i ≤ I' → rs'[i]? = some (rs'.getD i ⟨[], []⟩) := fun hi => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (l := rs') (show _ < rs'.length by omega)]; rfl
  have meets_tog : ∀ {p}, p < Site.length → (line p).2.mask.isSome → together p = true := fun hp hk => by
    by_contra hn
    rw [((line_pair hp).2 (by simpa using hn)).mute] at hk; cases hk
  have c1 := meets_tog (T.lt h (get le_rfl)) hm
  have c2 := meets_tog (T'.lt h (get' le_rfl)) hm'
  have walk : ∀ n i i', i ≤ I → i' ≤ I' → (I - i) + (I' - i') = n → Tog st st' i i' →
      (Tog st st' I I' ∧ (st I).pc = (st' I').pc) ∧ (∀ j, i ≤ j → j ≤ I → ∃ j' ≤ I', Tog st st' j j') ∧ ∀ j', i' ≤ j' → j' ≤ I' → ∃ j ≤ I, Tog st st' j j' := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro i i' hi hi' hn g
    have ext : ∀ {a a'}, (a = i ∨ a = i + 1) → (a' = i' ∨ a' = i' + 1) → a ≤ I → a' ≤ I' → a + a' ≠ i + i' → Tog st st' a a' → (Tog st st' I I' ∧ (st I).pc = (st' I').pc) ∧ (∀ j, i ≤ j → j ≤ I → ∃ j' ≤ I', Tog st st' j j') ∧ ∀ j', i' ≤ j' → j' ≤ I' → ∃ j ≤ I, Tog st st' j j' := fun {a a'} ha ha' h1 h2 h3 h4 => by
      obtain ⟨r1, r2, r3⟩ := ih _ (by omega) a a' h1 h2 rfl h4
      refine ⟨r1, fun j h5 h6 => ?_, fun j h5 h6 => ?_⟩
      · by_cases h7 : a ≤ j
        · exact r2 j h7 h6
        · obtain rfl : j = i := by omega
          exact ⟨i', hi', g⟩
      · by_cases h7 : a' ≤ j
        · exact r3 j h7 h6
        · obtain rfl : j = i' := by omega
          exact ⟨i, hi, g⟩
    by_cases h1 : i < I ∧ together (st i).pc = false
    · exact ext (.inr rfl) (.inl rfl) h1.1 hi' (by omega) (g.apart h T (by omega) h1.2)
    by_cases h2 : i' < I' ∧ together (st' i').pc = false
    · exact ext (.inl rfl) (.inr rfl) hi h2.1 (by omega) (g.symm.apart h T' (by omega) h2.2).symm
    have t1 : together (st i).pc = true := by
      by_cases h3 : i < I
      · simpa [h3] using h1
      · rw [show i = I by omega]; exact c1
    have t2 : together (st' i').pc = true := by
      by_cases h3 : i' < I'
      · simpa [h3] using h2
      · rw [show i' = I' by omega]; exact c2
    have l1 := T.lt h (get hi)
    have l2 := T'.lt h (get' hi')
    have hq : (st i).pc = (st' i').pc := by
      obtain ⟨j, a, b⟩ := g.hd
      have a := a.resolve_right (by omega)
      have b := b.resolve_right (by omega)
      simp only [into, t1, t2, Bool.cond_true, Nat.beq_eq] at a b
      rw [a, b]
    by_cases h3 : i < I
    · by_cases h4 : i' < I'
      · exact ext (.inr rfl) (.inr rfl) h3 h4 (by omega) (g.both h T T' h3 h4 hI hI' hq t1 F F' S)
      · obtain rfl : i' = I' := by omega
        exfalso
        have h5 := T.counts h (get hi) (F h3 (get hi) (hq ▸ hm'))
        have h6 := T.mono h (i := i + 1) (j := I) h3 hI.le
        have := g.meets; omega
    · obtain rfl : i = I := by omega
      by_cases h4 : i' < I'
      · exfalso
        have h5 := T'.counts h (get' hi') (F' h4 (get' hi') (hq ▸ hm))
        have h6 := T'.mono h (i := i' + 1) (j := I') h4 hI'.le
        have := g.meets; omega
      · obtain rfl : i' = I' := by omega
        exact ⟨⟨g, hq⟩, fun j h5 h6 => ⟨i', le_refl _, by rwa [show j = i by omega]⟩, fun j h5 h6 => ⟨i, le_refl _, by rwa [show j = i' by omega]⟩⟩
  obtain ⟨r1, r2, r3⟩ := walk _ 0 0 (Nat.zero_le _) (Nat.zero_le _) rfl (Tog.zero h T T' hc hw)
  exact ⟨r1, fun i hi => r2 i (Nat.zero_le _) hi, fun i hi => r3 i (Nat.zero_le _) hi⟩
end

end Lachesis.GatedDelta
