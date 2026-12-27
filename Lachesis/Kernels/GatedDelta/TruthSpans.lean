import Kernels.GatedDelta.TruthSpan

/-! # Every register that an address is made of stays in its interval -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

def tabR (r : Nat) : Option (Int × Int) := (rangeTab[r / 128]?).bind (·.lookup r)

theorem lookup_in {β : Type} : ∀ {l : List (Nat × β)} {r : Nat} {b : β}, l.lookup r = some b → (r, b) ∈ l
  | (a, c) :: l, r, b, h => by
    simp only [List.lookup_cons] at h
    split at h
    · rename_i h'; cases h; rw [eq_of_beq h']; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookup_in h)

theorem tab_ok {r : Nat} {I} (h : tabR r = some I) : r < regs ∧ r ≠ 0 ∧ ∀ p ∈ defsOf r, putsR r I p = true := by
  obtain ⟨l, hl, hr⟩ := Option.bind_eq_some_iff.1 h
  have hj := (List.getElem?_eq_some_iff.1 hl).1
  have := List.all_eq_true.1 buckets (r / 128) (List.mem_range'_1.2 ⟨Nat.zero_le _, by have : rangeTab.length = 66 := by decide +kernel
                                                                                       omega⟩)
  unfold bucketOk at this
  rw [hl, Option.all_some] at this
  have := List.all_eq_true.1 this (r, I) (lookup_in hr)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', List.all_eq_true] at this
  exact ⟨this.1.1.1, fun h => by rw [h] at this; exact absurd this.1.2 (by decide), this.2⟩

theorem ties_ok : ties.all (fun p => closed [(p, p)] [(p - 1, p)] && Nat.blt 0 p && Nat.blt p Site.length &&
  match line p with | (none, .alu .selp d [_, .reg x, .reg c]) => !Nat.beq x d && !Nat.beq c d | _ => false) = true := by decide +kernel

theorem mapM_fit {p : Nat} {f : Src Nat → Option Nat} : ∀ {xs : List (Src Nat)} {ns Is}, xs.mapM f = some ns → xs.mapM (srcR p) = some Is →
    (∀ a ∈ xs, ∀ v J, f a = some v → srcR p a = some J → Fit v J) → List.Forall₂ Fit ns Is
  | [], ns, Is, h1, h2, _ => by simp at h1 h2; subst h1; subst h2; exact .nil
  | a :: xs, ns, Is, h1, h2, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h1 h2
    obtain ⟨v, a1, vs, a2, rfl⟩ := h1
    obtain ⟨J, b1, Js, b2, rfl⟩ := h2
    exact .cons (h a (List.mem_cons_self ..) v J a1 b1) (mapM_fit a2 b2 fun b hb => h b (List.mem_cons_of_mem _ hb))

namespace History
variable {H : History k d} {t : Thread k} {n i : Nat} {r : Rec}

/-- What was set to 0 just before. -/
theorem zeroed (hn : n ≤ (H.runs t).length) (hi : i ≤ n) :
    ((H.st t i).pc = 459 → (H.st t i).regs 293 = some 0) ∧ ((H.st t i).pc = 5392 → (H.st t i).regs 6463 = some 0) := by
  have T := H.st_tape t
  constructor
  · intro hp
    refine T.hold H.setup (I := [(459, 459)]) (X := [(458, 459)]) (by decide +kernel) [293] [] (by decide +kernel) hn (fun f => f 293 = some 0)
      (fun h h1 => (h 293 (by simp)).trans h1) (fun h => by simp [inS] at h) (fun {i r} hi hr hx => ?_) (by simp) hi (by rw [hp]; decide) (by rw [hp]; decide)
    simp only [List.mem_singleton, Prod.mk.injEq] at hx
    have hc := T.fetch H.setup hr
    rw [hx.1] at hc
    exact alu_step (o := .mov) (xs := [.imm 0]) (ns := [0]) (by rw [hx.1]; exact hc) rfl rfl rfl (T.next hr)
  · intro hp
    refine T.hold H.setup (I := [(5386, 5392)]) (X := [(5385, 5386)]) (by decide +kernel) [6463] [] (by decide +kernel) hn (fun f => f 6463 = some 0)
      (fun h h1 => (h 6463 (by simp)).trans h1) (fun h => by simp [inS] at h) (fun {i r} hi hr hx => ?_) (by simp) hi (by rw [hp]; decide) (by rw [hp]; decide)
    simp only [List.mem_singleton, Prod.mk.injEq] at hx
    have hc := T.fetch H.setup hr
    rw [hx.1] at hc
    exact alu_step (o := .mov) (xs := [.imm 0]) (ns := [0]) (by rw [hx.1]; exact hc) rfl rfl rfl (T.next hr)

/-- The registers of the table are in their intervals at a state. -/
def In (H : History k d) (t : Thread k) (i : Nat) : Prop :=
  ∀ r I, tabR r = some I → inS (spanOf r) (H.st t i).pc = true → ∀ v, (H.st t i).regs r = some v → Fit v I

theorem range_fit (hn : n ≤ (H.runs t).length) (hi : i ≤ n) (hlt : (H.st t i).pc < Site.length) (h : H.In t i) {x : Nat} (hx : inS (spanOf x) (H.st t i).pc = true) {v J}
    (hv : (H.st t i).regs x = some v) (hJ : rangeAt (H.st t i).pc x = some J) : Fit v J := by
  unfold rangeAt at hJ
  cases h0 : Nat.beq x 0 with
  | true =>
    obtain rfl := Nat.eq_of_beq_eq_true h0
    rw [h0, Bool.cond_true] at hJ
    cases hJ
    have := H.known_tid t hn i hi hlt (0, t.2.val) (by simp) hx
    rw [hv] at this; cases this
    have := t.2.isLt
    have := H.setup.nthreads
    exact ⟨t.2.val, 0, by simp, by simp only; omega, by simp⟩
  | false =>
    rw [h0, Bool.cond_false] at hJ
    cases h1 : Nat.beq (H.st t i).pc 459 && Nat.beq x 293 || Nat.beq (H.st t i).pc 5392 && Nat.beq x 6463 with
    | false => rw [h1, Bool.cond_false] at hJ; exact h x J hJ hx v hv
    | true =>
      rw [h1, Bool.cond_true] at hJ; cases hJ
      obtain rfl : v = 0 := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h1
        rcases h1 with ⟨a, rfl⟩ | ⟨a, rfl⟩
        · have := (zeroed hn hi).1 a; rw [hv] at this; exact Option.some.inj this
        · have := (zeroed hn hi).2 a; rw [hv] at this; exact Option.some.inj this
      exact ⟨0, 0, by simp, by simp, by simp⟩

theorem src_fit (hn : n ≤ (H.runs t).length) (hi : i ≤ n) (hlt : (H.st t i).pc < Site.length) (h : H.In t i) {a : Src Nat} (ha : a ∈ Guard.srcs (line (H.st t i).pc).1 ++ (line (H.st t i).pc).2.srcs)
    {v J} (hv : (H.st t i).val (env k d t) a = some v) (hJ : srcR (H.st t i).pc a = some J) : Fit v J := by
  unfold srcR at hJ
  split at hJ
  · rename_i x
    exact range_fit hn hi hlt h ((line_is hlt).reads x (mem_regsOf ha (.inl rfl))).2 hv hJ
  · cases hJ; cases hv; exact fit_sgn _
  · rename_i x c
    obtain ⟨I, h1, rfl⟩ := Option.map_eq_some_iff.1 hJ
    obtain ⟨u, h2, rfl⟩ := Option.map_eq_some_iff.1 hv
    obtain ⟨u, h6, h2'⟩ := Option.bind_eq_some_iff.1 h2
    cases h2'
    obtain ⟨z, e, h3, h4, h5⟩ := range_fit hn hi hlt h ((line_is hlt).reads x (mem_regsOf ha (.inr ⟨_, _, rfl⟩))).2 h6 h1
    refine ⟨z + c, e - (u + c) / 4294967296, by simp only; omega, by simp only; omega, ?_⟩
    simp only [ofInt]
    have : (0 : Int) ≤ (u + c : Int) % 2 ^ 32 := Int.emod_nonneg _ (by decide)
    rw [Int.toNat_of_nonneg this]
    omega
  · cases hJ

theorem tie_fit (hn : n ≤ (H.runs t).length) (hi : i ≤ n) (hlt : (H.st t i).pc < Site.length) (h : H.In t i) {xs : List (Src Nat)} {ns I} {d' : Nat}
    (hl : line (H.st t i).pc = (none, .alu .selp d' xs)) (hx : xs.mapM ((H.st t i).val (env k d t)) = some ns) (ht : tieR (H.st t i).pc xs I = true) : Fit (AluOp.selp.apply ns) I := by
  have T := H.st_tape t
  unfold tieR at ht
  rw [Bool.and_eq_true, List.contains_iff_mem] at ht
  obtain ⟨h1, h2⟩ := ht
  have h3 := List.all_eq_true.1 ties_ok _ h1
  rw [hl] at h3
  simp only [Bool.and_eq_true, Nat.blt_eq] at h3
  obtain ⟨h3, h3'⟩ := h3
  split at h2
  · rename_i a x c c' x' N hq
    simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true', Option.any_eq_true, decide_eq_true_eq] at h2
    obtain ⟨⟨⟨rfl, rfl⟩, hne⟩, J, hJ, ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩ := h2
    have hne : x ≠ c := by rintro rfl; rw [Nat.beq_refl] at hne; cases hne
    have hin : inS [((H.st t i).pc, (H.st t i).pc)] (H.st t i).pc = true := by rw [inS_iff]; simp
    have hrs := fun y hy => (line_is hlt).reads y hy
    rw [hl] at hrs
    have key := T.hold H.setup (I := [((H.st t i).pc, (H.st t i).pc)]) (X := [((H.st t i).pc - 1, (H.st t i).pc)]) h3.1.1 [c, x] [] (by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h3'
        have key : ∀ y ∈ [c, x], y ≠ d' ∧ y < regs := fun y hy => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · exact ⟨Nat.ne_of_beq_eq_false h3'.2, (hrs _ (by simp [Instr.srcs, regsOf, Guard.srcs])).1⟩
          · exact ⟨Nat.ne_of_beq_eq_false h3'.1, (hrs _ (by simp [Instr.srcs, regsOf, Guard.srcs])).1⟩
        simp only [List.all_eq_true, Bool.and_eq_true, Nat.blt_eq, Bool.or_eq_true, Bool.not_eq_true']
        refine fun y hy => ⟨(key y hy).2, fun q hq' => .inl ?_⟩
        by_contra hin'
        rw [Bool.not_eq_false, inS_iff] at hin'
        simp only [List.mem_singleton, exists_eq_left] at hin'
        obtain rfl : q = (H.st t i).pc := by omega
        have := (defs_iff hlt (key y hy).2).1 hq'
        rw [hl] at this
        exact (key y hy).1 (by simpa [Instr.dsts] using this)) hn
      (fun f => ∀ v w, f x = some v → f c = some w → w = 0 → v % 2 ^ 32 ≠ N % 2 ^ 32)
      (fun h' h1 v w hv hw => h1 v w ((h' x (by simp)).symm.trans hv) ((h' c (by simp)).symm.trans hw))
      (fun h => by rw [inS_iff] at h; simp at h; omega)
      (fun {j s} hj hs hm => by
        simp only [List.mem_singleton, Prod.mk.injEq] at hm
        intro v w hv hw h0
        have hc := T.fetch H.setup hs
        rw [hm.1, hq] at hc
        have w' := T.went H.setup hs
        rw [hm.1, hq] at w'
        rw [w'.keep x (by simp [Instr.dsts, hne])] at hv
        have := alu_step (o := .setp .eq 32 false) (xs := [.reg x, .imm N]) (ns := [v, N]) (by rw [hm.1]; exact hc) rfl rfl (by simp [TState.val, hv]) (T.next hs)
        rw [hw] at this
        have := Option.some.inj this
        subst h0
        intro e
        simp [AluOp.apply, Cmp.on, Cmp.test] at this
        omega)
      (by simp) hi hlt hin
    simp only [List.mapM_cons, List.mapM_nil, TState.val, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx
    obtain ⟨_, ⟨v, hv, _, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩ := hx
    simp only [AluOp.apply]
    split
    · rename_i hw0
      have h5 := key v w hv hw hw0
      obtain ⟨z, e, f1, f2, f3⟩ := range_fit hn hi hlt h (hrs x (by simp [Instr.srcs, regsOf, Guard.srcs])).2 hv hJ
      exact ⟨z, e, by omega, by omega, f3⟩
    · exact (fit_sgn a).wide e3
  · cases h2

/-- **Every register of the table is in its interval.** -/
theorem spans (hn : n ≤ (H.runs t).length) (past : H.Past t n) : ∀ {i : Nat}, i ≤ n → (H.st t i).pc < Site.length → H.In t i
  | 0, _, _ => by
    intro r I hI hs
    rw [(H.st_tape t).zero] at hs
    obtain ⟨hr, h0, hd⟩ := tab_ok hI
    have h8 := span_first hr hs
    have : (List.range 8).all (fun r => (tabR r).isNone) = true := by decide +kernel
    have := List.all_eq_true.1 this r (List.mem_range.2 h8)
    rw [hI] at this; cases this
  | i + 1, hi, hlt' => by
    have T := H.st_tape t
    have hr := List.getElem?_eq_getElem (l := H.runs t) (i := i) (by omega)
    have w := T.went H.setup hr
    have hlt := T.lt H.setup hr
    have ih := spans hn past (i := i) (by omega) hlt
    intro r I hI hs v hv
    obtain ⟨hrr, h0, hd⟩ := tab_ok hI
    by_cases h95 : r = 95
    · subst h95
      have := H.known_warp hn past (i + 1) hi hlt' (95, 1024) (by simp) hs
      rw [hv] at this; cases this
      have : tabR 95 = some (1024, 1024) := by decide +kernel
      rw [this] at hI; cases hI
      exact ⟨1024, 0, by simp, by simp, by simp⟩
    by_cases hdef : (H.st t i).pc ∈ defsOf r
    · have hp := hd _ hdef
      have hm := (defs_iff hlt hrr).1 hdef
      have hc := T.fetch H.setup hr
      have hsr := srcs_some (fun x => T.some_ H.setup hr (x := x)) (e := env k d t)
      have fit : ∀ {a} (_ : a ∈ Guard.srcs (line (H.st t i).pc).1 ++ (line (H.st t i).pc).2.srcs) {v J}, (H.st t i).val (env k d t) a = some v → srcR (H.st t i).pc a = some J → Fit v J :=
        fun ha _ _ hv hJ => src_fit hn (by omega) hlt ih ha hv hJ
      unfold putsR at hp
      split at hp
      · rename_i o d' xs hl
        rw [hl] at hm hc hsr fit
        obtain rfl : r = d' := by simpa [Instr.dsts] using hm
        rw [Bool.and_eq_true, Bool.and_eq_true] at hp
        obtain ⟨ns, hns⟩ : ∃ ns, xs.mapM ((H.st t i).val (env k d t)) = some ns := ⟨_, mapM_all (g := fun a => ((H.st t i).val (env k d t) a).getD 0) fun a ha => by
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hsr a (by simpa [Guard.srcs, Instr.srcs] using ha))
          rw [hv]; rfl⟩
        have := alu_step hc hp.1.2 hp.1.1 hns (T.next hr)
        rw [hv] at this; cases this
        rw [Bool.or_eq_true] at hp
        rcases hp.2 with h1 | h1
        · obtain ⟨J, h2, h3⟩ := (Option.any_eq_true _ _).1 h1
          obtain ⟨Js, h4, h5⟩ := Option.bind_eq_some_iff.1 h2
          exact (alu_fit (mapM_fit hns h4 fun a ha v J hv hJ => fit (by simpa [Guard.srcs, Instr.srcs] using ha) hv hJ) h5).wide h3
        · obtain rfl : o = .selp := by
            have h2 : (line (H.st t i).pc).2 = .alu .selp r xs := by
              have h3 := (Bool.and_eq_true _ _ ▸ h1 : _ ∧ _).1
              rw [List.contains_iff_mem] at h3
              have h4 := List.all_eq_true.1 ties_ok _ h3
              rw [hl] at h4 ⊢
              simp only [Bool.and_eq_true] at h4
              have h5 := h4.2
              split at h5
              · rename_i h6; cases h6; rfl
              · cases h5
            rw [hl] at h2; cases h2; rfl
          exact tie_fit hn (by omega) hlt ih hl hns h1
      · exact absurd (Nat.eq_of_beq_eq_true hp) h95
    · rw [w.keep r fun hm => hdef ((defs_iff hlt hrr).2 hm)] at hv
      rcases w.goes with hg | hg
      · exact ih r I hI ((span_in hrr hlt hg hs).resolve_right hdef) v hv
      · rw [hg, H.setup.length t] at hlt'; omega

end History
end Lachesis.GatedDelta
