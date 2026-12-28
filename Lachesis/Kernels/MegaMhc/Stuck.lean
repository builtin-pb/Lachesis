import Kernels.MegaMhc.Stopped
import Kernels.MegaMoeEightGpus.Ring.Last
import Proofs.Kit.Warp.Waits

/-! # What the word of a stopped wait does not hold

A thread that halts is not answered by the last write of its word (`Halts.obj`). So it lacks an arrival at a counted word (`Halts.lacks`), an arrival of the phase before at an mbarrier's (`Halts.parity`), one of its phase at a named barrier's (`Halts.phase`), and the number that ends its poll (`Halts.number`). -/

namespace Lachesis.MegaMhc
open Front Flow Exec Exec.Ring

set_option maxRecDepth 100000

theorem bits8 (n i : Nat) : bits n (8 * i) 8 = n / 256 ^ i % 256 := by
  unfold bits; rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
theorem byte_le {w : Nat} : ∀ {a b : Nat}, a < 256 ^ w → (∀ i < w, a / 256 ^ i % 256 = 0 ∨ a / 256 ^ i % 256 = b / 256 ^ i % 256) → a ≤ b := by
  induction w with
  | zero => intro a b h _; simp at h; omega
  | succ w ih =>
    intro a b h hb
    have h0 := hb 0 (by omega)
    simp only [Nat.pow_zero, Nat.div_one] at h0
    have h1 : a / 256 ≤ b / 256 := ih (by rw [Nat.pow_succ] at h; omega) fun i hi => by
      have := hb (i + 1) (by omega)
      rwa [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    omega
theorem wait_lines : ((List.range (tlen + 2)).all fun p => (meetForm (lines p).2 || soloK (lines p).2 || (match (lines p).2 with | .cpBulk .. | .tcSt .. | .redAsync .. | .trap => true | _ => false)) && (!waitK (lines p).2 || (lines p).1.isNone)) = true := by decide +kernel

namespace Run
variable {S : Launches} {X : Run S} {κ : Fin S.launches.length} {u : Threads S} {i j : Nat} {a : Access Loc Empty .thread}

/-- What a halting wait's word holds does not answer it. -/
theorem Halts.obj (st : X.Stops κ) (h : X.Halts u i j a) {v0 : Val} (ho : v0.obj = true) {l0 : Loc} (hl0 : l0 ∈ a.fp.map (sid S).byte) (H : ∀ w l, l ∈ a.fp.map (sid S).byte → X.LastW w l → X.H.wv w = v0) : (a.op.withVal v0).answers = false := by
  obtain ⟨v, h1, h2⟩ := h.fails
  obtain ⟨w, hw⟩ := st.last_ l0
  obtain ⟨w', l', ⟨h3, h4⟩, h5⟩ := h1.object_source (h1.obj_of (w := w) (l := l0) ⟨hl0, hw⟩ (by rw [H w l0 hl0 hw]; exact ho))
  rw [H w' l' h3 h4] at h5
  exact h5 ▸ h2

/-- The last write of a counted word holds the number of its arrivals. -/
theorem counted_last {l : Loc} [hl : (sid S).Lone l] (hC : X.H.Counted l) {w : X.E} (hw : X.LastW w l) {A : Finset X.E} (hA : ∀ a, a ∈ A ↔ X.H.Arrival l a) : X.H.wv w = .arrived A.card := by
  classical
  obtain ⟨h1, h2, h3⟩ := hw
  have hcnt := bar_count X.ha (fun x l' h1 h2 => hC.one h1 h2) (A := A) (fun w h4 h5 => (hC.writes h4 h5).imp_right (hA w).2) (fun a ha => (hA a).1 ha) hC.init
  have hev : ∀ x ∈ A, X.H.Writes x ∧ X.H.In x l ∧ ¬X.H.IsInit x := fun x hx => by
    obtain ⟨t, r, k, s, u, he⟩ := (hA x).1 hx
    exact ⟨by simp [Exec.Writes, Exec.acc?, he, Op.writes], by show l ∈ X.H.fp x; rw [Exec.fp_own he]; exact List.mem_map.2 ⟨l, List.mem_singleton_self l, hl.byte⟩, not_init_own he⟩
  rcases hC.writes h1 h2 with hi | ha
  · have hA0 : A = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun x hx => by
      obtain ⟨hwx, hlx, hix⟩ := hev x hx
      exact h3 x hwx hlx (X.ha.wf.co_init w x hi hwx ⟨l, h2, hlx⟩ fun e => by subst e; exact hix hi)
    rw [hA0, hC.init w hi h2]; rfl
  · have ha := (hA w).2 ha
    rw [hcnt w ha]
    have hf : A.filter (X.H.co · w) = A.erase w := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hx, hco⟩; exact ⟨fun e => by subst e; exact X.ha.wf.co_irrefl _ hco, hx⟩
      · rintro ⟨hne, hx⟩
        obtain ⟨hwx, hlx, -⟩ := hev x hx
        refine ⟨hx, ?_⟩
        rcases X.ha.wf.co_total x w hwx h1 ⟨l, hlx, h2⟩ hne with hco | hco
        · exact hco
        · exact absurd hco (h3 x hwx hlx)
    rw [hf, Finset.card_erase_of_mem ha]
    have := Finset.card_pos.2 ⟨w, ha⟩
    congr 1
    omega

/-- **Whoever halts at a counted word lacks an arrival.** -/
theorem Halts.lacks (st : X.Stops κ) {l : Loc} [hl : (sid S).Lone l] {s : Strength Rd} {n : Nat} {v : Val} (h : X.Halts u i j ⟨[l], .read s (.wait (.reached n)) v⟩) (hC : X.H.Counted l) {A : Finset X.E} (hA : ∀ a, a ∈ A ↔ X.H.Arrival l a) : A.card < n := by
  have hf : ([l] : List Loc).map (sid S).byte = [l] := by rw [List.map_cons, hl.byte]; rfl
  have := h.obj st (v0 := .arrived A.card) rfl (l0 := l) (by show l ∈ ([l] : List Loc).map (sid S).byte; rw [hf]; exact List.mem_singleton_self l) fun w l' h1 h2 => by
    have h1 : l' ∈ ([l] : List Loc).map (sid S).byte := h1
    rw [hf, List.mem_singleton] at h1; subst h1; exact counted_last hC h2 hA
  simpa [Op.withVal, Op.answers, Cond.eval] using this


variable {I : Type} {T : Plan I X.E} {w : I} {z : X.E} {m : Nat}

theorem last_of {s : X.E} {S : Finset Nat} (hw : T.Word X.H w z) (hl : T.Last X.H w z s m S) {w' : X.E} {l : Loc} (hz : X.H.In z l) (h : X.LastW w' l) : w' = s := by
  rcases hl.maximal w' h.1 ⟨l, h.2.1, hz⟩ with h1 | h1
  · exact h1
  · exact absurd h1 (h.2.2 s hl.writes ((hl.same l).2 hz))

/-- **Who halts at a ring's word** lacks an arrival of the lap before the one that it would not wait for, or that lap too is full. -/
theorem Halts.parity (st : X.Stops κ) (H : T.Rules X.H) (hw : T.Word X.H w z) (hn : (T.mode w).named = false) {fp : List Loc} {sm : Strength Rd} {v : Val} (h : X.Halts u i j ⟨fp, .read sm (.wait (.parity (m % 2 == 0))) v⟩) (hf : ∀ l, l ∈ fp.map (sid S).byte ↔ X.H.In z l) :
    (∃ m', m = m' + 1 ∧ ¬T.Filled w m') ∨ T.Filled w m := by
  by_contra hcon
  push Not at hcon
  obtain ⟨done, missing⟩ := hcon
  obtain ⟨s, n, S', hl⟩ := hw.last H X.ha
  obtain ⟨l, hz⟩ := hw.byte
  have hle := Nat.le_of_not_lt (mt (hl.complete_iff H hw m).mpr missing)
  have hge : m ≤ n := by
    cases m with
    | zero => omega
    | succ j => exact (hl.complete_iff H hw j).mp (done j rfl)
  have he : n = m := by omega
  have h1 := h.obj st (v0 := (T.mode w).state n S') (Mode.state_obj _ _ _) ((hf l).2 hz) fun w' l' h2 h3 => by
    rw [last_of hw hl ((hf l').1 h2) h3]; exact hl.value
  subst he
  cases hm : T.mode w <;> simp only [hm, Mode.named, Bool.false_eq_true, Bool.true_eq_false, reduceCtorEq] at hn
  rw [hm] at h1
  simp only [Op.withVal, Op.answers, Mode.state, Cond.eval] at h1
  rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;> simp [h2] at h1 <;> omega
/-- **Who halts at a named barrier** lacks an arrival of its phase. -/
theorem Halts.phase (st : X.Stops κ) (H : T.Rules X.H) (hw : T.Word X.H w z) (hn : (T.mode w).named = true) {fp : List Loc} {sm : Strength Rd} {v : Val} {p : Nat} {x : X.E} (ha : T.arr w m p x) (h : X.Halts u i j ⟨fp, .read sm (.wait (.past (X.H.rv x).phase)) v⟩) (hf : ∀ l, l ∈ fp.map (sid S).byte ↔ X.H.In z l) : ¬T.Filled w m := by
  intro done
  obtain ⟨s, n, S', hl⟩ := hw.last H X.ha
  obtain ⟨l, hz⟩ := hw.byte
  have hlt := (hl.complete_iff H hw m).mp done
  have hp := ((H.good X.ha x).arr ha).phase
  have h1 := h.obj st (v0 := (T.mode w).state n S') (Mode.state_obj _ _ _) ((hf l).2 hz) fun w' l' h2 h3 => by
    rw [last_of hw hl ((hf l').1 h2) h3]; exact hl.value
  cases hm : T.mode w <;> simp only [hm, Mode.named, Bool.false_eq_true, Bool.true_eq_false, reduceCtorEq] at hn
  rw [hm] at h1
  simp [Op.withVal, Op.answers, Mode.state, Cond.eval, hp, hlt] at h1

/-- **Who halts at a word of numbers** is not answered by the word's last write, if one write is the last of all its bytes. -/
theorem Halts.number (st : X.Stops κ) {fp' fp : List Loc} {sm : Strength Rd} {c : Cond} {v : Val} (h : X.Halts u i j ⟨fp', .read sm (.wait c) v⟩) (hfp : fp'.map (sid S).byte = fp) (h8 : ∀ l ∈ fp, (X.H.space l).bits = 8) (h0 : fp ≠ []) {w0 : X.E} {n : Nat} (hf : X.H.fp w0 = fp) (hv : X.H.wv w0 = .num n) (hn : n < 256 ^ fp.length)
    (hl : ∀ w l, l ∈ fp → X.LastW w l → w = w0) : c.eval (.num n) ≠ some true := by
  obtain ⟨v', h1, h2⟩ := h.fails
  rw [show (fp'.map (sid S).byte : List Loc) = fp from hfp] at h1
  have last : ∀ l ∈ fp, X.LastW w0 l := fun l hm => by
    obtain ⟨w, hw⟩ := st.last_ l
    rw [← hl w l hm hw]; exact hw
  obtain ⟨l0, hl0⟩ := List.exists_mem_of_ne_nil _ h0
  have hsum : ∀ fp : List Loc, (∀ l ∈ fp, (X.H.space l).bits = 8) → (fp.map fun l => (X.H.space l).bits).sum = 8 * fp.length := fun fp => by
    induction fp with
    | nil => intro _; rfl
    | cons x xs ih => intro hx; rw [List.map_cons, List.sum_cons, hx x (List.mem_cons_self ..), ih fun l hl => hx l (List.mem_cons_of_mem _ hl), List.length_cons]; ring
  rcases h1 with ⟨ho, w, l, ⟨h3, h4⟩, rfl⟩ | ⟨⟨n', rfl, h3⟩, h4⟩
  · rw [hl w l h3 h4, hv] at ho; cases ho
  · rw [hsum fp h8, pow_mul] at h3
    have key : ∀ i < fp.length, n' / 256 ^ i % 256 = n / 256 ^ i % 256 := fun i hi => by
      have hm : fp[i]? = some fp[i] := List.getElem?_eq_getElem hi
      have := (h4 w0 fp[i] ⟨List.getElem_mem hi, last _ (List.getElem_mem hi)⟩).2 i i _ hm (by rw [hf]; exact hm) (by rw [hv, h8 _ (List.getElem_mem hi)]; rfl)
      rw [h8 _ (List.getElem_mem hi)] at this
      have := Option.some.inj this
      rwa [bits8, bits8] at this
    have e : n' = n := le_antisymm (byte_le h3 fun i hi => .inr (key i hi)) (byte_le hn fun i hi => .inr (key i hi).symm)
    rw [e] at h2
    intro hc
    simp only [Op.withVal, Op.answers, hc] at h2
    revert h2; decide
end Run
end Lachesis.MegaMhc
