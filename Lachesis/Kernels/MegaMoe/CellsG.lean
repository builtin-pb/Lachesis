import Kernels.MegaMoe.CellsF
import Kernels.MegaMoe.CellsT
import Kernels.MegaMoe.JobsN1
import Kernels.MegaMoe.OwnShut

/-! # The word that says where the column is, is safe -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t u : Thread k} {i i' j j' c o : Nat} {e e' f g : W.E}

namespace World
/-- Whose word an allocation writes. -/
theorem alloc_whose {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1))) (hp : W.Past t i) (hpc : W.pc t i = 146) {b : Access Loc Empty .thread} (hb : ∃ st ∈ rc.own, Ev.acc b ∈ st) (hw : b.op.writes = true) (hl : sm c o ∈ b.fp) : c = t.1 := by
  obtain ⟨h1, -⟩ := at146 hr hpc
  obtain ⟨st, h2, h3⟩ := hb
  obtain ⟨-, h4⟩ := sm_special W.set (W.nx hr) hv h1 rfl (.inl ⟨st, h2, b, h3, rfl, by simp [hw]⟩) hl
  obtain ⟨v, j, -, -, h5⟩ := h4
  obtain ⟨o', -, -, h6⟩ := W.set.own_inv t h5
  exact (sm_inj h6).1

/-- **Who is at the column's word**: the first lane of the allocation, which writes 0, and line 2735, which reads it. -/
theorem col_use (TN : Totals W N) (hl : W.H.In e (sm c o)) (hi : ¬W.H.IsInit e) (hm : W.H.IsMemOp e) (h1 : 205936 ≤ o) (h2 : o < 205940) : ∃ (t : Thread k) (i j : Nat) (b : Access Loc Empty .thread), W.H.ev e = .own t (t, i) j (.acc b) ∧ t.1.val = c ∧
    (W.pc t i = 146 ∧ ln t = 0 ∧ b.op = .write .weak 0 ∧ j = (if rk t = 1 then 3 else 6) ∨ W.pc t i = 2735 ∧ ∃ v, b.op = .read .weak .ret v) := by
  rcases shut TN (Ls := [146, 2735]) (fun p hp => by
    have h := col_lines hp
    unfold shutL at h
    cases h4 : [146, 2735].any (Nat.beq p) with
    | true => obtain ⟨q, h5, h6⟩ := List.any_eq_true.1 h4; rw [Nat.beq_eq] at h6; exact .inl (h6 ▸ h5)
    | false => rw [h4] at h; exact .inr ⟨clearB 205936 205940, fun _ _ h => h, by unfold shutL; exact h⟩) (by omega) (by decide) hl hi hm h1 h2 with ⟨t, i, hil, hp, hpc, e0, j0, y, he0, hroot⟩ | ⟨i0, b, hev, hw⟩
  swap
  · exact (no_feed TN hev hw hl (by omega)).elim
  have hr := List.getElem?_eq_getElem hil
  have h146 : W.pc t i = 146 ∨ W.pc t i = 2735 := by simpa using hpc
  have hunit : (W.runs t)[i].unit = [] ∨ ¬Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
    by_cases hv : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1))
    · left
      rcases h146 with h | h
      · exact no_unit hr hv (.inl h)
      · obtain ⟨_, _, _, _, -, -, h3, -⟩ := (W.nx hr).rec_ld ((congrArg line h).trans line2735.1) hv
        rw [h3]
    · exact .inr hv
  rcases who hl hi (by intro _ _ _ _ h; rw [sm_def] at h; cases h) with ⟨t', i', j, b, rc, h, hin⟩ | ⟨i0, t', i', u, b, b0, rc, h, hin⟩
  swap
  · exfalso
    obtain ⟨x, h3, -⟩ := h.issue
    have h4 : e0 = i0 := by
      rcases hroot with rfl | hroot
      · rw [h.ev] at he0; cases he0
      · simpa [Exec.issueOf, h.ev] using hroot.symm
    subst h4
    rw [he0] at h3; cases h3
    obtain rfl := Option.some.inj (hr.symm.trans h.rec_)
    obtain ⟨un, h5, -⟩ := h.mem
    rcases hunit with h6 | h6
    · rw [h6] at h5; simp at h5
    · exact h6 h.val
  have h4 : e0 = e := hroot.resolve_right fun h' => by simp [Exec.issueOf, h.ev] at h'
  subst h4
  have h3 := h.ev
  rw [he0] at h3; cases h3
  obtain rfl := Option.some.inj (hr.symm.trans h.rec_)
  refine ⟨t, i, j0, b, he0, ?_⟩
  have hb := h.mem
  rcases h146 with hpc | hpc
  · have hmeet : ∀ c w μ m, b.fp ≠ [.meet c w μ m] := fun c w μ m h => by rw [h] at hin; have := List.mem_singleton.1 hin; rw [sm_def] at this; cases this
    have wr : b.op.writes = true → t.1.val = c ∧ ∃ s, b.op = .write s 0 := fun hw =>
      ⟨(alloc_whose hr h.val hp hpc hb hw hin).symm, col_zero he0 hpc hw hin⟩
    obtain ⟨rest, j', h5, rfl, h6, -⟩ := alloc_ev he0 hpc hmeet
    have hns : ∀ l : Loc, (∀ c o, l ≠ sm c o) → sm c o ∉ [l] := fun l h h' => h _ _ (List.mem_singleton.1 h').symm
    have h1 : ∀ c' c o, Loc.hand c' ≠ sm c o := fun _ _ _ h => by rw [sm_def] at h; cases h
    have h2 : ∀ c' n c o, Loc.alloc c' n ≠ sm c o := fun _ _ _ _ h => by rw [sm_def] at h; cases h
    have h3 : ∀ c' w m c o, Loc.meet c' w full m ≠ sm c o := fun _ _ _ _ _ h => by rw [sm_def] at h; cases h
    have fin : ∀ {fp x}, ln t = 0 → j' + 2 = (if rk t = 1 then 3 else 6) → b = ⟨fp, .write .weak x⟩ → t.1.val = c ∧ (W.pc t i = 146 ∧ ln t = 0 ∧ b.op = .write .weak 0 ∧ j' + 2 = (if rk t = 1 then 3 else 6) ∨ W.pc t i = 2735 ∧ ∃ v, b.op = .read .weak .ret v) := fun h0 hj hb => by
      subst hb
      obtain ⟨h7, s, h8⟩ := wr rfl
      cases h8
      exact ⟨h7, .inl ⟨hpc, h0, rfl, hj⟩⟩
    cases h5 with
    | lane v hn =>
      exfalso
      match j', h6 with
      | 0, h6 => simp at h6; subst h6; exact hns _ (h3 _ _ _) hin
      | q + 1, h6 => simp at h6
    | odd v0 v1 v2 fp h0 hrk hfp =>
      rcases odd_at h6 with ⟨rfl, rfl⟩ | ⟨rfl, hb⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hns _ (h1 _) hin).elim
      · exact fin h0 (by rw [hrk]; rfl) hb
      · exact (hns _ (h1 _) hin).elim
      · exact (hns _ (h3 _ _ _) hin).elim
      · exact (hns _ (h3 _ _ _) hin).elim
    | even b' v0 v2 v3 v4 v5 fp cs m h0 hrk hfp hcs _ hm =>
      rcases even_at hm h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hb⟩ | ⟨rfl, v, rfl⟩ | ⟨-, rfl | ⟨-, rfl, -⟩⟩
      · exact (hns _ (h2 _ _) hin).elim
      · obtain ⟨-, s, h8⟩ := wr rfl; cases h8
      · exact (hns _ (h1 _) hin).elim
      · exact (hns _ (h1 _) hin).elim
      · exact fin h0 (by rw [hrk]; rfl) hb
      · exact (hns _ (h1 _) hin).elim
      · exact (hns _ (h3 _ _ _) hin).elim
      · exact (hns _ (h3 _ _ _) hin).elim
  · obtain ⟨v, ls, u, pk, -, h4, h5, -⟩ := (W.nx hr).rec_ld ((congrArg line hpc).trans line2735.1) h.val
    obtain ⟨st, h6, h7⟩ := hb
    rw [h5, List.mem_singleton] at h6; subst h6
    obtain ⟨⟨fp, q⟩, h8, h9⟩ := List.mem_map.1 h7
    cases h9
    obtain ⟨j', -, h10⟩ := mem_elems h4 (List.fst_mem_of_mem_zipIdx h8) hin
    obtain ⟨o', -, -, h11⟩ := W.set.own_inv t h10
    exact ⟨(sm_inj h11).1.symm, .inr ⟨hpc, _, rfl⟩⟩

/-- The events of one stage of an allocation, but for its warp's meeting, are one. -/
theorem alloc_once {b b' : Access Loc Empty .thread} (h : W.H.ev e = .own t (t, i) j (.acc b)) (h' : W.H.ev e' = .own t (t, i) j (.acc b')) (hpc : W.pc t i = 146) (hb : ∀ c w μ m, b.fp ≠ [.meet c w μ m]) (hb' : ∀ c w μ m, b'.fp ≠ [.meet c w μ m]) : e = e' := by
  obtain ⟨name, hi, hnm⟩ := W.named
  obtain ⟨a, n, g1, g2, g3⟩ := Prog.own_name hnm h
  obtain ⟨a', n', g1', g2', g3'⟩ := Prog.own_name hnm h'
  cases g1; cases g1'
  obtain ⟨_, m, rc, hh, hr, -⟩ := own_pos h
  cases hh
  obtain ⟨hl, hn⟩ := at146 hr hpc
  obtain ⟨_, told, pick, rest, ok, h1, h2⟩ := alloc_rest W.set (W.nx hr) (valid_of_ev h (by simp) hr) hl hn
  have key : ∀ {n : Nat} {b : Access Loc Empty .thread}, (∀ c w μ m, b.fp ≠ [.meet c w μ m]) → (rc.own[j]?).bind (·[n]?) = some (.acc b) → n = 0 := fun {n b} hb hx => by
    rcases meet_stages h1 hx with h3 | ⟨h3, h4⟩
    · exact absurd h3 (hb _ _ _ _)
    · obtain ⟨st, h5, h6⟩ := Option.bind_eq_some_iff.1 h4
      obtain ⟨y, rfl⟩ := h2.one h5
      rcases n with _ | n
      · rfl
      · simp at h6
  have := key hb ((own_of hr).1 g3); have := key hb' ((own_of hr).1 g3')
  subst_vars
  exact hi (g2.trans g2'.symm)

/-- **The word that says where the column is, is safe**: written once, in the opening, and only read behind it. -/
theorem column_safe (TN : Totals W N) (h1 : 205936 ≤ o) (h2 : o < 205940) : Safe W (sm c o) := by
  have hsp := (home_sm W c o)
  let T (e : W.E) : Prop := ∃ (t : Thread k) (i j : Nat) (b : Access Loc Empty .thread), W.H.ev e = .own t (t, i) j (.acc b) ∧ t.1.val = c ∧ (W.pc t i = 146 ∧ ln t = 0 ∧ b.op = .write .weak 0 ∧ j = (if rk t = 1 then 3 else 6) ∨ W.pc t i = 2735 ∧ ∃ v, b.op = .read .weak .ret v)
  have wr : ∀ {e}, T e → W.H.Writes e → ∃ t i j fp, W.H.ev e = .own t (t, i) j (.acc ⟨fp, .write .weak 0⟩) ∧ t.1.val = c ∧ W.pc t i = 146 ∧ ln t = 0 ∧ j = (if rk t = 1 then 3 else 6) := fun ⟨t, i, j, ⟨fp, op⟩, a1, a2, a3⟩ hw => by
    rcases a3 with ⟨a3, a4, rfl, a5⟩ | ⟨-, v, rfl⟩
    · exact ⟨t, i, j, fp, a1, a2, a3, a4, a5⟩
    · simp [Exec.Writes, Exec.acc?, a1, Op.writes, Op.mapR] at hw
  have one : ∀ {e x}, T e → T x → W.H.In e (sm c o) → W.H.In x (sm c o) → W.H.Writes e → W.H.Writes x → e = x := fun {e x} he hx h1 h2 h3 h4 => by
    obtain ⟨t, i, j, fp, a1, a2, a3, a4, a5⟩ := wr he h3
    obtain ⟨u, i', j', fp', b1, b2, b3, b4, b5⟩ := wr hx h4
    obtain rfl := lead_is (warp146 (in_runs a1) (past_of a1) a3) (warp146 (in_runs b1) (past_of b1) b3) a4 b4 (by rw [a2, b2]) (by unfold rk; rw [a2, b2])
    obtain rfl := once146 (in_runs a1) (in_runs b1) (past_of a1) (past_of b1) a3 b3
    obtain rfl := a5.trans b5.symm
    have hm : ∀ {fp : List Loc}, sm c o ∈ fp → ∀ c w μ m, fp ≠ [.meet c w μ m] := fun h c w μ m h' => by rw [h'] at h; have := List.mem_singleton.1 h; rw [sm_def] at this; cases this
    exact alloc_once a1 b1 a3 (hm (by simpa [Exec.In, Exec.fp, a1, Ev.fp] using h1)) (hm (by simpa [Exec.In, Exec.fp, b1, Ev.fp] using h2))
  have ord : ∀ {e x}, T e → T x → W.H.In e (sm c o) → W.H.In x (sm c o) → W.H.Writes e → ¬W.H.Writes x → W.H.Cause e x := fun {e x} he hx h1 h2 h3 h4 => by
    obtain ⟨t, i, j, fp, a1, a2, a3, a4, -⟩ := wr he h3
    obtain ⟨u, i', j', ⟨fp', op⟩, b1, b2, ⟨-, -, rfl, -⟩ | ⟨b3, v, rfl⟩⟩ := hx
    · exact (h4 (by simp [Exec.Writes, Exec.acc?, b1, Op.writes, Op.mapR])).elim
    obtain ⟨q, it, v', c1, c2, c3⟩ := early a1 a3 b1 (by rw [b3]; decide) (by rw [a2, b2])
    refine (c3.path (path c2 b1 (.inl c1) (by simp [Exec.tcgen05, c2]) (by simp [Exec.tcgen05, b1, Exec.acc?, Op.mapR, Op.obj]))).cause (fun e => h4 (e ▸ h3)) (proxy_own a1 (by simp)) (proxy_own b1 (by simp))
  refine .of_data (T := T) W.ha (fun hi hm hl => col_use TN hl hi hm h1 h2) ?_ ?_ ?_ ?_ ?_ ?_
  · intro w e _ _ hi hl
    obtain ⟨l', z, hz⟩ := hi
    simp only [Exec.In, Exec.fp, hz, List.mem_singleton] at hl; subst hl
    rw [sm_def] at hz
    simp only [Exec.wv, hz, W.he.initial_value hz]; rfl
  · rintro e ⟨t, i, j, ⟨fp, op⟩, a1, a2, ⟨a3, a4, rfl, -⟩ | ⟨a3, v, rfl⟩⟩
    · simp [Data, Exec.obj, Exec.strong, Exec.acc?, Exec.scope?, a1, Op.mapR, Op.obj, Op.scope?, Op.defined]
    · exact Data.read a1
  · rintro e ⟨t, i, j, ⟨fp, op⟩, a1, a2, -⟩ -
    rw [hsp.1]; unfold Exec.originCta; rw [a1]; dsimp only; rw [cta_own a1, a2]
  · intro e he hw
    obtain ⟨t, i, j, fp, a1, -⟩ := wr he hw
    exact ⟨0, by simp [Exec.wv, Exec.acc?, a1, Op.mapR]⟩
  · intro e x he hx hl hl' hw hne _
    by_cases hw' : W.H.Writes x
    · exact absurd (one he hx hl hl' hw hw') hne
    · exact .inl (ord he hx hl hl' hw hw')
  · intro e he hl hr
    obtain ⟨t, i, j, ⟨fp, op⟩, a1, a2, a3⟩ := id he
    have hw : ¬W.H.Writes e ∧ W.pc t i = 2735 := by
      rcases a3 with ⟨-, -, rfl, -⟩ | ⟨a3, v, rfl⟩
      · simp [Exec.Reads, Exec.acc?, a1, Op.reads, Op.mapR] at hr
      · exact ⟨by simp [Exec.Writes, Exec.acc?, a1, Op.writes, Op.mapR], a3⟩
    obtain ⟨x, x1, x2, x3, -, -⟩ := col_there a1 (by rw [hw.2]; decide) (by
      rcases a3 with ⟨-, -, rfl, -⟩ | ⟨a3, v, rfl⟩ <;> simp [Exec.tcgen05, a1, Exec.acc?, Op.mapR, Op.obj])
    have x4 : W.H.In x (sm c o) := by have := x3 (o - 205936) (by omega); rwa [a2, show 205936 + (o - 205936) = o by omega] at this
    have hx := col_use TN x4 x1 (.inr x2) h1 h2
    exact ⟨x, hx, x2, x4, fun h => hw.1 (h ▸ x2), ord hx he x4 hl x2 hw.1⟩
end World
end Lachesis.MegaMoe
