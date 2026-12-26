import Kernels.MegaMoeEightGpus.CellsA

/-! # The word that says where the column is, is safe -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i i' j j' c o : Nat} {e e' f g : W.E}

theorem line3253 : line 3253 = (none, .ld .weak (.sp .shared) 4 [2562] (.disp 2561 64 0)) := by decide +kernel

theorem colA_meet {c b : Nat} : ∀ c' w m n, (colA k c b).fp ≠ [k.own (.meet c' w m n)] := fun _ _ _ _ h => by have := congrArg List.length h; simp at this

namespace World
/-- **Who is at the column's word**: the first lane of the allocation, which writes 0, and line 3253, which reads it. -/
inductive ColU (W : World k C) (c o : Nat) (e : W.E) : Prop
  | put {t : Thread k} {i j : Nat} (h : W.H.ev e = .own t (t, i) j (.acc (colA k c 0))) (hc : t.1.val = c) (hpc : W.pc t i = 146) (h0 : ln t = 0) (hj : j = if rk t = 1 then 3 else 6)
  | get {t : Thread k} {i j : Nat} {fp : List Loc} {v : Val} (h : W.H.ev e = .own t (t, i) j (.acc ⟨fp, .read .weak .ret v⟩)) (hc : t.1.val = c) (hpc : W.pc t i = 3253) (hf : ∃ c o ls, fp = sm k c o :: ls)

/-- Only the lines 146 and 3253 are at the column's word (`CellsT`, `shut`). -/
def ColLines (W : World k C) : Prop := ∀ {e : W.E} {c o : Nat}, W.H.In e (sm k c o) → ¬W.H.IsInit e → W.H.IsMemOp e → 229760 ≤ o → o < 229764 →
  ∃ (t : Thread k) (i : Nat), i < (W.runs t).length ∧ W.Past t i ∧ W.pc t i ∈ [146, 3253] ∧ ∃ e0 j y, W.H.ev e0 = .own t (t, i) j y ∧ (e0 = e ∨ W.H.issueOf e = some e0)

theorem col_use (TN : ColLines W) (hl : W.H.In e (sm k c o)) (hi : ¬W.H.IsInit e) (hm : W.H.IsMemOp e) (h1 : 229760 ≤ o) (h2 : o < 229764) : ColU W c o e := by
  have hs := hl
  rw [sm_def] at hl
  obtain ⟨t, i, hil, hp, hpc, e0, j0, y, he0, hroot⟩ := TN hs hi hm h1 h2
  have hr := List.getElem?_eq_getElem hil
  have hpc : W.pc t i = 146 ∨ W.pc t i = 3253 := by simpa using hpc
  have hown : ∃ j b, W.H.ev e = .own t (t, i) j (.acc b) ∧ sm k c o ∈ b.fp := by
    rcases mine hl with ⟨v, h⟩ | ⟨t', -, ⟨i', j, y', h, hy⟩ | ⟨i0, b, n, x, h, hb, h0⟩⟩
    · exact absurd ⟨_, _, h⟩ hi
    · have h5 : e0 = e := hroot.resolve_right fun h' => by simp [Exec.issueOf, h] at h'
      subst h5
      have h6 := he0.symm.trans h
      injection h6 with a1 a2 a3 a4
      cases a1; cases a2; subst a3 a4
      cases y with
      | acc b => exact ⟨_, b, he0, by rw [sm_def]; exact hy⟩
      | meet l' x z =>
        exfalso
        obtain ⟨i2, n, rc, e1, e2, e3⟩ := own_pos he0
        cases e1
        obtain ⟨-, h2, -⟩ := meets_at e2 ⟨_, n, e3⟩
        have h3 : k.own _ = l' := List.mem_singleton.1 hy
        rw [h2] at h3; cases h3
      | _ => cases hy
    · exfalso
      have h5 : e0 = i0 := by
        rcases hroot with rfl | hroot
        · rw [h] at he0; cases he0
        · simpa [Exec.issueOf, h] using hroot.symm
      subst h5
      have h6 := he0.symm.trans h0
      injection h6 with a1 a2 a3 a4
      cases a1; cases a2; subst a3 a4
      obtain ⟨t2, n2, u2, q, rc, b0, x', g1, g2, g3, -⟩ := unit_pos h (.inl ⟨_, hb⟩)
      have h7 := he0.symm.trans g3
      injection h7 with a1 a2
      cases a1; cases a2
      obtain ⟨un, h5, h6⟩ := Option.bind_eq_some_iff.1 g2
      have hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1)) := by
        rcases (W.nx g1).next with hv | hf
        · exact hv
        · rw [((W.nx g1).fails rfl hf).1] at h5; simp at h5
      rcases hpc with hpc | hpc
      · rw [no_unit g1 hv (.inl hpc)] at h5; simp at h5
      · obtain ⟨_, _, _, _, -, -, h3, -⟩ := (W.nx g1).rec_ld ((congrArg line hpc).trans line3253) hv
        rw [h3] at h5; simp at h5
  obtain ⟨j, b, he, hin⟩ := hown
  rcases hpc with hpc | hpc
  · have h3 := col_zero he hpc hin
    subst h3
    obtain ⟨o', -, h4⟩ := List.mem_map.1 hin
    have hc := (sm_inj h4).1
    subst hc
    obtain ⟨j', rfl, h5⟩ := alloc_ev he hpc colA_meet
    generalize hx : colA k t.1 0 = x at h5
    cases h5 with
    | col1 v h0 h1 => exact .put he rfl hpc h0 (by rw [h1]; rfl)
    | col0 b h0 h1 => exact .put he rfl hpc h0 (by rw [h1]; rfl)
    | _ => simp [colA] at hx
  · obtain ⟨i2, n, rc, e1, e2, e3⟩ := own_pos he
    cases e1
    obtain ⟨v, ls, u, pk, -, h4, h5, -⟩ := (W.nx e2).rec_ld ((congrArg line hpc).trans line3253) (valid_of_ev he (by simp) e2)
    obtain ⟨st, h6, h7⟩ := Option.bind_eq_some_iff.1 e3
    have h6 := List.mem_of_getElem? h6
    have h7 := List.mem_of_getElem? h7
    rw [h5, List.mem_singleton] at h6; subst h6
    obtain ⟨⟨fp, q⟩, h8, h9⟩ := List.mem_map.1 h7
    cases h9
    obtain ⟨j', -, h10⟩ := mem_elems h4 (List.fst_mem_of_mem_zipIdx h8) hin
    obtain ⟨o', -, -, h11⟩ := W.set.own_inv t h10
    refine .get he (sm_inj h11).1.symm hpc ?_
    cases fp with
    | nil => cases hin
    | cons a fp =>
      obtain ⟨j2, -, h12⟩ := mem_elems h4 (List.fst_mem_of_mem_zipIdx h8) (List.mem_cons_self ..)
      obtain ⟨o2, -, -, h13⟩ := W.set.own_inv t h12
      exact ⟨_, _, fp, by rw [h13]⟩

/-- **The word that says where the column is, is safe**: written once, in the opening, and only read behind it. -/
theorem column_safe (TN : ColLines W) (h1 : 229760 ≤ o) (h2 : o < 229764) : Safe W (sm k c o) := by
  have hho : W.H.home (sm k c o) = (k.κ.val, c) := by
    obtain ⟨_, _, _, _, _, -, -, -, hh, -⟩ := id W.he
    rw [hh, sm_def]; rfl
  have hmo : sm k c o ∈ (colA k c 0).fp := List.mem_map.2 ⟨o - 229760, List.mem_range.2 (by omega), by rw [show 229760 + (o - 229760) = o by omega]⟩
  have ad : ∀ {e : W.E}, ColU W c o e → W.H.address e = some 0 := fun h => by
    cases h with
    | put h => exact adr_mine (l := .byte smem (some (c, none)) 229760) (ls := [sm k c 229761, sm k c 229762, sm k c 229763]) (op := .write .weak (unitCols * 0)) (by rw [h, ← sm_def]; rfl)
    | get h hc hpc hf => obtain ⟨c', o', ls, rfl⟩ := hf; rw [sm_def] at h; exact adr_mine h
  have ord : ∀ {e x : W.E}, ColU W c o e → ColU W c o x → W.H.Writes e → ¬W.H.Writes x → W.H.Cause e x := fun {e x} he hx h3 h4 => by
    have h5 := ad he
    have h6 := ad hx
    cases he with
    | get h => simp [Exec.Writes, Exec.acc?, h, Op.writes, Op.mapR] at h3
    | put a1 a2 a3 a4 =>
      cases hx with
      | put h => exact (h4 (by simp [Exec.Writes, Exec.acc?, h, Op.writes, Op.mapR])).elim
      | get b1 b2 b3 b4 =>
        obtain ⟨q, it, v', c1, c2, c3⟩ := early a1 a3 b1 (by omega) (by rw [a2, b2])
        exact (c3.path (path c2 b1 (.inl c1) (by simp [Exec.tcgen05, c2]) (by simp [Exec.tcgen05, b1]))).cause (fun e => h4 (e ▸ h3)) (proxy_own a1 (by simp)) (proxy_own b1 (by simp)) (h5.trans h6.symm)
  have one : ∀ {e x : W.E}, ColU W c o e → ColU W c o x → W.H.Writes e → W.H.Writes x → e = x := fun {e x} he hx h3 h4 => by
    cases he with
    | get h => simp [Exec.Writes, Exec.acc?, h, Op.writes, Op.mapR] at h3
    | put a1 a2 a3 a4 a5 =>
      cases hx with
      | get h => simp [Exec.Writes, Exec.acc?, h, Op.writes, Op.mapR] at h4
      | put b1 b2 b3 b4 b5 =>
        obtain rfl := lead_is (warp146 (in_runs a1) (past_of a1) a3) (warp146 (in_runs b1) (past_of b1) b3) a4 b4 (by rw [a2, b2]) (by change _ % 2 = _ % 2; rw [a2, b2])
        obtain rfl := once146 (in_runs a1) (in_runs b1) a3 b3
        obtain rfl := a5.trans b5.symm
        exact alloc_once a1 b1 a3 colA_meet colA_meet
  refine .of_data (T := ColU W c o) W.ha (fun hi hm hl => col_use TN hl hi hm h1 h2) ?_ ?_ ?_ ?_ ?_ ?_
  · intro w e _ _ hi hl
    obtain ⟨l', z, hz⟩ := hi
    simp only [Exec.In, Exec.fp, hz, List.mem_singleton] at hl; subst hl
    simp only [Exec.wv, hz, Exec.acc?, W.he.initial_value hz]
    rw [sm_def]
    show Val.obj (((some k.κ.val).bind (k.S.launches[·]?)).elim _ _) = false
    rw [show (some k.κ.val).bind (k.S.launches[·]?) = some k.g from List.getElem?_eq_getElem k.κ.isLt]; rfl
  · intro e he
    cases he with
    | put a1 => simp [Data, Exec.obj, Exec.strong, Exec.acc?, Exec.scope?, a1, Op.mapR, Op.obj, Op.scope?, Op.defined]
    | get a1 => exact Data.read a1
  · intro e he _
    rw [hho]
    cases he with
    | put a1 a2 => unfold Exec.originCta; rw [a1]; dsimp only; rw [cta_own a1, a2]
    | get a1 a2 => unfold Exec.originCta; rw [a1]; dsimp only; rw [cta_own a1, a2]
  · intro e he hw
    cases he with
    | put a1 => exact ⟨unitCols * 0, by simp only [Exec.wv, Exec.acc?, a1, Op.mapR]⟩
    | get h => simp [Exec.Writes, Exec.acc?, h, Op.writes, Op.mapR] at hw
  · intro e x he hx hl hl' hw hne _
    by_cases hw' : W.H.Writes x
    · exact absurd (one he hx hw hw') hne
    · exact .inl (ord he hx hw hw')
  · intro e he hl hr
    cases he with
    | put h => simp [Exec.Reads, Exec.acc?, h, Op.reads, Op.mapR] at hr
    | @get t i j fp v h hc hpc hf =>
      have hw : ¬W.H.Writes e := by simp [Exec.Writes, Exec.acc?, h, Op.writes, Op.mapR]
      obtain ⟨u, i0, j0, z, x1, x2, x3, x4⟩ := col_told h (by omega)
      rw [hc] at x1 x4
      have hzl : W.H.In z (sm k c o) := by
        haveI := lone_own k.S (Th := k.Th) (o := some k.κ.val) (l := .byte smem (some (c, none)) o) (by intro _ _ h; cases h)
        rw [sm_def]; exact (in_own x4).2 (by rw [← sm_def]; exact hmo)
      have hzw : W.H.Writes z := by simp [Exec.Writes, Exec.acc?, x4, Op.writes, Op.mapR]
      have hz := col_use TN hzl (not_init_own x4) (.inr hzw) h1 h2
      exact ⟨z, hz, hzw, hzl, fun h => hw (h ▸ hzw), ord hz (.get h hc hpc hf) hzw hw⟩
end World
end Lachesis.MegaMoeEightGpus
