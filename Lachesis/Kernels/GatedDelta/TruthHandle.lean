import Kernels.GatedDelta.TruthHeld

/-! # Only the allocation writes the handle -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

def aimR (p : Nat) (a : Src Nat) (P : Int × Int → Bool) : Bool :=
  (match a with | .disp _ 32 _ => true | _ => false) && (srcR p a).any fun I => decide (0 ≤ I.1) && decide (I.2 < 4294967296) && P I
def offR (n : Nat) (I : Int × Int) : Bool := decide (I.2 + n ≤ 1584) || decide (1588 ≤ I.1)

noncomputable def lineDry (p : Nat) : Bool :=
  let i := (line p).2
  arid i || (okWin i && ((aims i).all fun x => aimR p x.1 (offR x.2)) &&
    match i with
    | .cpBulk (.sp .shared) _ a _ _ _ _ _ => aimR p a fun I => decide (1664 ≤ I.1)
    | .stmatrix _ _ a _ => aimR p a (offR 16)
    | _ => true)

theorem lines_dry : (List.range Site.length).all (fun p => lineDry p || Nat.beq p 2145) = true := by decide +kernel

theorem mat_offer {e : Env Nat Loc} {s z : State} {u : Told} {v : Pick} {w : Nat} {tr : Bool} {a : Src Nat} {xs : List (Src Nat)} {r : Rec} {l o ins}
    (hs : Instr.step e s u v (.stmatrix w tr a xs) = some (r, z)) (hm : MeetR r l o ins) : s.val e a = some o.arg := by
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
  obtain ⟨_, -, _, -, x, hx, hs⟩ := hs
  have key := meetStep_own (P := fun e => ∀ l o ins, e = .meet l o ins → o.arg = x) hs (fun e he l o ins h => ?_) (fun e he l o ins h => ?_) (fun _ _ _ h => by cases h)
  · obtain ⟨p, q, h⟩ := hm
    obtain ⟨st, h1, h2⟩ := bind_getElem_mem h
    rw [hx, key _ (List.mem_flatten.2 ⟨st, List.mem_of_getElem? h1, List.mem_of_getElem? h2⟩) _ _ _ rfl]
  · simp [syncEvs, meetEv] at he
    rcases he with rfl | rfl | rfl <;> cases h
    rfl
  · exfalso; subst h
    split at he
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at he
      obtain ⟨_, -, h⟩ := List.mem_map.1 he; cases h
    · simp at he

namespace History
variable {H : History k d} {t : Thread k} {n i : Nat} {r : Rec}

/-- The address that an operand names. -/
theorem aim_at (hr : (H.runs t)[i]? = some r) (past : H.Past t i) {a : Src Nat} (ha : a ∈ (line (H.st t i).pc).2.srcs) {P} (h : aimR (H.st t i).pc a P = true) {v}
    (hv : (H.st t i).val (env k d t) a = some v) : ∃ I : Int × Int, I.1 ≤ v ∧ v ≤ I.2 ∧ P I = true := by
  have T := H.st_tape t
  have hn := (List.getElem?_eq_some_iff.1 hr).1
  have hlt := T.lt H.setup hr
  unfold aimR at h
  rw [Bool.and_eq_true] at h
  obtain ⟨I, h1, h2⟩ := (Option.any_eq_true _ _).1 h.2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  obtain ⟨z, c, h3, h4, h5⟩ := src_fit hn.le le_rfl hlt (spans hn.le past le_rfl hlt) (List.mem_append_right _ ha) hv h1
  have hb : v < 4294967296 := by
    have h := h.1
    split at h
    · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.1 hv
      simp only [ofInt]
      have := Int.emod_lt_of_pos (u + ‹Int›) (show (0 : Int) < 2 ^ 32 by decide)
      have := Int.emod_nonneg (u + ‹Int›) (show (2 : Int) ^ 32 ≠ 0 by decide)
      omega
    · cases h
  exact ⟨I, by omega, by omega, h2.2⟩

theorem clear_at (hr : (H.runs t)[i]? = some r) (past : H.Past t i) {a : Src Nat} (ha : a ∈ (line (H.st t i).pc).2.srcs) {n} (h : aimR (H.st t i).pc a (offR n) = true) {v}
    (hv : (H.st t i).val (env k d t) a = some v) : Clear v n := by
  obtain ⟨I, h1, h2, h3⟩ := aim_at hr past ha h hv
  simp only [offR, Bool.or_eq_true, decide_eq_true_eq] at h3
  unfold Clear; omega

theorem aims_srcs {i : Instr Nat} : ∀ x ∈ aims i, x.1 ∈ i.srcs := by
  intro x hx
  cases i <;> simp only [aims, List.mem_singleton, List.not_mem_nil] at hx
  case cpBulk sz mb _ _ =>
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    simp only [Option.mem_toList, Option.mem_def] at ha
    subst ha
    cases sz <;> simp [Instr.srcs]
  all_goals subst hx; simp [Instr.srcs]

def isMat : Instr Nat → Bool
  | .stmatrix .. => true
  | _ => false

theorem line_dry (hr : (H.runs t)[i]? = some r) (hp : (H.st t i).pc ≠ 2145) : lineDry (H.st t i).pc = true := by
  have h := List.all_eq_true.1 lines_dry _ (List.mem_range.2 ((H.st_tape t).lt H.setup hr))
  rw [Bool.or_eq_true, Nat.beq_eq] at h
  exact h.resolve_right hp

/-- A step of the line, or nothing. -/
theorem steps (hr : (H.runs t)[i]? = some r) (hn : r ≠ ⟨[], []⟩) (hf : r ≠ ⟨[[.fail]], []⟩) :
    ∃ u v, Instr.step (env k d t) (H.st t i) u v (line (H.st t i).pc).2 = some (r, H.st t (i + 1)) := by
  have T := H.st_tape t
  have hc := T.fetch H.setup hr
  have hs := srcs_some (fun x => T.some_ H.setup hr (x := x)) (e := env k d t)
  rcases T.next hr with hv | h
  · have hv : ∃ u v, step (env k d t) (H.st t i) u v (line (H.st t i).pc).1 (line (H.st t i).pc).2 = some (r, H.st t (i + 1)) := by
      unfold Valid at hv; rw [hc] at hv; exact hv
    rcases post_of_step hv with ⟨-, a, b, h⟩ | ⟨-, h, -⟩
    · exact ⟨a, b, h⟩
    · exact (hn h).elim
  · exact (hf (h.of_set hc hs).1).elim

theorem dry_rec (hr : (H.runs t)[i]? = some r) (past : H.Past t i) (hp : (H.st t i).pc ≠ 2145) (hm : isMat (line (H.st t i).pc).2 = false) : Dry r := by
  by_cases h1 : r = ⟨[], []⟩
  · rw [h1]; exact .nil
  by_cases h2 : r = ⟨[[.fail]], []⟩
  · rw [h2]; exact ⟨fun st hst b hb => by simp at hst; subst hst; simp at hb, by simp⟩
  obtain ⟨u, v, hs⟩ := steps hr h1 h2
  have hf := (line_is ((H.st_tape t).lt H.setup hr)).fits
  have h := line_dry hr hp
  have clear := fun {a} ha {n} h {v} hv => clear_at (a := a) (n := n) (v := v) hr past ha h hv
  have from_ := fun {a} ha {P} h {v} hv => aim_at (a := a) (P := P) (v := v) hr past ha h hv
  unfold lineDry at h
  generalize (line (H.st t i).pc).2 = a at *
  cases ha : arid a with
  | true => exact arid_dry H.setup hf ha hs
  | false =>
    simp only [ha, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine wet_dry H.setup hf ha h1 (fun x hx v hv => clear (aims_srcs x hx) (h2 x hx) hv) (fun sw dst src sz mb cm g e v hv => ?_) (fun w tr b xs e => ?_) hs
    · subst e
      obtain ⟨I, h4, -, h5⟩ := from_ (by cases sz <;> simp [Instr.srcs]) h3 hv
      rw [decide_eq_true_eq] at h5
      omega
    · subst e; cases hm

/-- **Who writes a byte of a handle**: the allocation's line, with all of its thread's lines before it performed. -/
theorem held_writer {w : H.E} {l : Loc} (hw : H.X.Writes w) (hi : ¬H.X.IsInit w) (hl : H.X.In w l) (hh : Held l) :
    ∃ (t : Thread k) (i : Nat) (r : Rec), (H.runs t)[i]? = some r ∧ H.Past t i ∧ (H.st t i).pc = 2145 ∧
      ((∃ (m j : Nat) (b : Access Loc Empty .thread), H.X.ev w = .own t (t, i) m (.acc b) ∧ (r.own[m]?).bind (·[j]?) = some (Ev.acc b) ∧ l ∈ b.fp ∧ b.op.writes) ∨
        ∃ us ∈ r.unit, ∃ b ∈ us, l ∈ b.fp ∧ b.op.writes) := by
  obtain ⟨name, inj, cov, hn, hrest⟩ := id H.graph
  unfold Exec.Writes Exec.acc? at hw
  unfold Exec.In Exec.fp at hl
  cases he : H.X.ev w with
  | init l' v => exact (hi ⟨l', v, he⟩).elim
  | own t q m x =>
    rw [he] at hw hl
    obtain ⟨i, j, rfl, -, hx⟩ := Prog.own_name hn he
    obtain ⟨r, hr, hx⟩ := Option.bind_eq_some_iff.1 hx
    cases x with
    | acc b =>
      have hw : b.op.writes := by simpa [writes_mapR] using hw
      have hl : l ∈ b.fp := by simpa [Ev.fp] using hl
      obtain ⟨st, hst, hj⟩ := bind_getElem_mem hx
      have past := H.past_of he
      by_cases hp : (H.st t i).pc = 2145
      · exact ⟨t, i, r, hr, past, hp, .inl ⟨m, j, b, rfl, hx, hl, hw⟩⟩
      exfalso
      cases hm : isMat (line (H.st t i).pc).2 with
      | false => exact (dry_rec hr past hp hm).1 st (List.mem_of_getElem? hst) b (List.mem_of_getElem? hj) hw l hl hh
      | true =>
        have hf := (line_is ((H.st_tape t).lt H.setup hr)).fits
        have h := line_dry hr hp
        obtain ⟨u, v, hs⟩ := steps hr (by rintro rfl; simp at hst) (by rintro rfl; rcases m with _ | m <;> simp at hst; subst hst; rcases j with _ | j <;> simp at hj)
        have hla : ∃ tr a xs, (line (H.st t i).pc).2 = .stmatrix 2 tr a xs ∧ aimR (H.st t i).pc a (offR 16) = true := by
          unfold lineDry at h
          generalize (line (H.st t i).pc).2 = a at *
          cases a <;> simp only [isMat, Bool.false_eq_true] at hm
          simp only [arid, okWin, Bool.false_or, Bool.and_eq_true] at h
          obtain rfl := Nat.eq_of_beq_eq_true h.1.1
          exact ⟨_, _, _, rfl, h.2⟩
        obtain ⟨tr, a, xs, hla, haim⟩ := hla
        rw [hla] at hs
        obtain ⟨m2, ⟨q, o, ho, bad⟩, ok, ⟨l', o', h0⟩, sem, x, hwt⟩ := mat_dry H.setup hs hx hw hl hh
        obtain ⟨e, hwe⟩ := H.earlier he (.inr ⟨rfl, show 1 < m by omega⟩) (by rw [own_at hr]; exact hwt)
        obtain ⟨u', j', s', l'', ins', e1, e2, e3, e4, e5, e6⟩ := H.heard hr ⟨0, 0, h0⟩ ho
        obtain ⟨j'', s'', g1, ⟨o'', ins'', g2⟩, g3, g4, -⟩ := H.mate hwe e1 e2
        obtain rfl := H.once e4 g1 e5 g2 (e6.trans g3.symm)
        have h5 := H.offer e4 e5
        have hsite : o.site = (H.st t i).pc := by
          have := List.all_eq_true.1 ok q (List.mem_finRange _)
          rw [ho] at this; simpa using this
        have hpc : (H.st u' j').pc = (H.st t i).pc := h5.2.1.symm.trans hsite
        obtain ⟨p1, q1, e5'⟩ := id e5
        obtain ⟨u2, v2, hs2⟩ := steps e4 (by rintro rfl; simp at e5') (by rintro rfl; rcases p1 with _ | p1 <;> rcases q1 with _ | q1 <;> simp at e5')
        rw [hpc, hla] at hs2
        have h6 := mat_offer hs2 e5
        exact bad (clear_at (a := a) e4 g4 (by rw [hpc, hla]; simp [Instr.srcs]) (by rw [hpc]; exact haim) h6)
    | _ => simp at hw
  | unit s c =>
    rw [he] at hw hl
    obtain ⟨t, i, u, j, r, b, hne, hr, hb, hs, hc⟩ := Prog.unit_name hn he
    have hfp : c.fp = b.fp := congrArg Access.fp hc
    have hwr : b.op.writes := by
      have := congrArg (fun a : Access Loc _ .unit => a.op.writes) hc
      simp only [writes_mapR] at this
      rw [← this]; exact hw
    have hl : l ∈ b.fp := by rw [← hfp]; simpa using hl
    obtain ⟨us, hus, hj⟩ := bind_getElem_mem hb
    obtain ⟨x, hx⟩ : ∃ x, H.X.ev s = .own t (t, i) 0 x := by
      have h := hn s
      rw [hs] at h
      cases hv : H.X.ev s <;> rw [hv] at h <;> simp only [Prog.evAt, Event.mapE] at h
      · simp [Option.map_eq_some_iff] at h
      · obtain ⟨x, -, h⟩ := Option.map_eq_some_iff.1 h
        cases h; exact ⟨_, rfl⟩
      · simp [Option.map_eq_some_iff] at h
    have past := H.past_of hx
    refine ⟨t, i, r, hr, past, ?_, .inr ⟨us, List.mem_of_getElem? hus, b, List.mem_of_getElem? hj, hl, hwr⟩⟩
    by_contra hp
    cases hm : isMat (line (H.st t i).pc).2 with
    | false => exact (dry_rec hr past hp hm).2 us (List.mem_of_getElem? hus) b (List.mem_of_getElem? hj) hwr l hl hh
    | true =>
      obtain ⟨u, v, h⟩ := steps hr (by rintro rfl; simp at hus) (by rintro rfl; simp at hus)
      generalize (line (H.st t i).pc).2 = a at *
      cases a <;> simp only [isMat, Bool.false_eq_true] at hm
      simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, -, _, -, _, -, h⟩ := h
      rw [meetStep_unit h] at hus
      simp at hus

end History
end Lachesis.GatedDelta
