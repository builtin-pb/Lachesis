import Kernels.SparseScores.World
import Kernels.SparseScores.CellProt
import Kernels.SparseScores.Barriers
import Kernels.SparseScores.Words
import Kernels.SparseScores.Alloc

/-! # Every admitted execution is right -/

namespace Lachesis.SparseScores.Pf
open Front Exec Exec.Ring Flow

variable {k : KLaunch} {d : KDecoded}

/-- Where an access is. -/
inductive Place : Loc → Prop
  | sm {c p} (hc : c < 148) (hp : p < 203716) : Place (sm c p)
  | cell {c r q} (hc : c < 148) (hr : r < 128) (hq : q < 512) : Place (.cell c r q)
  | heap {i o} : Place (.heap i o)
  | par {n j} : Place (.byte n none j)
  | meet {c w m} : Place (.meet c w full m)
  | bar {c b} : Place (.bar c b)
  | wg {c g} : Place (.wg c g)
  | alloc {c} : Place (.alloc c 1)

namespace Play
variable {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t u v : Thread k} {i i' j j' k' c o m n p g q r : Nat} {x x' : Entry} {e e' a b f i0 i1 : E} {y y' : Ev Loc} {l : Loc}
include W

theorem place (hP : ∀ t, P t = runs t) (hi : ¬H.IsInit e) (hm : H.IsMemOp e) (hl : H.In e l) : Place l := by
  have by_ {c o n : Nat} (hc : c < 148) (hn : o + n ≤ 203716) (h : l ∈ by_ c o n) : Place l := by
    obtain ⟨p, rfl, h1, h2⟩ := mem_by.1 h; exact .sm hc (by omega)
  cases hev : H.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r0 k1 y =>
    obtain ⟨i, _, _, rfl, -, -⟩ := W.he.own_at hev
    have hl' : l ∈ y.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    have hct := W.set.cta t
    cases y with
    | acc b =>
      rcases W.evo hev with ⟨x, r, j, hs, hj, ha⟩ | ⟨-, -, h⟩ | ⟨_, -, -, _, h⟩
      · have ho := W.off hs
        have hln : ln t < 32 := Nat.mod_lt _ (by decide)
        unfold Off at ho
        generalize x.act = a at ha ho
        cases ha
        case come | heard | again | last => rw [List.mem_singleton.1 hl']; exact .meet
        case barA | barW => rw [List.mem_singleton.1 hl']; exact .bar
        case regs => rw [List.mem_singleton.1 hl']; exact .wg
        case free | grant => rw [List.mem_singleton.1 hl']; exact .alloc
        case ld | stv => have := ho (ln t) hln; exact by_ hct (by omega) hl'
        case ptr | ptrPut => exact by_ hct (by unfold ptrAt; omega) hl'
        case init o cnt n hn => have := (show ∀ p ∈ inits, p.1 + 8 ≤ 203712 from by decide) _ ho; simp only at this; exact by_ hct (by omega) hl'
        case test | wait | arrive => unfold Bar at ho; exact by_ hct (by omega) hl'
        case cells | freeCells => obtain ⟨r, hr, q, hq, rfl⟩ := mem_cells.1 hl'; exact .cell hct hr hq
        case put hg => obtain ⟨_, -, -, _, _, rfl⟩ := put_heap hg hl'; exact .heap
      · rcases (h _ hl').kinds with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
        · exact .par
        · exact .heap
      · subst h; rw [List.mem_singleton.1 hl']; exact .meet
    | _ => simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, acc?, hev] at hm
  | unit i0 b =>
    have hl' : l ∈ b.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    rcases W.evu hev with ⟨t, i, x, r, u, j, c1, b0, hw⟩ | ⟨t, _, _, v, h, -, rc, hrc⟩
    · rw [hw.fp] at hl'
      rcases hw.acc.place hl' with ⟨p, rfl⟩ | ⟨r, q, rfl⟩ | ⟨_, _, rfl⟩
      · have ho := W.off hw.seen
        have hct := W.set.cta t
        unfold Off at ho
        have ha := hw.acc
        generalize x.act = a at ha ho
        cases ha
        case tcld hq => unfold rowCells at hq; obtain ⟨_, -, rfl⟩ := List.mem_map.1 hq; have h9 := List.mem_singleton.1 hl'; rw [sm_eq] at h9; cases h9
        case loadS hs => obtain ⟨_, _, h⟩ := (hs _ hl').1; rw [sm_eq] at h; cases h
        case loadW hg => exact by_ hct (by omega) (hg _ hl')
        case loadZ hg _ => exact by_ hct (by omega) (hg _ hl')
        case loadE => obtain ⟨-, ho⟩ := ho; unfold Bar at ho; exact by_ hct (by omega) hl'
        case cpS hs _ => exact by_ hct (by omega) (hs _ hl')
        case cpW => simp only [List.mem_flatMap, List.mem_map] at hl'; obtain ⟨_, -, _, -, h⟩ := hl'; rw [sm_eq] at h; cases h
        case mma sq sk g acc U hU hj =>
          obtain ⟨rs, ds, n, rfl, -, hds, hrs⟩ := hU.parts
          have cell (h : Pf.sm t.1 p ∈ ds) : False := by obtain ⟨_, -, _, -, h⟩ := (hds _).1 h; rw [sm_eq] at h; cases h
          rcases List.mem_append.1 (List.mem_of_getElem? hj) with hj | hj
          · obtain ⟨op, v, -, -, h⟩ := hrs _ hj
            rcases h with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
            · obtain ⟨o, h, h'⟩ := h _ hl'
              obtain ⟨-, rfl⟩ := sm_inj h
              exact .sm hct (by unfold qAt kvAt at h'; omega)
            · exact (cell ((h _).1 hl')).elim
            · rcases h with h | h <;> rw [h] at hl'
              · unfold scaleA at hl'; obtain ⟨_, -, h⟩ := List.mem_map.1 hl'; rw [sm_eq] at h; cases h
              · unfold scaleB at hl'; simp only [List.mem_flatMap, List.mem_map] at hl'; obtain ⟨_, -, _, -, h⟩ := hl'; rw [sm_eq] at h; cases h
          · obtain rfl := List.mem_singleton.1 hj; exact (cell hl').elim
        case commit => unfold Bar at ho; exact by_ hct (by omega) hl'
      · obtain ⟨h1, h2, h3, -⟩ := W.cel_at hP hi hl; exact .cell h1 h2 h3
      · exact .heap
    · rw [hP] at hrc
      have := (List.getElem?_eq_some_iff.1 hrc).1; omega

/-- What updates a barrier has its seat there. -/
theorem updates (h : H.mbUpdate a) : ∃ w, (bars k d runs P ts H).Arr w a := by
  have key {t : Thread k} {x : Entry} {o : Nat} {up : Upd} {i0 : E} (h : Hit k d runs P ts H t x o up a i0) : ∃ w, (bars k d runs P ts H).Arr w a := by
    obtain ⟨w, m, p, hw, hat, rfl, -⟩ := W.seat h
    obtain ⟨m, p, h, -⟩ := W.arr_of hw hat.2.1 h
    exact ⟨w, m, p, h⟩
  cases hev : H.ev a with
  | init l v => simp [Exec.mbUpdate, Exec.upd?, acc?, hev] at h
  | own t r0 k1 y =>
    obtain ⟨i, _, _, rfl, -, -⟩ := W.he.own_at hev
    cases y with
    | acc b =>
      rcases W.evo hev with ⟨x, r, j, hs, hj, ha⟩ | ⟨⟨v, hv⟩, -, -⟩ | ⟨_, -, -, _, h'⟩
      · generalize hx : x.act = a at ha
        cases ha
        case arrive => exact key (.own hs hx hev)
        all_goals simp [Exec.mbUpdate, Exec.upd?, acc?, hev, Op.mapR] at h
      · obtain ⟨fp, op⟩ := b; simp only at hv; subst hv
        simp [Exec.mbUpdate, Exec.upd?, acc?, hev, Op.mapR] at h
      · subst h'; simp [Exec.mbUpdate, Exec.upd?, acc?, hev, Op.mapR] at h
    | _ => simp [Exec.mbUpdate, Exec.upd?, acc?, hev] at h
  | unit i0 b =>
    rcases W.evu hev with ⟨t, i, x, r, u, j, c1, b0, hw⟩ | ⟨t, _, _, v, h1, h2, -⟩
    · have hin : ∃ c p, 203520 ≤ p ∧ p < 203712 ∧ H.In a (sm c p) := by
        have ho := W.off hw.seen
        unfold Off at ho
        have ha := hw.acc
        have hr := hw.read; have hwr := hw.write; have hcp := hw.copy; have hfp := hw.fp
        generalize x.act = aa at ha ho
        obtain ⟨fp, op⟩ := b
        have mbyte {c o : Nat} (ho : Bar o) (hf : fp = mb c o) : ∃ c p, 203520 ≤ p ∧ p < 203712 ∧ H.In a (sm c p) := by
          unfold Bar at ho
          refine ⟨c, o, by omega, by omega, ?_⟩
          simp only [Exec.In, Exec.fp, hev, hf]; exact mem_by.2 ⟨o, rfl, le_rfl, by omega⟩
        have rd {s : Strength Rd} {u : Use .unit} {v : Val} (h' : op = .read s u v) : False := by subst h'; simp [Exec.mbUpdate, Exec.upd?, acc?, hev] at h
        have cp {q : E} (h' : op = .copy q) : False := by subst h'; simp [Exec.mbUpdate, Exec.upd?, acc?, hev] at h
        have wt {s : Strength Wr} {n : Nat} (h' : op = .write s n) : False := by subst h'; simp [Exec.mbUpdate, Exec.upd?, acc?, hev] at h
        cases ha
        case tcld | loadS | cpS => exact (rd (hr _ _ _ rfl)).elim
        case loadW | cpW => obtain ⟨e1, h1, -⟩ := hcp _ rfl; exact (cp h1).elim
        case loadZ => exact (wt (hwr _ _ rfl)).elim
        case loadE => exact mbyte ho.2 hfp
        case commit => exact mbyte ho hfp
        case mma sq sk g acc U hU hj =>
          obtain ⟨rs, ds, n, rfl, -, hds, hrs⟩ := hU.parts
          rcases List.mem_append.1 (List.mem_of_getElem? hj) with hj | hj
          · obtain ⟨op', v, h1, -⟩ := hrs _ hj; exact (rd (hr _ _ _ h1)).elim
          · obtain rfl := List.mem_singleton.1 hj; exact (wt (hwr _ _ rfl)).elim
      obtain ⟨c, p, h1, h2, h3⟩ := hin
      cases W.at_bar ⟨h1, h2⟩ (by rintro ⟨_, _, h⟩; rw [hev] at h; cases h) h3 with
      | init _ _ _ _ he => rw [hev] at he; cases he
      | test _ _ _ _ he => rw [hev] at he; cases he
      | stay _ _ h => obtain ⟨_, _, _, -, -, he⟩ := h; rw [hev] at he; cases he
      | hit _ _ h => exact key h
    · obtain ⟨fp, op⟩ := b; simp only at h2; subst h2
      simp [Exec.mbUpdate, Exec.upd?, acc?, hev] at h

/-- An access of no place at all is one of data. -/
theorem empties (hP : ∀ t, P t = runs t) (hfd : H.Fed') (hi : ¬H.IsInit e) (hm : H.IsMemOp e) (hfp : H.fp e = []) : H.Data e ∧ (H.Writes e → (H.wv e).owed = false) := by
  have nb {c o n : Nat} (hn : 0 < n) (h : by_ c o n = []) : False := by
    have : sm c o ∈ by_ c o n := mem_by.2 ⟨o, rfl, le_rfl, by omega⟩
    rw [h] at this; cases this
  have nc {c : Nat} (h : cells c = []) : False := by
    have : Loc.cell c 0 0 ∈ cells c := mem_cells.2 ⟨0, by decide, 0, by decide, rfl⟩
    rw [h] at this; cases this
  cases hev : H.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r0 k1 y =>
    exfalso
    obtain ⟨i, _, _, rfl, -, -⟩ := W.he.own_at hev
    cases y with
    | acc b =>
      have hf : b.fp = [] := by simpa [Exec.fp, hev, Ev.fp] using hfp
      rcases W.evo hev with ⟨x, r, j, hs, hj, ha⟩ | ⟨-, h, -⟩ | ⟨_, -, -, _, h⟩
      · generalize x.act = a at ha
        cases ha
        case init | test | wait | arrive | ld | stv | ptr | ptrPut => exact nb (by decide) hf
        case cells | freeCells => exact nc hf
        case put hg => simp only at hf; rw [hf] at hg; exact absurd hg.1 (by simp)
        all_goals cases hf
      · exact h hf
      · subst h; cases hf
    | _ => simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, acc?, hev] at hm
  | unit i0 b =>
    have hf : b.fp = [] := by simpa [Exec.fp, hev] using hfp
    rcases W.evu hev with ⟨t, i, x, r, u, j, c1, b0, hw⟩ | ⟨t, _, _, v, h, -, rc, hrc⟩
    · have ha := hw.acc
      have hr := hw.read; have hwr := hw.write; have hcp := hw.copy; have hfe := hw.fp
      have hd := hw.seen.is
      unfold Is at hd
      generalize x.act = aa at ha hd
      obtain ⟨fp, op⟩ := b
      simp only at hf; subst hf
      have rd {o : AsyncOperand} {v : Val} (h' : op = .read .weak (.feed o) v) : H.Data e ∧ (H.Writes e → (H.wv e).owed = false) := by
        subst h'; exact ⟨.unit_read hev, by simp [Exec.Writes, acc?, hev, Op.writes]⟩
      have wt {n : Nat} (h' : op = .write .weak n) : H.Data e ∧ (H.Writes e → (H.wv e).owed = false) := by
        subst h'; exact ⟨.unit_write hev, fun _ => by simp [Exec.wv, acc?, hev, Val.owed]⟩
      have cp {q : E} {b1 : Access Loc E .unit} {v : Val} (h' : op = .copy q) (hq : H.ev q = .unit i0 b1) (hb : b1.op = .read .weak (.feed .src) v) : H.Data e ∧ (H.Writes e → (H.wv e).owed = false) := by
        subst h'
        obtain ⟨fp1, op1⟩ := b1
        simp only at hb; subst hb
        obtain ⟨n, hn⟩ := hfd.value W.ha (r := q) (by simp [Exec.Reads, acc?, hq, Op.reads]) (by simp [Exec.obj, acc?, hq, Op.obj])
        have : H.wv e = H.rv q := by simp [Exec.wv, hev, acc?]
        exact ⟨.copy hev, fun _ => by rw [this, hn]; rfl⟩
      cases ha
      case tcld | loadS | cpS => exact rd (hr _ _ _ rfl)
      case loadW =>
        obtain ⟨e1, h1, b1, b2, h2, h3, h4, h5⟩ := hcp _ rfl
        cases hd; simp at h2; subst h2; exact cp h1 h3 (h5 _ _ _ rfl)
      case loadZ => exact wt (hwr _ _ rfl)
      case cpW o col hw4 =>
        obtain ⟨e1, h1, b1, b2, h2, h3, h4, h5⟩ := hcp _ rfl
        cases hd with
        | cp hl hu =>
          obtain ⟨v, s, g1, -⟩ := hu _ hw4
          rw [g1] at h2; simp [cpUnit] at h2; subst h2; exact cp h1 h3 (h5 _ _ _ rfl)
      case loadE | commit => exact (nb (by decide) hfe.symm).elim
      case mma sq sk g acc U hU hj =>
        obtain ⟨rs, ds, n, rfl, -, hds, hrs⟩ := hU.parts
        rcases List.mem_append.1 (List.mem_of_getElem? hj) with hj | hj
        · obtain ⟨op', v, h1, -, h2⟩ := hrs _ hj
          exact rd (hr _ _ _ h1)
        · obtain rfl := List.mem_singleton.1 hj; exact wt (hwr _ _ rfl)
    · rw [hP] at hrc
      have := (List.getElem?_eq_some_iff.1 hrc).1; omega

/-- **Every admitted execution is right**: its reads are fed, nothing goes wrong, and it leaves no fault when it is over. -/
theorem right (hX : (k.prog d).Executes runs H) (hr : (k.prog d).Runs runs) (hP : ∀ t, P t = runs t) (hL : (k.prog d).Complete runs → Done k d runs F' z) : H.Fed' ∧ ¬H.Wrong ∧ ((k.prog d).Complete runs → ¬H.Faulty) := by
  have cells {e l} (hi : ¬H.IsInit e) (hm : H.IsMemOp e) (hl : H.In e l) : H.Protected' l ((k.prog d).Complete runs) := by
    cases W.place hP hi hm hl with
    | @sm c p hc hp =>
      by_cases h1 : p < 203520
      · exact W.protect_shared hX hc h1
      by_cases h2 : p < 203712
      · exact W.protect_mb ⟨by omega, h2⟩ hi hl
      · exact W.protect_ptr ⟨by unfold ptrAt; omega, by unfold ptrAt; omega⟩
    | cell hc hr' hq => exact W.protect_cell hX hP hc hr' hq
    | heap => exact W.protect_host hX (.inl ⟨_, _, rfl⟩)
    | par => exact W.protect_host hX (.inr ⟨_, _, rfl⟩)
    | meet => exact W.protect_meet _ _ _
    | bar => exact W.protect_bar hi hl
    | wg => exact W.protect_wg hX hL
    | alloc => exact W.protect_alloc hX hL
  have hnc := noCancel W.set
  have checked := hX.checked' W.ha (k.init_owed d) (hX.noCancelIn hnc hr.1) (fun hfd _ hi hm hfp => W.empties hP hfd hi hm hfp) cells
  obtain ⟨hR, hF, hI, hC⟩ := checked
  have ok : ¬H.Wrong := by
    rintro (h | ⟨r, h⟩ | h | h | h | h)
    · exact hR h
    · exact hF.no_leftover W.ha r h
    · exact W.rules.no_window W.ha (fun a h => W.updates h) h
    · exact hI h
    · exact hX.noRetryCancel hnc hr.1 h
    · obtain ⟨t, r, hm, h⟩ := hX.failed_iff.1 h
      exact Bool.noConfusion (((W.L t).path.passes r (by rw [hP]; exact hm)).symm.trans (StepOut.fails_iff.2 h))
  exact ⟨hF, ok, fun hdone h => h.elim ok fun h => h.elim (hC hdone).1 (hC hdone).2⟩
end Play
end Lachesis.SparseScores.Pf
