import Kernels.MoeGemmSecond.Meets

/-! # The rules for the meetings that store, load and allocate -/

namespace Lachesis.MoeGemmSecond
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

section
variable {n pc m cl : Nat} {b b' : Regs} {F F' : List Entry}

theorem leads (h : Setup k d) : (env k d t).leads = decide (ln t = 0) := by
  unfold Env.leads
  rw [h.lanes t, show (List.finRange 32).find? (fun k => full.testBit k.val) = some 0 by decide, Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Option.some.injEq]
  constructor
  · intro e; exact (congrArg Fin.val e).symm
  · intro e; exact Fin.ext e.symm

theorem weight_one (h : Setup k d) : weight (env k d t) = 1 := by unfold weight; rw [h.peers t]; split <;> rfl

theorem Go.bar (h : Setup k d) {ph q mm p : Nat} {x y : Src Reg} {eight : Bool} (hp : Nat.blt pc 1750 = true) (hc : line pc = (none, .bar x y .sync)) (hm : mm = m) (e : p = pc) (hx : opd (win t) b x = some (barId eight).val) (hy : opd (win t) b y = some (barCount eight))
    (cont : Go k d t n (pc + 1) (m + 1) cl b F) : Go k d t (n + 1) pc m cl b (⟨ph, q, mm, .bar p eight⟩ :: F) := by
  subst e
  have hid (s : State) (hs : At s p m cl b) : s.barId (env k d t) x = some (barId eight) := by simp only [TState.barId, hs.kn.opd (h.text t) hx]; cases eight <;> rfl
  have hk : (env k d t).barCount (barCount eight % 2 ^ 32) true = some (barSize eight) := by
    cases eight
    · change some (32 * ((k.nthreads + 31) / 32)) = some 256
      rw [h.nthreads]
    · rfl
  have key (s : State) (hs : At s p m cl b) (told : Told) (pick : Pick) : Instr.step (env k d t) s told pick (.bar x y .sync) =
      meetStep (env k d t) s (.bar x y .sync) (barId eight).val false told pick [[.acc ⟨[.bar t.1 (barId eight)], .rmw (.strong (.relaxed, .release) .cta) (.bar (barCount eight, none) 0 (barSize eight) 1) none (told.own 2)⟩], [.acc ⟨[.bar t.1 (barId eight)], .read (.strong .acquire .cta) (.wait (.past (told.own 2).phase)) (told.own 3)⟩]] (some s) (ArgOk (barId eight).val told.ins) := by
    change ((s.barId (env k d t) x).bind fun id => (s.val (env k d t) y).bind fun kk => ((env k d t).barCount (kk % 2 ^ 32) true).bind fun c => _) = _
    rw [hid s hs, Option.bind_some, hs.kn.opd (h.text t) hy, Option.bind_some, hk, Option.bind_some]
    simp only [barEvs, weight_one h]; cases eight <;> rfl
  refine .meet h hp hc hm rfl (mk := .imm full) rfl rfl (by simp) fun s hs => ⟨⟨.all, .all, _, _, _, _, _, key s hs _ _⟩, fun told pick r z hr => ?_⟩
  rw [key s hs] at hr
  refine ⟨_, _, _, _, _, hr, by simp [Act.off], rfl, fun hf => ?_, fun _ => ⟨.bar, _, rfl, _, _, _, hs.meet, cont⟩⟩
  exact all_of fun q o hq => by
    simpa using (hf q o hq).2 (barId eight).val (by simp [Act.off])

theorem two (h : Setup k d) {o : Nat} (ho : o + 2 ≤ smBytes) (ha : o % 2 = 0) : (env k d t).bytes (.sp .shared) 2 2 (adr t.1 o) = some (by_ t.1 o 2) := by
  rw [by_]; exact h.bytesOwn t ho (by decide) ha (by decide)

/-- A matrix store of four registers, two halves each. -/
theorem Go.stmat (h : Setup k d) {ph q mm p r0 r1 r2 r3 v0 v1 v2 v3 : Nat} {a : Src Reg} {f g : Nat → Nat} (hp : Nat.blt pc 1750 = true) (hc : line pc = (none, .stmatrix 2 true a [.reg r0, .reg r1, .reg r2, .reg r3])) (hm : mm = m) (e : p = pc)
    (ha : opd (win t) b a = some (adr t.1 (f (ln t)))) (h0 : b.lookup r0 = some v0) (h1 : b.lookup r1 = some v1) (h2 : b.lookup r2 = some v2) (h3 : b.lookup r3 = some v3)
    (hf' : ∀ q < 32, f q + 16 ≤ smBytes ∧ f q % 16 = 0) (hg : g = f)
    (cont : Go k d t n (pc + 1) (m + 1) cl b F) : Go k d t (n + 1) pc m cl b (⟨ph, q, mm, .stmat p g⟩ :: F) := by
  subst e hg
  have hx (s : State) (hs : At s p m cl b) : [Src.reg r0, .reg r1, .reg r2, .reg r3].mapM (s.val (env k d t)) = some [v0, v1, v2, v3] :=
    hs.kn.opds (h.text t) (by simp only [vals, opd, h0, h1, h2, h3])
  let ws := [v0, v1, v2, v3].flatMap fun w => (List.range (4 / 2)).map fun h => bits w (8 * 2 * h) (8 * 2)
  have hw : ws.length = 8 := rfl
  have key (s : State) (hs : At s p m cl b) (told : Told) (pick : Pick) : Instr.step (env k d t) s told pick (.stmatrix 2 true a [.reg r0, .reg r1, .reg r2, .reg r3]) =
      meetStep (env k d t) s (.stmatrix 2 true a [.reg r0, .reg r1, .reg r2, .reg r3]) (adr t.1 (g (ln t))) false told pick
        (match (env k d t).matrixCells 2 true 4 told.ins with | some ls => [(ls.zip ws).map fun (fp, v) => .acc ⟨fp, .write .weak v⟩] | none => [])
        (match (env k d t).matrixCells 2 true 4 told.ins with | some _ => some s | none => none) ((env k d t).matrixOk 4 told.ins) := by
    have g4 : (guard ([Src.reg r0, .reg r1, .reg r2, .reg r3].length ∈ [1, 2, 4]) : Option Unit) = some () := rfl
    simp only [Instr.step, g4, hx s hs, hs.kn.opd (h.text t) ha, Option.bind_eq_bind, Option.bind_some]
    cases (env k d t).matrixCells 2 true 4 told.ins <;> rfl
  refine .meet h hp hc hm rfl (mk := .imm full) rfl rfl (by simp) fun s hs => ⟨⟨.all, .all, _, _, _, _, _, key s hs _ _⟩, fun told pick r z hr => ?_⟩
  rw [key s hs] at hr
  refine ⟨_, _, _, _, _, hr, by simp [Act.off], rfl, fun hf => ?_, fun ho => ?_⟩
  · unfold Env.matrixOk
    rw [List.all_eq_true]
    intro q _
    cases hq : told.ins q with
    | none => simp
    | some o =>
      rw [Option.all_some, (hf q o hq).2 _ rfl]
      obtain ⟨h5, h6⟩ := hf' q q.isLt
      rw [h.bytesOwn t h5 (by decide) h6 (by decide)]; simp
  have hcells : (env k d t).matrixCells 2 true 4 told.ins = some (stFps t.1 (ln t) g) := by
    unfold Env.matrixCells stFps
    rw [show (List.range (4 / 2)) = List.range 2 from rfl]
    have inner (u : Nat) (hu : u < 4) : ((List.range 2).mapM fun h => let (q, off) := matrixCoord (env k d t).lane 2 true u h
        if hq : q < 32 then (told.ins ⟨q, hq⟩).bind fun o => (env k d t).bytes (.sp .shared) 2 2 (o.arg + off) else none) =
        some ((List.range 2).map fun h => by_ t.1 (g (8 * u + 2 * (ln t % 4) + h) + 2 * (ln t / 4)) 2) := by
      refine mapM_all fun h' hh => ?_
      rw [List.mem_range] at hh
      have hl : ln t < 32 := Nat.mod_lt _ (by decide)
      have e1 : matrixCoord (env k d t).lane 2 true u h' = (8 * u + 2 * (ln t % 4) + h', 2 * (ln t / 4)) := by
        have : h' / 2 = 0 ∧ h' % 2 = h' := by omega
        simp only [matrixCoord, this.1, this.2, show (env k d t).lane.val = ln t from rfl]
        simp; omega
      have hq : 8 * u + 2 * (ln t % 4) + h' < 32 := by omega
      simp only [e1, hq, ↓reduceDIte]
      obtain ⟨o', ho', -, harg⟩ := ho ⟨_, hq⟩
      rw [ho', Option.bind_some, harg _ rfl, adr_add]
      obtain ⟨h5, h6⟩ := hf' _ hq
      exact two h (by simp only; omega) (by simp only; omega)
    rw [show List.range 4 = [0, 1, 2, 3] from rfl]
    simp only [List.flatMapM_cons, List.flatMapM_nil, inner 0 (by decide), inner 1 (by decide), inner 2 (by decide), inner 3 (by decide), Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.flatMap_cons, List.flatMap_nil]
  rw [hcells]
  exact ⟨.stmat hw, _, rfl, _, _, _, hs.meet, cont⟩

theorem Go.ptr (h : Setup k d) {ph q mm x : Nat} {a : Src Reg} (hp : Nat.blt pc 1750 = true) (hc : line pc = (none, .ld .weak (.sp .shared) 4 [x] a)) (hm : mm = m) (ha : opd (win t) b a = some (adr t.1 ptrAt))
    (dead : ∀ v, v % 2 ^ 32 ≠ 0 → Flow.Go (env k d t) (fun _ _ => True) (script k d t) (Rest cl) n (pc + 1) m ((x, v) :: b) none)
    (cont : ∀ v, v % 2 ^ 32 = 0 → Go k d t n (pc + 1) m cl ((x, v) :: b) F) : Go k d t (n + 1) pc m cl b (⟨ph, q, mm, .ptr⟩ :: F) := by
  subst hm
  have he := four h t (show ptrAt + 4 ≤ smBytes by decide) (show ptrAt % 4 = 0 by decide)
  refine .step (h.text t) hp hc (fun s hs => let ⟨_, _, hv⟩ := can_ld h hs hp hc ha he; let ⟨c, p, h⟩ := took (hs.fetch (h.text t) hp hc) rfl hv; ⟨c, p, _, _, h⟩) fun s r z hs ht _ => ?_
  obtain ⟨l, u, v, rfl, hf, hrd, rfl⟩ := valid_ld (hs.fetch (h.text t) hp hc) (valid_of (hs.fetch (h.text t) hp hc) ht.choose_spec.choose_spec)
  rw [TState.num_of_val (hs.kn.opd (h.text t) ha), he] at hf
  cases hf
  have hz := (hs.set x v).next
  rw [show ((s.set x v).adv).meets = mm from hs.mt]
  by_cases ho : Right t.1 (wp t) mm .ptr ⟨[[.acc ⟨by_ t.1 ptrAt 4, .read .weak .ret u⟩]], []⟩
  · by_cases hv : v % 2 ^ 32 = 0
    · exact .inl ⟨some ⟨ph, q, mm, .ptr⟩, some F, _, _, _, ⟨F, rfl, rfl, .ptr, ho, rfl, .inl rfl⟩, hz, cont v hv⟩
    · refine .inl ⟨some ⟨ph, q, mm, .ptr⟩, none, _, _, _, ⟨F, rfl, rfl, .ptr, ho, rfl, .inr ⟨rfl, fun hz => hv ?_, rfl⟩⟩, hz, dead v hv⟩
      obtain ⟨x, rfl, hx⟩ := hz _ (.head _) _ u (.head _)
      simp only [Loaded] at hrd
      rw [hrd]; omega
  · exact .inr ⟨some ⟨ph, q, mm, .ptr⟩, ⟨F, rfl⟩, rfl, .plain rfl .ptr, ho, fun hb => (by cases hb.1)⟩

theorem tcCells_eq {row col : Nat} (hr : row < 128 ∧ row / 32 = t.2.val % 128 / 32 ∧ row % 32 ≤ 16 ∧ row % 16 = 0) (hc : col + 8 ≤ 512) :
    (env k d t).tcCells .s16x256b false 4 (tmemAt (row * 2 ^ 16 + col) 0 0) 0 = some (ldCells t.1 (ln t) (row * 2 ^ 16 + col)) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have e0 : tmemAt (row * 2 ^ 16 + col) 0 0 = row * 2 ^ 16 + col := by unfold tmemAt; omega
  have cell (r q : Nat) (hr' : r ≤ 15) (hq : q ≤ 7) : (if tmemLane (tmemAt (row * 2 ^ 16 + col) r q) / 32 = (env k d t).tid % wgThreads / 32 then (env k d t).locate (.sp .tmem) 1 (tmemAt (row * 2 ^ 16 + col) r q) else none) =
      some (.cell t.1 (row + r) (col + q)) := by
    have e1 : tmemAt (row * 2 ^ 16 + col) r q = (row + r) * 2 ^ 16 + (col + q) := by unfold tmemAt; omega
    have e2 : tmemLane ((row + r) * 2 ^ 16 + (col + q)) = row + r := by unfold tmemLane; omega
    have e3 : tmemCol ((row + r) * 2 ^ 16 + (col + q)) = col + q := by unfold tmemCol; omega
    rw [e1, ite_eq_left (by rw [e2]; change _ = t.2.val % 128 / 32; omega)]
    change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .tmem) 1 _ = _
    simp only [Vars.locateIn, e2, e3]
    rw [ite_eq_left (by unfold tmemLanes tmemCols; omega)]
  have e4 : (row * 2 ^ 16 + col) / 2 ^ 16 = row := by omega
  have e5 : (row * 2 ^ 16 + col) % 2 ^ 16 = col := by omega
  unfold Env.tcCells ldCells
  rw [e0, e4, e5]
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  have o (j : Nat) : TcShape.s16x256b.off (env k d t).lane j = (ln t / 4 + 8 * (j % 4 / 2), 8 * (j / 4) + 2 * (ln t % 4) + j % 2) := rfl
  simp only [Bool.false_eq_true, ↓reduceIte, List.range_one, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.mapM_cons, List.mapM_nil, o, reduceCtorEq, false_and, Nat.one_mul, Nat.add_zero, Option.bind_eq_bind, Option.pure_def]
  rw [cell _ _ (by omega) (by omega), cell _ _ (by omega) (by omega), cell _ _ (by omega) (by omega), cell _ _ (by omega) (by omega)]
  simp only [Option.bind_some]; norm_num

end
end Lachesis.MoeGemmSecond
