import Kernels.TopK.Memo

/-! # Who writes where, whatever the threads are told -/

namespace Lachesis.TopK
open Front Exec Phased

variable {k : KLaunch} {d : KDecoded} {T0 : Thread k → Tree} {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {n : Thread k → Nat}

theorem Loaded.eq {w m x : Nat} (h : Loaded w (.num m) x) : x = m % 2 ^ (8 * w) := h

/-- A write of a done action's record is where its action goes. -/
theorem Did.wrote {e : Env Reg Loc} {m c : Nat} {a : Act} {ans : List Nat} {r : Rec} {R : Loc → Prop} (hd : Did e m c a ans r) (hR : a.into e R) (hb : e.bar 0 = .bar 0 0 ∨ ∃ c, e.bar 0 = .bar c 0) (hw : ∀ n, ∃ i, e.round n = .cround i n) (hm : ∀ n, ¬IsB (e.meet full n))
    {k' j : Nat} {fp : Fp} {o : Op Empty .thread} (hx : (r.own[k']?).bind (·[j]?) = some (.acc ⟨fp, o⟩)) (ho : o.writes = true) {l : Loc} (hl : l ∈ fp) (hB : IsB l) : R l ∧ k' = 0 := by
  cases hd with
  | ld =>
    rcases k' with _ | k'
    · simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at hx
      obtain ⟨_, _, h⟩ := hx; cases h; cases ho
    · simp at hx
  | st he =>
    rcases k' with _ | k'
    · simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at hx
      obtain ⟨⟨f, v⟩, h1, h⟩ := hx; cases h
      exact ⟨hR _ he _ (List.of_mem_zip (List.mem_of_getElem? h1)).1 l hl, rfl⟩
    · simp at hx
  | atom he =>
    rcases k' with _ | k' <;> rcases j with _ | j <;> simp at hx
    obtain ⟨rfl, rfl⟩ := hx; exact ⟨hR _ he l hl, rfl⟩
  | coll =>
    rcases k' with _ | _ | k' <;> rcases j with _ | _ | j <;> simp [meetRec] at hx <;> obtain ⟨rfl, rfl⟩ := hx
    · simp at hl; subst hl; exact (hm _ hB).elim
    · cases ho
  | bar =>
    have hb : ¬IsB (e.bar 0) := by rcases hb with h | ⟨c, h⟩ <;> rw [h] <;> exact id
    rcases k' with _ | _ | _ | _ | k' <;> rcases j with _ | _ | j <;> simp [barRec] at hx <;> obtain ⟨rfl, rfl⟩ := hx
    · simp at hl; subst hl; exact (hm _ hB).elim
    · cases ho
    · simp at hl; subst hl; exact (hb hB).elim
    · cases ho
  | arr =>
    have hw : ∀ n, ¬IsB (e.round n) := fun n => by obtain ⟨i, h⟩ := hw n; rw [h]; exact id
    rcases k' with _ | _ | _ | k' <;> rcases j with _ | _ | j <;> simp [arrRec, meetRec] at hx <;> obtain ⟨rfl, rfl⟩ := hx
    · simp at hl; subst hl; exact (hm _ hB).elim
    · cases ho
    · simp at hl; subst hl; exact (hw _ hB).elim
  | await =>
    rcases k' with _ | _ | _ | k' <;> rcases j with _ | _ | j <;> simp [awaitRec, meetRec] at hx <;> obtain ⟨rfl, rfl⟩ := hx
    · simp at hl; subst hl; exact (hm _ hB).elim
    · cases ho
    · cases ho
  | mbInit he =>
    rcases k' with _ | k' <;> rcases j with _ | j <;> simp at hx
    obtain ⟨rfl, rfl⟩ := hx; exact ⟨hR _ he l hl, rfl⟩
  | expect he =>
    rcases k' with _ | k' <;> rcases j with _ | j <;> simp at hx
    obtain ⟨rfl, rfl⟩ := hx; exact ⟨hR _ he l hl, rfl⟩
  | poll => rcases k' with _ | _ | k' <;> rcases j with _ | j <;> simp at hx <;> obtain ⟨rfl, rfl⟩ := hx <;> cases ho
  | copy => rcases k' with _ | k' <;> rcases j with _ | j <;> simp [tileRec] at hx
  | pick | mapa => simp at hx
  | _ => rcases k' with _ | k' <;> rcases j with _ | j <;> simp [failRec] at hx

/-- What a record may be, its action going only to `R`. -/
inductive In' (e : Env Reg Loc) (R : Act → Prop) (m c : Nat) (r : Rec) : Prop
  | quiet (h : Quiet r)
  | fail (h : r = failRec)
  | bad {a} (h : Bad e m a r)
  | did {a ans} (h : Did e m c a ans r) (hR : R a)

/-- **Every record of a path in a tree that stays within `R`** does. -/
theorem Path.whole {e : Env Reg Loc} (hw : Words e) {R : Loc → Prop} {q m c m' c' : Nat} {T T' : Tree} {rs : List Rec} (h : Path e q T m c rs T' m' c') (hT : Whole e R T) :
    ∀ (i : Nat) r, rs[i]? = some r → In' e (fun a => a.low ∧ a.into e R) (m + mc rs i) (c + cc rs i) r := by
  induction h with
  | nil => simp
  | tau _ ih => exact ih hT
  | quiet hq _ ih =>
    intro i r hr
    obtain ⟨h1, h2, h3, -⟩ := hq.shape
    rcases i with _ | i
    · cases hr; exact .quiet hq
    · have := ih hT i r hr; rw [mc, cc, count_cons, count_cons]; simpa [h1, h2, h3, mc, cc] using this
  | did hd _ ih =>
    intro i r hr
    obtain ⟨h1, h2⟩ := hd.count hw
    rcases i with _ | i
    · cases hr; exact .did hd ⟨hT.1, hT.2.1⟩
    · have := ih (hT.2.2 _ hd.answers) i r hr; rw [mc, cc, count_cons, count_cons, h1, h2, ← Nat.add_assoc, ← Nat.add_assoc]; exact this
  | @out _ a _ _ _ _ _ _ _ ho _ ih =>
    intro i r hr
    rcases i with _ | i
    · cases hr; exact .fail rfl
    · have := ih (hT.2.2 [] (by rcases ho with ⟨⟨_, rfl⟩, -⟩ | ⟨⟨_, rfl⟩, -⟩ <;> rfl)) i r hr; rw [mc, cc, count_cons, count_cons]; simpa [failRec_shape.1, failRec_shape.2.1, failRec_shape.2.2.1, mc, cc] using this
  | badOn hb ha _ ih =>
    intro i r hr
    obtain ⟨h1, h2, h3, -⟩ := hb.shape
    rcases i with _ | i
    · cases hr; exact .bad hb
    · have := ih (hT.2.2 _ (by rcases ha with ⟨_, _, _, rfl, h⟩ | ⟨⟨_, rfl⟩ | ⟨_, rfl⟩, rfl⟩ <;> first | exact h | rfl)) i r hr; rw [mc, cc, count_cons, count_cons]
      simpa [h1, h2, h3, mc, cc, Nat.add_assoc] using this
  | badBar hb =>
    intro i r hr
    rcases i with _ | i
    · cases hr; exact .bad hb
    · simp at hr

/-- What a node's action asks, copies aside. -/
def OnceAt (e : Env Reg Loc) (D : Loc → Prop) (b c : Nat) (a : Act) : Prop := a.isCopy = true → b = 1 ∧ c = 0 ∧ a.into e D

theorem rnd_cons {r : Rec} {rs : List Rec} {i : Nat} : rnd (r :: rs) (i + 1) = (if r.isBar then 1 else 0) + rnd rs i := count_cons

/-- **Copies are issued once**, as far as the loads of the input are right. -/
theorem Path.once {e : Env Reg Loc} (hw : Words e) {M0 : Mem} {Inp D : Loc → Prop} {q m c m' c' : Nat} {T T' : Tree} {rs : List Rec} (h : Path e q T m c rs T' m' c') : ∀ {N b c2 : Nat}, c ≤ c2 → Once e M0 Inp D b c2 T →
    (∀ (i : Nat) r m c a ans, i < N → rs[i]? = some r → Did e m c a ans r → a.told e M0 Inp ans) → ∀ (i : Nat) r, i < N → rs[i]? = some r → In' e (OnceAt e D (b + rnd rs i) (c + cc rs i)) (m + mc rs i) (c + cc rs i) r := by
  induction h with
  | nil => simp
  | tau _ ih => intro N b c2 hc hT; exact ih hc hT
  | quiet hq _ ih =>
    intro N b c2 hc hT ht i r hi hr
    obtain ⟨h1, h2, h3, h4⟩ := hq.shape
    rcases i with _ | i
    · cases hr; exact .quiet hq
    · have := ih (N := N - 1) hc hT (fun i r m c a ans hi hr => ht (i + 1) r m c a ans (by omega) hr) i r (by omega) hr; rw [mc, cc, rnd_cons, count_cons, count_cons]; simpa [h1, h2, h3, h4, mc, cc] using this
  | @did _ a _ _ _ _ r0 _ _ _ _ hd _ ih =>
    intro N b c2 hc hT ht i r hi hr
    obtain ⟨h1, h2⟩ := hd.count hw
    have h4 : (if r0.isBar = true then 1 else 0) = if a.isBar = true then 1 else 0 := by
      have := (hd.shape hw).2.2.2
      by_cases hb : a.isBar = true
      · rw [ite_eq_left hb, ite_eq_left (this.2 (by cases a <;> first | exact ⟨_, rfl⟩ | cases hb))]
      · rw [ite_eq_right hb, ite_eq_right fun h => by obtain ⟨s, rfl⟩ := this.1 h; exact hb rfl]
    rcases i with _ | i
    · cases hr; exact .did hd fun h => by obtain ⟨h1, h2, h3⟩ := hT.1 h; exact ⟨by simpa [rnd] using h1, by simp [cc]; omega, h3⟩
    · have := ih (N := N - 1) (Nat.add_le_add_right hc _) (hT.2 _ (ht 0 _ _ _ _ _ (by omega) rfl hd)) (fun i r m c a ans hi hr => ht (i + 1) r m c a ans (by omega) hr) i r (by omega) hr
      rw [mc, cc, rnd_cons, count_cons, count_cons, h1, h2, h4, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]; exact this
  | @out _ a _ _ _ _ _ _ _ ho _ ih =>
    intro N b c2 hc hT ht i r hi hr
    rcases i with _ | i
    · cases hr; exact .fail rfl
    · have hb : a.isBar = false ∧ a.told e M0 Inp [] := by rcases ho with ⟨⟨_, rfl⟩, -⟩ | ⟨⟨_, rfl⟩, -⟩ <;> exact ⟨rfl, rfl, trivial⟩
      have h := hT.2 [] hb.2
      rw [hb.1] at h
      have := ih (N := N - 1) (Nat.le_trans hc (Nat.le_add_right _ _)) h (fun i r m c a ans hi hr => ht (i + 1) r m c a ans (by omega) hr) i r (by omega) hr
      rw [mc, cc, rnd_cons, count_cons, count_cons]; simpa [failRec_shape.1, failRec_shape.2.1, failRec_shape.2.2.1, failRec_shape.2.2.2, mc, cc] using this
  | @badOn _ a _ _ _ _ x _ _ _ _ hb ha _ ih =>
    intro N b c2 hc hT ht i r hi hr
    obtain ⟨h1, h2, h3, h4⟩ := hb.shape
    rcases i with _ | i
    · cases hr; exact .bad hb
    · have hb : a.isBar = false ∧ a.told e M0 Inp x := by rcases ha with ⟨_, _, _, rfl, h⟩ | ⟨⟨_, rfl⟩ | ⟨_, rfl⟩, rfl⟩ <;> first | exact ⟨rfl, h, trivial⟩ | exact ⟨rfl, rfl, trivial⟩
      have h := hT.2 x hb.2
      rw [hb.1] at h
      have := ih (N := N - 1) (Nat.le_trans hc (Nat.le_add_right _ _)) h (fun i r m c a ans hi hr => ht (i + 1) r m c a ans (by omega) hr) i r (by omega) hr
      rw [mc, cc, rnd_cons, count_cons, count_cons]
      simpa [h1, h2, h3, h4, mc, cc, Nat.add_assoc] using this
  | badBar hb =>
    intro N b c2 hc hT ht i r hi hr
    rcases i with _ | i
    · cases hr; exact .bad hb
    · simp at hr

/-! ## Events -/

namespace World
variable (W : World k d T0 runs G n)
include W

/-- A write of a byte: one of a thread's records, or of a copy that it issued. -/
inductive WriteAt (d : KDecoded) (runs : Thread k → List Rec) (G : Exec (ids (Thread k) Nat Nat Loc) E) (n : Thread k → Nat) (w : E) (l : Loc) : Thread k → Nat → Prop
  | own {t i r fp o} (he : G.ev w = .own t (t, i) 0 (.acc ⟨fp, o⟩)) (ho : o.writes = true) (hi : i < n t) (hr : (runs t)[i]? = some r) (hl : l ∈ fp)
      (hR : ∀ R : Loc → Prop, In' (env k d t) (·.into (env k d t) R) (mc (runs t) i) (cc (runs t) i) r → R l) : WriteAt d runs G n w l t i
  | copy {t i j rd dst src m mb ls ld lm v v'} (hi : i < n t) (hr : (runs t)[i]? = some (tileRec ls ld lm [] (m % 2 ^ 32) v v')) (hd : Did (env k d t) (mc (runs t) i) (cc (runs t) i) (.copy dst src m mb) [] (tileRec ls ld lm [] (m % 2 ^ 32) v v'))
      {tx : Int} (htx : tx = -(m % 2 ^ 32 : Nat)) (hj : G.ev j = .own t (t, i) 0 (.issue .bulkMb)) (hc : G.ev w = .unit j ⟨ld, .copy rd⟩ ∧ l ∈ ld ∨ G.ev w = .unit j (.signal lm (.mb 0 tx) v') ∧ l ∈ lm) : WriteAt d runs G n w l t i

theorem half_data {t : Thread k} {r : Rec} (hr : (runs t)[n t]? = some r) {k' j : Nat} {fp : Fp} {o : Op Empty .thread} (hx : (r.own[k']?).bind (·[j]?) = some (.acc ⟨fp, o⟩)) (ho : o.writes = true) {l : Loc} (hl : l ∈ fp) : ¬IsB l := by
  intro hB
  obtain ⟨-, st, hst, a, ha, hbl⟩ := W.half hr
  have hd := W.desc hr
  -- its accesses are at the words of barriers, or read
  rcases hd with hq | hd | hf | hb
  · exact W.half_live hr hq
  · have key := hd.wrote (R := fun _ => False) (l := l) (hx := hx) (ho := ho) (hl := hl) (hB := hB) (hb := .inr ⟨_, rfl⟩) (hw := fun n => ⟨_, W.set.round t n⟩) (hm := fun _ => id)
    cases hd with
    | coll | bar | arr | await | poll | pick | mapa => exact (key trivial).1
    | ld => simp at hst; subst hst; obtain ⟨_, _, _, h⟩ := by simpa using ha
            subst h; cases hbl
    | st => simp at hst; subst hst; obtain ⟨_, _, _, h⟩ := by simpa using ha
            subst h; cases hbl
    | copy => simp [tileRec] at hst; subst hst; simp at ha
    | atom | mbInit | expect => simp at hst; subst hst; simp at ha; subst ha; cases hbl
    | _ => simp [failRec] at hst; subst hst; simp at ha
  · subst hf; simp [failRec] at hst; subst hst; simp at ha
  · cases hb with
    | off | arg => simp [StepOut.fail] at hst; rcases hst with rfl | rfl <;> simp at ha
    | lone =>
      rcases k' with _ | _ | _ | k' <;> rcases j with _ | _ | j <;> simp [meetRec, StepOut.fail] at hx <;> obtain ⟨rfl, rfl⟩ := hx
      · simp at hl; subst hl; exact hB
      · cases ho

theorem write_at {w : E} {l : Loc} (hw : G.Writes w) (hl : G.In w l) (hB : IsB l) (hi : ¬G.IsInit w) : ∃ t i, WriteAt d runs G n w l t i := by
  rcases W.places hi hl with ⟨t, i, r, k', fp, o, he, hle, hr, h, hl'⟩ | ⟨_, _, _, rfl⟩ | ⟨t, i, j, rd, cp, sg, dst, src, m, mb, ls, ld, lm, v, v', hlt, hr, hd, e1, e2, e3, e4, -, hc⟩
  · have ho : o.writes = true := by
      have : (G.acc? w).any (·.2.writes) := by unfold Exec.Writes at hw; rw [he] at hw; exact hw
      simpa [Exec.acc?, he] using this
    obtain ⟨i', j, r', h0, -, hr', hx, hd⟩ := W.own he
    obtain ⟨-, rfl⟩ := Prod.mk.inj h0
    obtain rfl := Option.some.inj (hr.symm.trans hr')
    have hlt : i < n t := lt_of_le_of_ne hle fun h => by subst h; exact W.half_data hr hx ho hl' hB
    have hk : k' = 0 ∧ ∀ R : Loc → Prop, In' (env k d t) (·.into (env k d t) R) (mc (runs t) i) (cc (runs t) i) r → R l := by
      have hq {r : Rec} (hq : Quiet r) (hx : (r.own[k']?).bind (·[j]?) = some (.acc ⟨fp, o⟩)) : False := by
        obtain ⟨-, h1 | ⟨xs, h1, hq⟩⟩ := hq
        · simp [h1] at hx
        · rw [h1] at hx; rcases k' with _ | k'
          · have := hq _ (List.mem_of_getElem? (by simpa using hx))
            unfold QuietEv at this
            split at this
            · cases ‹Ev.acc _ = _›; cases ho
            all_goals first | (cases ‹Ev.acc _ = _›; done) | exact this.elim
          · simp at hx
      have hf : r ≠ failRec := by rintro rfl; rcases k' with _ | k' <;> rcases j with _ | j <;> simp [failRec] at hx
      have hb {a m} (hb : Bad (env k d t) m a r) : False := by
        cases hb with
        | off | arg => rcases k' with _ | _ | k' <;> rcases j with _ | j <;> simp [StepOut.fail] at hx
        | lone => rcases k' with _ | _ | _ | k' <;> rcases j with _ | _ | j <;> simp [meetRec, StepOut.fail] at hx <;> obtain ⟨rfl, rfl⟩ := hx
                  · simp at hl'; subst hl'; exact hB
                  · cases ho
      have hwr {a ans} (hd : Did (env k d t) (mc (runs t) i) (cc (runs t) i) a ans r) {R : Loc → Prop} (hR : a.into (env k d t) R) : R l ∧ k' = 0 :=
        hd.wrote hR (.inr ⟨_, rfl⟩) (fun n => ⟨_, W.set.round t n⟩) (fun _ => id) hx ho hl' hB
      refine ⟨?_, fun R h => ?_⟩
      · rcases hd with h | h | h | h
        · exact (hq h hx).elim
        · exact (hwr h (R := fun _ => True) (by cases ‹Act› <;> simp [Act.into])).2
        · exact (hf h).elim
        · exact (hb h).elim
      · rcases h with h | h | h | ⟨h, hR⟩
        · exact (hq h hx).elim
        · exact (hf h).elim
        · exact (hb h).elim
        · exact (hwr h hR).1
    obtain ⟨rfl, hR⟩ := hk
    exact ⟨t, i, .own he ho hlt hr hl' hR⟩
  · exact hB.elim
  · refine ⟨t, i, .copy hlt hr hd rfl e1 (rd := rd) ?_⟩
    rcases hc with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · simp [Exec.Writes, Exec.acc?, e2, Op.writes] at hw
    · exact .inl ⟨e3, h⟩
    · exact .inr ⟨e4, h⟩

omit W in
/-- Only a copy starts a unit. -/
theorem _root_.Lachesis.TopK.Did.unit {e : Env Reg Loc} {m c : Nat} {a : Act} {ans : List Nat} {r : Rec} (h : Did e m c a ans r) (hu : r.unit ≠ []) :
    ∃ dst src q mb ls ld lm v w, a = .copy dst src q mb ∧ r = tileRec ls ld lm [] (q % 2 ^ 32) v w ∧ e.bytes (.sp .global) 16 (q % 2 ^ 32) src = some ls ∧ e.bytes (.sp .shared) 16 (q % 2 ^ 32) dst = some ld ∧ e.bytes (.sp .shared) 8 8 mb = some lm := by
  cases h <;> first | exact (hu rfl).elim | exact ⟨_, _, _, _, _, _, _, _, _, rfl, rfl, ‹_›, ‹_›, ‹_›⟩

omit W in
theorem _root_.Lachesis.TopK.tile_inj {ls ld lm ls' ld' lm' : Fp} {q q' : Nat} {v w v' w' : Val} (h : (tileRec ls ld lm [] q v w : Rec) = tileRec ls' ld' lm' [] q' v' w') : ls = ls' ∧ ld = ld' ∧ lm = lm' ∧ (q : Int) = q' ∧ v = v' ∧ w = w' := by
  simp [tileRec, Access.signal] at h
  tauto

/-- A write goes where its record's action goes. -/
theorem WriteAt.into {w : E} {l : Loc} {t : Thread k} {i : Nat} (h : WriteAt d runs G n w l t i) {R : Loc → Prop} {r : Rec} (hr : (runs t)[i]? = some r) (hR : In' (env k d t) (·.into (env k d t) R) (mc (runs t) i) (cc (runs t) i) r) : R l := by
  cases h with
  | own he ho hi hr' hl h => obtain rfl := Option.some.inj (hr.symm.trans hr'); exact h R hR
  | copy hi hr' hd htx hj hc =>
    obtain rfl := Option.some.inj (hr.symm.trans hr')
    rcases hR with h | h | h | ⟨h, hR⟩
    · exact (by have := h.1; simp [tileRec] at this)
    · simp [tileRec, failRec] at h
    · cases h
    · obtain ⟨dst', src', q, mb', _, _, _, _, _, rfl, he, h1, h2, h3⟩ := h.unit (by simp [tileRec])
      obtain ⟨rfl, rfl, rfl, -⟩ := tile_inj he
      rcases hc with ⟨-, hl⟩ | ⟨-, hl⟩
      · exact hR.1 _ h2 l hl
      · exact hR.2 _ h3 l hl
end World
end Lachesis.TopK
