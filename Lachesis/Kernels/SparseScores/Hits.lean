import Kernels.SparseScores.Round

/-! # What reaches a barrier -/

namespace Lachesis.SparseScores.Pf
open Front Flow

namespace Play
variable {k : KLaunch} {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}

/-- Event `e` is entry `x`'s update `u` of the barrier at `o` of its block: an arrival, or the signal of a load or of a commit. `i0` is the thread's event that it comes from. -/
inductive Hit (k : KLaunch) (d : KDecoded) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Entry)) (H : Exec (ids (Thread k) Nat Nat Loc) E) (t : Thread k) (x : Entry) (o : Nat) : Upd → E → E → Prop
  | own {i r e n tx v} (hs : Seen k d runs P ts t i x r) (ha : x.act = .arrive o n tx) (he : H.ev e = .own t (t, i) 0 (.acc ⟨mb t.1 o, .rmw (.strong (.relaxed, .release) .cta) (.mb n (tx : Nat)) (some .ret) v⟩)) : Hit k d runs P ts H t x o (.mb n (tx : Nat)) e e
  | sig {i r e i0 n o0 v} (hs : Seen k d runs P ts t i x r) (ha : x.act = .load n o0 o) (hi : H.ev i0 = .own t (t, i) 0 (.issue .bulkMb)) (he : H.ev e = .unit i0 (.signal (mb t.1 o) (.mb 0 (-(n : Nat))) v)) : Hit k d runs P ts H t x o (.mb 0 (-(n : Nat))) e i0
  | com {i r e i0 v} (hs : Seen k d runs P ts t i x r) (ha : x.act = .commit o) (hi : H.ev i0 = .own t (t, i) 0 (.issue .commit)) (he : H.ev e = .unit i0 (.signal (mb t.1 o) (.mb 1 0) v)) : Hit k d runs P ts H t x o (.mb 1 0) e i0

/-- Event `q` is the wait of entry `x`. -/
def Stay (k : KLaunch) (d : KDecoded) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Entry)) (H : Exec (ids (Thread k) Nat Nat Loc) E) (t : Thread k) (x : Entry) (o : Nat) (p : Bool) (q : E) : Prop :=
  ∃ i r v, Seen k d runs P ts t i x r ∧ x.act = .wait o p ∧ H.ev q = .own t (t, i) 1 (.acc ⟨mb t.1 o, .read (.strong .acquire .cta) (.wait (.parity p)) v⟩)

/-- What an access of a barrier's bytes is. -/
inductive AtBar (k : KLaunch) (d : KDecoded) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Entry)) (H : Exec (ids (Thread k) Nat Nat Loc) E) (c p : Nat) (e : E) : Prop
  | init {t i x r o n} (hs : Seen k d runs P ts t i x r) (ha : x.act = .init o n.1) (hc : t.1.val = c) (hp : o ≤ p ∧ p < o + 8) (he : H.ev e = .own t (t, i) 0 (.acc ⟨mb c o, .fresh n⟩))
  | test {t i x r o q v} (hs : Seen k d runs P ts t i x r) (ha : x.act = .wait o q) (hc : t.1.val = c) (hp : o ≤ p ∧ p < o + 8) (he : H.ev e = .own t (t, i) 0 (.acc ⟨mb c o, .read (.strong .relaxed .cta) (.test (.parity q)) v⟩))
  | stay {t x o q} (hc : t.1.val = c) (hp : o ≤ p ∧ p < o + 8) (h : Stay k d runs P ts H t x o q e)
  | hit {t x o u i0} (hc : t.1.val = c) (hp : o ≤ p ∧ p < o + 8) (h : Hit k d runs P ts H t x o u e i0)

variable (W : Play k d pre runs H P Q ts F' z) {t u : Thread k} {i i' j k' c' o : Nat} {x x' : Entry} {r r' : Rec} {e e' i0 i1 : E} {up up' : Upd}
include W

omit W in
theorem mb_inj {c c' o o' : Nat} (h : mb c o = mb c' o') : c = c' ∧ o = o' := by
  have h1 : sm c o ∈ mb c' o' := by rw [← h]; exact mem_by.2 ⟨o, rfl, Nat.le_refl _, by omega⟩
  have h2 : sm c' o' ∈ mb c o := by rw [h]; exact mem_by.2 ⟨o', rfl, Nat.le_refl _, by omega⟩
  obtain ⟨p, h1, a, b⟩ := mem_by.1 h1
  obtain ⟨p', h2, a', b'⟩ := mem_by.1 h2
  rw [sm_eq, sm_eq] at h1 h2
  cases h1; cases h2
  exact ⟨rfl, by omega⟩

omit W in
/-- The place of an asynchronous event in its record. -/
theorem unit_pos {name : E → Name (Thread k) Loc} (hn : ∀ e, (k.prog d).evAt runs (name e) = some ((H.ev e).mapE name)) {y : Ev Loc} {b' : Access Loc E .unit} (hr : (runs t)[i]? = some r) (hi : H.ev i0 = .own t (t, i) k' y) (he : H.ev e = .unit i0 b') :
    ∃ u j b0, name e = .unit t i u j ∧ (r.unit[u]?).bind (·[j]?) = some b0 ∧ b'.fp = b0.fp ∧ ∀ s q w v, b'.op = .rmw s q w v → b0.op = .rmw s q w v := by
  obtain ⟨t1, n, u, j, r1, b0, h1, h2, h3, h4, h6⟩ := Prog.unit_name hn he
  obtain ⟨n', j', h7, h8, -⟩ := Prog.own_name hn hi
  rw [h4] at h8
  cases h7; cases h8
  rw [hr] at h2; cases h2
  refine ⟨u, j, b0, h1, h3, congrArg Access.fp h6, fun s q w v h => ?_⟩
  have h9 := congrArg Access.op h6
  simp only [h] at h9
  cases h10 : b0.op <;> rw [h10] at h9 <;> simp [Op.mapR] at h9 ⊢; exact ⟨h9.1.symm, h9.2.1.symm, h9.2.2.1.symm, h9.2.2.2.symm⟩

/-- One entry updates a barrier once. -/
theorem Hit.unique (h : Hit k d runs P ts H t x o up e i0) (h' : Hit k d runs P ts H t x o up' e' i1) : e = e' ∧ up = up' := by
  obtain ⟨name, inj, -, hn, -⟩ := W.he
  cases h with
  | own hs ha he =>
    cases h' with
    | own hs' ha' he' =>
      obtain ⟨rfl, -, rfl⟩ := W.once hs hs' rfl
      have h5 := hs.is
      unfold Is at h5; rw [ha] at h5 ha'; cases ha'
      cases h5
      exact ⟨W.only hs rfl he he', rfl⟩
    | sig hs' ha' => rw [ha] at ha'; cases ha'
    | com hs' ha' => rw [ha] at ha'; cases ha'
  | @sig i r e i0 n o0 v hs ha hi he =>
    cases h' with
    | own hs' ha' => rw [ha] at ha'; cases ha'
    | com hs' ha' => rw [ha] at ha'; cases ha'
    | sig hs' ha' hi' he' =>
      obtain ⟨rfl, -, rfl⟩ := W.once hs hs' rfl
      have h5 := hs.is
      unfold Is at h5; rw [ha] at h5 ha'; cases ha'
      refine ⟨inj ?_, rfl⟩
      have key {e i0 : E} {v : Val} (hi : H.ev i0 = .own t (t, i) 0 (.issue .bulkMb)) (he : H.ev e = .unit i0 (.signal (mb t.1 o) (.mb 0 (-(n : Nat))) v)) : name e = .unit t i 0 2 := by
        obtain ⟨u, j, b0, h1, h2, -, h4⟩ := unit_pos hn (W.in_runs hs.rec_) hi he
        have h4 := h4 _ _ _ _ rfl
        cases h5 with
        | @load _ _ _ _ _ s g z =>
          rcases u with _ | u
          swap; · simp at h2
          rcases j with _ | _ | _ | j
          · simp at h2; subst h2; cases h4
          · simp at h2; subst h2; cases h4
          · exact h1
          · by_cases hz : z = []
            · subst hz; simp at h2
            · rcases j with _ | j <;> simp [hz] at h2
              subst h2; cases h4
      rw [key hi he, key hi' he']
  | @com i r e i0 v hs ha hi he =>
    cases h' with
    | own hs' ha' => rw [ha] at ha'; cases ha'
    | sig hs' ha' => rw [ha] at ha'; cases ha'
    | com hs' ha' hi' he' =>
      obtain ⟨rfl, -, rfl⟩ := W.once hs hs' rfl
      have h5 := hs.is
      unfold Is at h5; rw [ha] at h5
      refine ⟨inj ?_, rfl⟩
      have key {e i0 : E} {v : Val} (hi : H.ev i0 = .own t (t, i) 0 (.issue .commit)) (he : H.ev e = .unit i0 (.signal (mb t.1 o) (.mb 1 0) v)) : name e = .unit t i 0 0 := by
        obtain ⟨u, j, b0, h1, h2, h3, -⟩ := unit_pos hn (W.in_runs hs.rec_) hi he
        cases h5 with
        | commit => rcases u with _ | u <;> rcases j with _ | j <;> simp at h2; exact h1
      rw [key hi he, key hi' he']

omit W in
theorem sm_inj {c c' p p' : Nat} (h : sm c p = sm c' p') : c = c' ∧ p = p' := by rw [sm_eq, sm_eq] at h; cases h; exact ⟨rfl, rfl⟩
omit W in
theorem sm_by {c c' p o n : Nat} (h : sm c p ∈ by_ c' o n) : c' = c ∧ o ≤ p ∧ p < o + n := by
  obtain ⟨q, h, a, b⟩ := mem_by.1 h; obtain ⟨rfl, rfl⟩ := sm_inj h; exact ⟨rfl, a, b⟩
omit W in
theorem sm_cells {c c' p : Nat} (h : sm c p ∈ cells c') : False := by obtain ⟨_, _, _, _, h⟩ := mem_cells.1 h; rw [sm_eq] at h; cases h


theorem at_bar {c p : Nat} (hp : 203520 ≤ p ∧ p < 203712) (hi : ¬H.IsInit e) (hl : H.In e (sm c p)) : AtBar k d runs P ts H c p e := by
  cases hev : H.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r0 k1 y =>
    obtain ⟨i, _, _, rfl, -, -⟩ := W.he.own_at hev
    have hl' : sm c p ∈ y.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    cases y with
    | acc b =>
      rcases W.evo hev with ⟨x, r, j, hs, hj, ha⟩ | ⟨-, -, h⟩ | ⟨_, -, -, _, h⟩
      · have ho := W.off hs
        unfold Off at ho
        generalize hx : x.act = a at ha ho
        have hln : ln t < 32 := Nat.mod_lt _ (by decide)
        cases ha
        case init o cnt n hn => subst hn; obtain ⟨rfl, h1, h2⟩ := sm_by hl'; exact .init hs hx rfl ⟨h1, h2⟩ hev
        case test => obtain ⟨rfl, h1, h2⟩ := sm_by hl'; exact .test hs hx rfl ⟨h1, h2⟩ hev
        case wait => obtain ⟨rfl, h1, h2⟩ := sm_by hl'; exact .stay rfl ⟨h1, h2⟩ ⟨_, _, _, hs, hx, hev⟩
        case arrive => obtain ⟨rfl, h1, h2⟩ := sm_by hl'; exact .hit rfl ⟨h1, h2⟩ (.own hs hx hev)
        case ld => obtain ⟨-, h1, h2⟩ := sm_by hl'; have := ho (ln t) hln; omega
        case stv => obtain ⟨-, h1, h2⟩ := sm_by hl'; have := ho (ln t) hln; omega
        case ptr | ptrPut => obtain ⟨-, h1, h2⟩ := sm_by hl'; unfold ptrAt at h1; omega
        case cells | freeCells => exact (sm_cells hl').elim
        case put hg => obtain ⟨_, -, -, _, _, h⟩ := put_heap hg hl'; rw [sm_eq] at h; cases h
        all_goals have h9 := List.mem_singleton.1 hl'; rw [sm_eq] at h9; cases h9
      · rcases (h _ hl').kinds with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [sm_eq] at h <;> cases h
      · subst h; have h9 := List.mem_singleton.1 hl'; rw [sm_eq] at h9; cases h9
    | meet l o ins =>
      exfalso
      obtain ⟨_, m, -, -, h⟩ := (Warp.later_meets (W.later t).choose_spec).2 l o ins (by
        obtain ⟨r, j, hr, hj, -⟩ := W.own hev
        exact Warp.meetIn_of_ownAt (rs := runs) (t := t) (i := i) (k := k1) (j := j) (by simp [ownAt, hr, hj]))
      simp only [Ev.fp, List.mem_singleton] at hl'
      rw [← hl', sm_eq] at h; cases h
    | _ => simp [Ev.fp] at hl'
  | unit i0 b =>
    have hl' : sm c p ∈ b.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    rcases W.evu hev with ⟨t, i, x, r, u, j, c1, b0, hw⟩ | ⟨t, r, q, v, h, -⟩
    · rw [hw.fp] at hl'
      have ho := W.off hw.seen
      unfold Off at ho
      have ha := hw.acc
      have hi0 := hw.issue
      have hown := hw.own
      have hop := hw.rmw
      have hfp := hw.fp
      have hd := hw.seen.is
      unfold Is at hd
      generalize hx : x.act = a at ha ho hd
      cases ha
      case tcld hq => unfold rowCells at hq; obtain ⟨_, -, rfl⟩ := List.mem_map.1 hq; have h9 := List.mem_singleton.1 hl'; rw [sm_eq] at h9; cases h9
      case loadS hs => obtain ⟨_, _, h⟩ := (hs _ hl').1; rw [sm_eq] at h; cases h
      case loadW hg => obtain ⟨-, h1, h2⟩ := sm_by (hg _ hl'); omega
      case loadZ hg _ => obtain ⟨-, h1, h2⟩ := sm_by (hg _ hl'); omega
      case loadE n o o' v =>
        obtain ⟨rfl, h1, h2⟩ := sm_by hl'
        have hc : c1 = .bulkMb := by cases hd; simpa [eq_comm] using hown
        subst hc
        refine .hit rfl ⟨h1, h2⟩ (.sig (v := v) hw.seen hx hi0 ?_)
        rw [hev]; obtain ⟨fp', op'⟩ := b; simp only at hfp; subst hfp
        exact congrArg _ (congrArg _ (hop _ _ _ _ rfl))
      case cpS hn hs hq => obtain ⟨-, h1, h2⟩ := sm_by (hs _ hl'); omega
      case cpW => simp only [List.mem_flatMap, List.mem_map] at hl'; obtain ⟨_, -, _, -, h⟩ := hl'; rw [sm_eq] at h; cases h
      case mma sq sk g acc U hU hj =>
        obtain ⟨rs, ds, n, rfl, -, hds, hrs⟩ := hU.parts
        have cell (h : sm c p ∈ ds) : False := by obtain ⟨_, -, _, -, h⟩ := (hds _).1 h; rw [sm_eq] at h; cases h
        rcases List.mem_append.1 (List.mem_of_getElem? hj) with hj | hj
        · obtain ⟨op, v, -, -, h⟩ := hrs _ hj
          rcases h with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
          · obtain ⟨o, h, h'⟩ := h _ hl'
            obtain ⟨-, rfl⟩ := sm_inj h
            unfold qAt kvAt at h'; omega
          · exact (cell ((h _).1 hl')).elim
          · rcases h with h | h <;> rw [h] at hl'
            · unfold scaleA at hl'; obtain ⟨_, -, h⟩ := List.mem_map.1 hl'; rw [sm_eq] at h; cases h
            · unfold scaleB at hl'; simp only [List.mem_flatMap, List.mem_map] at hl'; obtain ⟨_, -, _, -, h⟩ := hl'; rw [sm_eq] at h; cases h
        · obtain rfl := List.mem_singleton.1 hj; exact (cell hl').elim
      case commit o v =>
        obtain ⟨rfl, h1, h2⟩ := sm_by hl'
        have hc : c1 = .commit := by cases hd; simpa [eq_comm] using hown
        subst hc
        refine .hit rfl ⟨h1, h2⟩ (.com (v := v) hw.seen hx hi0 ?_)
        rw [hev]; obtain ⟨fp', op'⟩ := b; simp only at hfp; subst hfp
        exact congrArg _ (congrArg _ (hop _ _ _ _ rfl))
    · rw [h] at hl'; have h9 := List.mem_singleton.1 hl'; rw [sm_eq] at h9; cases h9

omit W in
/-- What an update is as an event. -/
theorem Hit.acc (h : Hit k d runs P ts H t x o up e i0) : ∃ (p : Perf) (s : Scope) (b : Option (Use p)) (v : Val), H.acc? e = some ⟨p, .rmw (.strong (.relaxed, .release) s) up b v⟩ ∧ (match b with | some (.wait _) => False | _ => True) ∧ H.fp e = mb t.1 o ∧ ¬H.IsInit e := by
  cases h with
  | @own i r e n tx v hs ha he => exact ⟨.thread, .cta, some .ret, v, by simp [Exec.acc?, he], trivial, by simp [Exec.fp, he, Ev.fp], by rintro ⟨_, _, h⟩; rw [he] at h; cases h⟩
  | @sig i r e i0 n o0 v hs ha hi he => exact ⟨.unit, .cluster, none, v, by simp [Exec.acc?, he, Access.signal], trivial, by simp [Exec.fp, he, Access.signal], by rintro ⟨_, _, h⟩; rw [he] at h; cases h⟩
  | @com i r e i0 v hs ha hi he => exact ⟨.unit, .cluster, none, v, by simp [Exec.acc?, he, Access.signal], trivial, by simp [Exec.fp, he, Access.signal], by rintro ⟨_, _, h⟩; rw [he] at h; cases h⟩

/-- An event updates for one entry. -/
theorem Hit.one {o1 : Nat} (h : Hit k d runs P ts H t x o up e i0) (h' : Hit k d runs P ts H u x' o1 up' e i1) : t = u ∧ x = x' := by
  have key {i i' : Nat} {r r' : Rec} (hs : Seen k d runs P ts t i x r) (hs' : Seen k d runs P ts u i' x' r') (h : (t, i) = (u, i')) : t = u ∧ x = x' := by
    cases h; have := hs.tag.symm.trans hs'.tag; cases this; exact ⟨rfl, rfl⟩
  have two {i i' : Nat} {y y' : Ev Loc} {r r' : Rec} {b b' : Access Loc E .unit} (hs : Seen k d runs P ts t i x r) (hs' : Seen k d runs P ts u i' x' r') (hi : H.ev i0 = .own t (t, i) 0 y) (hi' : H.ev i1 = .own u (u, i') 0 y') (he : H.ev e = .unit i0 b) (he' : H.ev e = .unit i1 b') : t = u ∧ x = x' := by
    obtain rfl := (Event.unit.inj (he.symm.trans he')).1
    exact key hs hs' (Event.own.inj (hi.symm.trans hi')).2.1
  cases h with
  | own hs ha he =>
    cases h' with
    | own hs' ha' he' => exact key hs hs' (Event.own.inj (he.symm.trans he')).2.1
    | sig hs' ha' hi' he' | com hs' ha' hi' he' => rw [he] at he'; cases he'
  | sig hs ha hi he | com hs ha hi he =>
    cases h' with
    | own hs' ha' he' => rw [he] at he'; cases he'
    | sig hs' ha' hi' he' | com hs' ha' hi' he' => exact two hs hs' hi hi' he he'

omit W in
/-- The thread's event that an update comes from, and its record. -/
theorem Hit.src (h : Hit k d runs P ts H t x o up e i0) : ∃ i r y, Seen k d runs P ts t i x r ∧ H.ev i0 = .own t (t, i) 0 y := by
  cases h with
  | own hs ha he => exact ⟨_, _, _, hs, he⟩
  | sig hs ha hi he => exact ⟨_, _, _, hs, hi⟩
  | com hs ha hi he => exact ⟨_, _, _, hs, hi⟩
end Play
end Lachesis.SparseScores.Pf
