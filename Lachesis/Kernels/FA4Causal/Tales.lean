import Kernels.FA4Causal.Gate

/-! # The scheduler's words in an execution

What `Story` says of a thread's records, said of the records that have events; and what the first lines set up comes before it all.
-/

namespace Lachesis.FA4Causal
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

theorem later_take {t : Thread k} : ∀ {rs : List Rec} {s : State}, Prog.Later (env k d t) s rs → ∀ i, Prog.Later (env k d t) s (rs.take i)
  | rs, s, _, 0 => ⟨s, rfl⟩
  | [], s, h, i + 1 => h
  | r :: rs, s, ⟨z, s1, hv, hr⟩, i + 1 => by
    obtain ⟨z', h'⟩ := later_take ⟨z, hr⟩ i
    exact ⟨z', s1, hv, h'⟩

theorem items_ge {x : Item} : ∀ {F : List Entry} {m : Nat}, x ∈ items m F → m ≤ x.m
  | [], _, h => by cases h
  | a :: F, m, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact le_rfl
    · exact (Nat.le_add_right ..).trans (items_ge h)

/-- A plan begins with three broadcasts. -/
theorem plan_head (t : Thread k) : ∃ F, plan q runs t = ⟨⟨0, 0, 0, .shfl 22 (fun _ => adr 0) 0⟩, 0⟩ :: ⟨⟨0, 0, 1, .shfl 25 (fun _ => wp t) 0⟩, 1⟩ :: ⟨⟨0, 0, 2, .shfl 26 (fun _ => wp t) 0⟩, 2⟩ :: items 3 F :=
  ⟨_, rfl⟩

section
variable (V : View k d q pre runs H) {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State} (L : Lanes d q pre runs P Q ts F' z)
  {t u : Thread k} {i i' j k' m c w N : Nat} {r r' : Rec} {x : Item} {e e' : E} {y : Ev Loc}
include V L

/-- Who does more than a meeting has heard the first three rightly. -/
theorem begun (hC : Clean runs P Q H F' c N) (hN : 1 ≤ N) (hc : t.1.val = c) (hr : (runs t)[i]? = some r) (hev : H.ev e = .own t (t, i) k' y) (hy : Real r y) (hq : ¬Quiet r) : Begun t ((runs t).take (i + 1)) := by
  intro i1 m r1 j j' o ins hm hi hr1 hme
  have hi : i1 < i := by have := (List.length_take_le (i + 1) (runs t)); omega
  rw [List.getElem?_take_of_lt (by omega)] at hr1
  obtain ⟨F, hF⟩ := plan_head (q := q) (runs := runs) t
  by_cases h1 : i1 < (P t).length
  · have hr2 := List.getElem?_eq_getElem h1
    have hr3 := in_runs V L hr2
    rw [hr1] at hr3; cases hr3
    rcases (L t).path.at hr2 with ⟨-, hq, -⟩ | ⟨x, hx, -, hd, hok⟩
    · exact (hq.no_meet hme).elim
    · obtain ⟨st, a, b⟩ := Option.bind_eq_some_iff.1 hme
      have a := List.mem_of_getElem? a
      have b := List.mem_of_getElem? b
      obtain ⟨h2, h3, -⟩ := hd.meets a b
      cases h2
      have hR := (hok.1 st a o ins b).1
      refine ⟨?_, fun p o2 ho => ?_⟩
      · obtain ⟨o', h4, -, h5⟩ := hR 0
        refine ⟨o', h4, ?_⟩
        rw [hF] at hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact h5 _ rfl
        rcases List.mem_cons.1 hx with rfl | hx
        · exact h5 _ rfl
        rcases List.mem_cons.1 hx with rfl | hx
        · exact h5 _ rfl
        · have := items_ge hx; omega
      · obtain ⟨o', h4, h5, -⟩ := hR p
        rw [ho] at h4; cases h4
        rw [h3] at h5; exact (Option.some.inj h5).symm
  · exfalso
    rcases where_ V L hC hc hr hev hy with h | ⟨_, _, _, -, -, -, h, -⟩ | ⟨G, x, F2, h2, h3, -, hU, -⟩
    · exact hq h
    · omega
    · have h2' : (⟨⟨0, 0, 2, .shfl 26 (fun _ => wp t) 0⟩, 2⟩ : Item) ∈ G := by
        rw [hF] at h2
        rcases G with _ | ⟨g1, _ | ⟨g2, _ | ⟨g3, G⟩⟩⟩ <;> simp only [List.nil_append, List.cons_append, List.cons.injEq] at h2
        · obtain ⟨rfl, -⟩ := h2; simp [clock] at h3; omega
        · obtain ⟨-, rfl, -⟩ := h2; simp [clock] at h3; omega
        · obtain ⟨-, -, rfl, -⟩ := h2; simp [clock] at h3; omega
        · obtain ⟨-, -, rfl, -⟩ := h2; simp
      obtain ⟨i', r', h4, h5, h6⟩ := hU.done _ h2'
      obtain ⟨k1, j1, o1, ins1, h7⟩ := h6.shows rfl
      have := meets_mono (V.later t) (show i' < i1 by omega) (by rw [h5]; exact h7) (by rw [hr1]; exact hme)
      simp only at this; omega

/-- The story of a record that has an event. -/
theorem story_at (hC : Clean runs P Q H F' c N) (hN : 1 ≤ N) (hc : t.1.val = c) (hr : (runs t)[i]? = some r) (hev : H.ev e = .own t (t, i) k' y) (hy : Real r y) (hq : ¬Quiet r) (ht : Touches t.1 r) :
    Early t.1 r ∧ (∀ (i' : Nat) r', i' ≤ i → (runs t)[i']? = some r' → Early t.1 r') ∨ Story t.1 (wp t) (ln t) (runs t) i r ∧
      ∀ (i' : Nat), i' < i → round_ t.1 (runs t) i' = round_ t.1 (runs t) i → (∀ v v', r = arriveRec t.1 answered 16 v → (runs t)[i']? ≠ some (arriveRec t.1 answered 16 v')) ∧
        ∀ x u, r = askRec t.1 x u → (∀ x' u', (runs t)[i']? ≠ some (askRec t.1 x' u')) ∧ ∀ v v', (runs t)[i']? ≠ some (toldRec t.1 v v') := by
  have tk {i' : Nat} (h : i' ≤ i) : ((runs t).take (i + 1))[i']? = (runs t)[i']? := List.getElem?_take_of_lt (by omega)
  have rd {i' : Nat} (h : i' ≤ i) : round_ t.1 ((runs t).take (i + 1)) i' = round_ t.1 (runs t) i' := round_take (by omega)
  rcases stories V.set (later_take (V.later t) (i + 1)) (begun V L hC hN hc hr hev hy hq) ((tk le_rfl).trans hr) ht with ⟨h1, h2⟩ | ⟨⟨h1, h2, h3, h6, h4⟩, h5⟩
  · exact .inl ⟨h1, fun i' r' h h' => h2 i' r' h ((tk h).trans h')⟩
  · right
    rw [rd le_rfl] at h1 h2 h3 h6
    refine ⟨⟨h1, fun hw hn => ?_, fun hn => ?_, fun hn i' v v' hi hr' he => ?_, ?_⟩, fun i' hi he => ?_⟩
    · obtain ⟨i', v, u, hi, h, he⟩ := h2 hw hn; exact ⟨i', v, u, hi, (tk hi.le).symm.trans h, (rd hi.le).symm.trans he⟩
    · obtain ⟨i', v, u, hi, h, he⟩ := h3 hn; exact ⟨i', v, u, hi, (tk hi.le).symm.trans h, (rd hi.le).symm.trans he⟩
    · obtain ⟨i1, h7, h8, h9⟩ := h6 hn i' v v' hi ((tk hi.le).trans hr') ((rd hi.le).trans he)
      exact ⟨i1, h7, h8, (tk h8.le).symm.trans h9⟩
    · obtain ⟨i1, i2, r1, r2, h, h', h6, h7, h8⟩ := h4
      exact ⟨i1, i2, r1, r2, h, h', (tk (by omega)).symm.trans h6, (tk (by omega)).symm.trans h7, h8⟩
    · have := h5 i' hi (by rw [rd hi.le, rd le_rfl, he])
      rw [tk hi.le] at this; exact this
end

/-! ## What the events at the scheduler's words are -/

/-- The phases that a wait asks for in its round. -/
def Due (runs : Thread k → List Rec) (t : Thread k) (i o m : Nat) : Prop := (o = noted ∧ wp t = 14 ∧ m = round_ t.1 (runs t) i) ∨ (o = answered ∧ m = round_ t.1 (runs t) i + 1)

/-- Event `e` is one of record `i` of thread `t`, at the scheduler's words. -/
inductive Tale (H : Exec (ids (Thread k) Nat Nat Loc) E) (runs : Thread k → List Rec) (t : Thread k) (i : Nat) (e : E) : Prop
  | fresh {o : Nat} {n : MbCount} (ho : o = answered ∧ n.1 = 1 ∨ o = noted ∧ n.1 = 512) (hr : (runs t)[i]? = some ⟨[[.acc ⟨mb t.1 o, .fresh n⟩]], []⟩) (hev : H.ev e = .own t (t, i) 0 (.acc ⟨mb t.1 o, .fresh n⟩))
  | test {o m v u} (hd : Due runs t i o m) (hr : (runs t)[i]? = some (waitRec t.1 o m v u)) (hev : H.ev e = .own t (t, i) 0 (.acc ⟨mb t.1 o, .read (.strong .relaxed .cta) (.test (.parity (odd m))) v⟩))
  | wait {o m v u} (hd : Due runs t i o m) (hr : (runs t)[i]? = some (waitRec t.1 o m v u)) (hev : H.ev e = .own t (t, i) 1 (.acc ⟨mb t.1 o, .read (.strong .acquire .cta) (.wait (.parity (odd m))) u⟩))
  | pledge {v} (hw : wp t = 14) (hl : ln t = 0) (hr : (runs t)[i]? = some (arriveRec t.1 answered 16 v)) (hev : H.ev e = .own t (t, i) 0 (.acc ⟨mb t.1 answered, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 ((16 : Nat) : Int)) (some .ret) v⟩))
  | note {v} (hr : (runs t)[i]? = some (arriveRec t.1 noted 0 v)) (hev : H.ev e = .own t (t, i) 0 (.acc ⟨mb t.1 noted, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 ((0 : Nat) : Int)) (some .ret) v⟩))
  | told {v v' o u} (hr : (runs t)[i]? = some (toldRec t.1 v v')) (hev : H.ev e = .own t (t, i) 0 (.acc ⟨by_ t.1 o 8, .read .weak .ret u⟩)) (ho : o = answerAt ∨ o = answerAt + 8)
  | write {x u i0} (hw : wp t = 14) (hr : (runs t)[i]? = some (askRec t.1 x u)) (h0 : H.ev i0 = .own t (t, i) 0 (.issue (.tryCancel x))) (hev : H.ev e = .unit i0 ⟨by_ t.1 answerAt 16, .write .weak x⟩)
  | signal {x u i0} (hw : wp t = 14) (hr : (runs t)[i]? = some (askRec t.1 x u)) (h0 : H.ev i0 = .own t (t, i) 0 (.issue (.tryCancel x))) (hev : H.ev e = .unit i0 (.signal (mb t.1 answered) (.mb 0 (-16)) u))

/-- A thread's use of the words after the first lines, with what stands before it. -/
structure Behind (runs : Thread k → List Rec) (t : Thread k) (i : Nat) (r : Rec) : Prop extends Story t.1 (wp t) (ln t) (runs t) i r where
  once : ∀ (i' : Nat), i' < i → round_ t.1 (runs t) i' = round_ t.1 (runs t) i → (∀ v v', r = arriveRec t.1 answered 16 v → (runs t)[i']? ≠ some (arriveRec t.1 answered 16 v')) ∧
    ∀ x u, r = askRec t.1 x u → (∀ x' u', (runs t)[i']? ≠ some (askRec t.1 x' u')) ∧ ∀ v v', (runs t)[i']? ≠ some (toldRec t.1 v v')

theorem Quiet.no_touch {c : Nat} {r : Rec} (h : Quiet r) : ¬Touches c r := by
  obtain ⟨hu, h⟩ := h
  rintro (⟨st, hst, a, ha, l, hl, ht⟩ | ⟨u, hu', -⟩)
  · rcases h with h | ⟨st', h, hq⟩
    · rw [h] at hst; cases hst
    · rw [h, List.mem_singleton] at hst; subst hst
      have := hq _ ha
      obtain ⟨fp, op⟩ := a
      unfold QuietEv at this; split at this
      · rename_i e; cases e
        obtain ⟨v, -, j, -, e⟩ := this.2 l hl
        rcases ht with ⟨p, -, -, h⟩ | h <;> rw [e] at h <;> simp [sm_eq] at h
      · rename_i e; cases e
      · exact this
  · rw [hu] at hu'; cases hu'

section
variable (V : View k d q pre runs H) {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State} (L : Lanes d q pre runs P Q ts F' z)
  {t u : Thread k} {i i' j k' m c w N p : Nat} {r r' : Rec} {x : Item} {e e' : E} {y : Ev Loc}
include V L

/-- **Each event at the words is of one of a few kinds.** -/
theorem tale (hC : Clean runs P Q H F' c N) (hN : 1 ≤ N) (hi : ¬H.IsInit e) (ha : H.Writes e ∨ H.obj e ∨ H.blocks e ∨ ∃ t rr k' a, H.ev e = .own t rr k' (.acc a)) (hp : 2336 ≤ p ∧ p < 2368) (hl : H.In e (sm c p)) :
    ∃ (t : Thread k) (i : Nat) (r : Rec), t.1.val = c ∧ (runs t)[i]? = some r ∧ Tale H runs t i e ∧ ((Early t.1 r ∧ ∀ (i' : Nat) r', i' ≤ i → (runs t)[i']? = some r' → Early t.1 r') ∨ Behind runs t i r) := by
  have tk : Talk c (sm c p) := .inl ⟨p, hp.1, hp.2, rfl⟩
  cases hev : H.ev e with
  | init l v => exact (hi ⟨_, _, hev⟩).elim
  | own t rr k' y =>
    obtain ⟨a, rfl⟩ : ∃ a, y = .acc a := by
      rcases ha with ha | ha | ha | ⟨_, _, _, _, ha⟩
      · cases y <;> simp [Exec.Writes, Exec.acc?, hev] at ha ⊢
      · cases y <;> simp [Exec.obj, Exec.acc?, hev] at ha ⊢
      · cases y <;> simp [Exec.blocks, Exec.acc?, hev] at ha ⊢
      · rw [hev] at ha; cases ha; exact ⟨_, rfl⟩
    obtain ⟨i, r, rfl, hr, j, hj⟩ := V.of_own hev
    have hl' : sm c p ∈ a.fp := by simpa [Exec.In, Exec.fp, hev, Ev.fp] using hl
    obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hj
    have m1 := List.mem_of_getElem? h1
    have m2 := List.mem_of_getElem? h2
    have hc : t.1.val = c := (((V.home_rec hr).1 st m1 a m2 _ hl').1 _ _ _ _ (sm_eq c p)).symm
    subst hc
    have hT : Touches t.1 r := .inl ⟨st, m1, a, m2, _, hl', tk⟩
    have hS := story_at V L hC hN rfl hr hev (.inl ⟨a, rfl, _, hl', by simp [sm_eq]⟩) (fun h => h.no_touch hT) hT
    refine ⟨t, i, r, rfl, hr, ?_, hS.imp id fun h => ⟨h.1, h.2⟩⟩
    rcases hS with ⟨h | ⟨n, ⟨hn, rfl⟩ | ⟨hn, rfl⟩⟩ | ⟨rest, u, v, hu, ho, hrest⟩, -⟩ | ⟨⟨hk, -, -, -, -⟩, -⟩
    · exact (h hT).elim
    · rcases k' with _ | k' <;> rcases j with _ | j <;> simp at hj
      subst hj; exact .fresh (.inl ⟨rfl, hn⟩) hr hev
    · rcases k' with _ | k' <;> rcases j with _ | j <;> simp at hj
      subst hj; exact .fresh (.inr ⟨rfl, hn⟩) hr hev
    · rw [ho] at m1
      rcases List.mem_append.1 m1 with m1 | m1
      · exact (hrest st m1 a m2 _ hl' tk).elim
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at m1
        rcases m1 with rfl | rfl <;> (cases List.mem_singleton.1 m2; simp [sm_eq] at hl')
    · rcases hk with ⟨hw, v, u, rfl⟩ | ⟨hw, hl0, v, rfl⟩ | ⟨hw, x, u, rfl⟩ | ⟨v, u, rfl⟩ | ⟨v, v', rfl⟩ | ⟨v, rfl⟩
      · rcases k' with _ | _ | k' <;> rcases j with _ | j <;> simp [waitRec] at hj <;> subst hj
        · exact .test (.inl ⟨rfl, hw, rfl⟩) hr hev
        · exact .wait (.inl ⟨rfl, hw, rfl⟩) hr hev
      · rcases k' with _ | k' <;> rcases j with _ | j <;> simp [arriveRec] at hj; subst hj
        exact .pledge hw hl0 hr hev
      · rcases k' with _ | k' <;> rcases j with _ | j <;> simp [askRec] at hj
      · rcases k' with _ | _ | k' <;> rcases j with _ | j <;> simp [waitRec] at hj <;> subst hj
        · exact .test (.inr ⟨rfl, rfl⟩) hr hev
        · exact .wait (.inr ⟨rfl, rfl⟩) hr hev
      · rcases k' with _ | k' <;> rcases j with _ | _ | j <;> simp [toldRec] at hj <;> subst hj
        · exact .told hr hev (.inl rfl)
        · exact .told hr hev (.inr rfl)
      · rcases k' with _ | k' <;> rcases j with _ | j <;> simp [arriveRec] at hj; subst hj
        exact .note hr hev
  | unit i0 a =>
    obtain ⟨t, i, n, j, r, y, b0, h0, hr, hy, hb, hfp, h3, h4, h5, hwr, -⟩ := V.of_unit hev
    have hl' : sm c p ∈ b0.fp := by rw [← hfp]; simpa [Exec.In, Exec.fp, hev] using hl
    obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hb
    have m1 := List.mem_of_getElem? h1
    have m2 := List.mem_of_getElem? h2
    have hc : t.1.val = c := (((V.home_rec hr).2 st m1 _ m2 _ hl').1 _ _ _ _ (sm_eq c p)).symm
    subst hc
    have hbw : b0.op.writes = true := by
      rw [← hwr]
      rcases ha with ha | ha | ha | ⟨_, _, _, _, ha⟩
      · simpa [Exec.Writes, Exec.acc?, hev] using ha
      · obtain ⟨fp, op⟩ := a
        cases op with
        | read s q v => cases q; simp [Exec.obj, Exec.acc?, hev, Op.obj] at ha
        | _ => rfl
      · obtain ⟨fp, op⟩ := a
        cases op with
        | read s q v => cases q; simp [Exec.blocks, Exec.acc?, hev, Op.blocks] at ha
        | _ => rfl
      · rw [hev] at ha; cases ha
    have hT : Touches t.1 r := .inr ⟨st, m1, _, m2, hbw, _, hl', tk⟩
    have hS := story_at V L hC hN rfl hr h0 (.inr ⟨st, m1, _, m2, _, hl', by simp [sm_eq]⟩) (fun h => h.no_touch hT) hT
    refine ⟨t, i, r, rfl, hr, ?_, hS.imp id fun h => ⟨h.1, h.2⟩⟩
    have nil {r : Rec} (h : r.unit = []) (h1 : r.unit[n]? = some st) : False := by rw [h] at h1; cases h1
    rcases hS with ⟨h | ⟨n, ⟨hn, rfl⟩ | ⟨hn, rfl⟩⟩ | ⟨rest, u, v, hu, ho, hrest⟩, -⟩ | ⟨⟨hk, -, -, -, -⟩, -⟩
    · exact (h hT).elim
    · exact (nil rfl h1).elim
    · exact (nil rfl h1).elim
    · exact (nil hu h1).elim
    · rcases hk with ⟨hw, v, u, rfl⟩ | ⟨hw, hl0, v, rfl⟩ | ⟨hw, x, u, rfl⟩ | ⟨v, u, rfl⟩ | ⟨v, v', rfl⟩ | ⟨v, rfl⟩
      · exact (nil rfl h1).elim
      · exact (nil rfl h1).elim
      · obtain ⟨fp, op⟩ := a
        rcases n with _ | n <;> simp [askRec] at h1
        subst h1
        obtain rfl : y = .issue (.tryCancel x) := by simpa [askRec] using hy.symm
        rcases j with _ | _ | j <;> simp [Access.signal] at h2 <;> subst h2
        · obtain rfl := hfp; obtain rfl := h4 _ _ rfl
          exact .write hw hr h0 hev
        · obtain rfl := hfp; obtain rfl := h5 _ _ _ _ rfl
          exact .signal hw hr h0 hev
      · exact (nil rfl h1).elim
      · exact (nil rfl h1).elim
      · exact (nil rfl h1).elim
end
end Lachesis.FA4Causal
