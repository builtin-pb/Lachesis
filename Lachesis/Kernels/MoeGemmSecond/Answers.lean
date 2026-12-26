import Kernels.MoeGemmSecond.Least

/-! # The meetings, the rounds and barrier 8 let the first of their waits go -/

namespace Lachesis.MoeGemmSecond
open Front Exec Exec.Ring
open Flow (State)

variable {k : KLaunch} {d : KDecoded}

/-! ## The lanes of a warp have the same meetings -/

theorem no_only {e : Prop} [Decidable e] {xs : List Entry} {y : Entry} (hs : y.act.site.isSome) (hx : ∀ z ∈ xs, z.act.site = none) (h : y ∈ MoeGemmSecond.only e xs) : False := by
  unfold MoeGemmSecond.only at h; split at h
  · rw [hx y h] at hs; cases hs
  · cases h

theorem steps_ph {st : Nat → List Entry} (h : ∀ g, ∀ y ∈ st g, y.ph = 1) {n g : Nat} {y : Entry} (hy : y ∈ steps st n g) : y.ph = 1 := by
  obtain ⟨g', -, -, h'⟩ := mem_steps.1 hy; exact h g' y h'

/-- The end of a trace is every lane's. -/
theorem fin_all {k : KLaunch} {c w : Nat} {e : Prop} (e' : Prop) [Decidable e] [Decidable e'] {y : Entry} (hy : y ∈ prog k c w e) (hp : y.ph = 2) : y ∈ prog k c w e' := by
  unfold prog at hy ⊢
  rcases List.mem_append.1 hy with h | h
  · have := (bS w e y h).1; omega
  refine List.mem_append_right _ ?_
  unfold main at h ⊢
  simp only at h ⊢
  split at h
  · rw [ite_eq_left ‹_›]
    rcases List.mem_cons.1 h with h | h
    · subst h; cases hp
    refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
    rcases List.mem_append.1 h with h | h
    · unfold MoeGemmSecond.only at h; split at h
      · rcases List.mem_append.1 h with h | h
        · have := steps_ph (fun g y h => (b0 k c g y h).1) h; omega
        · split at h
          · obtain ⟨_, -, rfl⟩ := List.mem_map.1 h; cases hp
          · cases h
      · cases h
    · exact h
  rw [ite_eq_right ‹_›]
  split at h
  · rw [ite_eq_left ‹_›]
    split at h
    · rw [ite_eq_left ‹_›]
      rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · have := steps_ph (fun g y h => (b1 e g y h).1) h; omega
        · split at h
          · cases h
          · simp at h; subst h; cases hp
      · exact List.mem_append_right _ h
    · rw [ite_eq_right ‹_›]; exact h
  rw [ite_eq_right ‹_›]
  split at h
  · rw [ite_eq_left ‹_›]; exact h
  rw [ite_eq_right ‹_›]
  split at h
  · rw [ite_eq_left ‹_›]; exact h
  rw [ite_eq_right ‹_›]
  rcases List.mem_cons.1 h with h | h
  · subst h; cases hp
  rcases List.mem_append.1 h with h | h
  · have := steps_ph (fun g y h => (b3 k c w e g y h).1) h; omega
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ h)

/-- What meets is not one lane's alone. -/
theorem mem_other {k : KLaunch} {c w : Nat} {e : Prop} (e' : Prop) [Decidable e] [Decidable e'] {y : Entry} (hy : y ∈ prog k c w e) (hs : y.act.site.isSome) : y ∈ prog k c w e' := by
  cases has k c w e hy with
  | start h =>
    refine List.mem_append_left _ ?_
    unfold start at h ⊢
    simp only [List.mem_append] at h ⊢
    rcases h with ((h | h) | h) | h
    · exact .inl (.inl (.inl h))
    · refine .inl (.inl (.inr ?_))
      split at h
      · rw [List.mem_cons] at h
        rcases h with h | h
        · rw [h, ite_eq_left ‹_›]; exact List.mem_cons_self
        · refine (no_only hs (fun z hz => ?_) h).elim
          rcases List.mem_append.1 hz with hz | hz
          · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hz; rfl
          · simp at hz; subst hz; rfl
      · cases h
    · exact .inl (.inr h)
    · exact .inr h
  | elect hw h =>
    subst hw; subst h
    exact List.mem_append_right _ (by unfold main; exact List.mem_cons_self)
  | step0 hw he hg h =>
    have := (b0 k c _ y h).2
    split at this <;> first | (rename_i h; rw [h] at hs; cases hs) | exact this.elim
  | drain0 _ _ _ _ h | drain1 _ _ _ h | ptr _ h => subst h; cases hs
  | @step1 hw hc g hg h =>
    refine in1 k c w e' hw hc hg ?_
    unfold step1 step1b at h ⊢
    simp only [List.mem_append] at h ⊢
    rcases h with h | ((((((h | h) | h) | h) | h) | h) | h) | h
    · exact .inl h
    · exact .inr (.inl (.inl (.inl (.inl (.inl (.inl (.inl h)))))))
    · split at h
      · exact (no_only hs (by simp [Act.site]) h).elim
      · cases h
    · exact .inr (.inl (.inl (.inl (.inl (.inl (.inr h))))))
    · exact (no_only hs (by simp [Act.site]) h).elim
    · exact .inr (.inl (.inl (.inl (.inr h))))
    · exact (no_only hs (by simp [Act.site]) h).elim
    · refine .inr (.inl (.inr ?_))
      split at h
      · rw [List.mem_cons] at h
        rcases h with h | h
        · rw [h, ite_eq_left ‹_›]; exact List.mem_cons_self
        · exact (no_only hs (by simp [Act.site]) h).elim
      · cases h
    · exact .inr (.inr h)
  | step2 hw hg h => exact in2 k c w e' hw hg h
  | @step3 hw r hr h =>
    refine in3 k c w e' hw hr ?_
    unfold step3 at h ⊢
    simp only [List.mem_append] at h ⊢
    rcases h with (h | h) | h
    · exact .inl (.inl h)
    · refine .inl (.inr ?_)
      split at h
      · rw [List.mem_cons] at h
        rcases h with h | h
        · have hw4 : w = 4 := ‹_›
          rw [ite_eq_left hw4]; subst hw4; rw [h]; exact List.mem_cons_self
        · exact (no_only hs (by simp [Act.site]) h).elim
      · cases h
    · exact .inr h
  | fin h => exact fin_all e' hy (bF _ _ y h).1

theorem mem_mate {t u : Thread k} {x : Entry} (hx : x ∈ plan t) (hs : x.act.site.isSome) (hc : u.1 = t.1) (hw : wp u = wp t) : x ∈ plan u := by
  unfold plan; rw [hc, hw]; exact mem_other _ hx hs

theorem sub_hand {j n m : Nat} {s : Strength Rd} {q : Cmp} {b b' : Bool} {v : Val} : sub j (.read s (.wait (.cmp q n b m b')) v) ≤ 4 := by cases q <;> first | (change 3 ≤ 4; omega) | (change (if j = 4 then 2 else 4) ≤ 4; split <;> omega)

/-! ## Counted words -/

/-- A counted word holds the number of its arrivals last. -/
theorem counted_last {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {l : Loc} (hC : H.Counted l) (hH : H.Admitted) {w0 : E} (hw0 : H.IsInit w0) (hl0 : H.In w0 l) {A : Finset E} (hA : ∀ a, a ∈ A ↔ H.Arrival l a) :
    (∃ w, H.Writes w ∧ H.In w l ∧ ∀ w', H.Writes w' → H.In w' l → ¬H.co w w') ∧ ∀ w, H.Writes w → H.In w l → (∀ w', H.Writes w' → H.In w' l → ¬H.co w w') → H.wv w = .arrived A.card := by
  classical
  have hw : ∀ x, H.Writes x → H.In x l → H.IsInit x ∨ x ∈ A := fun x hx hl => (hC.writes hx hl).imp_right (hA x).2
  have harr : ∀ x ∈ A, ∃ t r k s u, H.ev x = .own t r k (.acc ⟨[l], .rmw s .rendezvousArrive none u⟩) := fun x hx => (hA x).1 hx
  have hcnt := bar_count hH (fun x l' h1 h2 => hC.one h1 h2) hw harr hC.init
  have hev : ∀ x ∈ A, H.Writes x ∧ H.In x l ∧ ¬H.IsInit x := fun x hx => by
    obtain ⟨t, r, k, s, u, he⟩ := harr x hx
    exact ⟨by simp [Exec.Writes, Exec.acc?, he, Op.writes], by simp [Exec.In, Exec.fp, he, Ev.fp], not_init_own he⟩
  refine ⟨last_write hH hw (fun x hx => ⟨(hev x hx).1, (hev x hx).2.1⟩) hw0 hl0, fun w hww hwl hlast => ?_⟩
  rcases hw w hww hwl with hi | ha
  · have hA0 : A = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun x hx => by
      obtain ⟨hwx, hlx, hix⟩ := hev x hx
      exact hlast x hwx hlx (hH.wf.co_init w x hi hwx ⟨l, hwl, hlx⟩ fun e => by subst e; exact hix hi)
    rw [hA0, hC.init w hi hwl]; rfl
  · rw [hcnt w ha]
    have hf : A.filter (H.co · w) = A.erase w := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hx, hco⟩; exact ⟨fun e => by subst e; exact hH.wf.co_irrefl _ hco, hx⟩
      · rintro ⟨hne, hx⟩
        obtain ⟨hwx, hlx, -⟩ := hev x hx
        exact ⟨hx, (hH.wf.co_total x w hwx hww ⟨l, hlx, hwl⟩ hne).resolve_right (hlast x hwx hlx)⟩
    rw [hf, Finset.card_erase_of_mem ha]
    have := Finset.card_pos.2 ⟨w, ha⟩
    congr 1; omega

namespace Hang
variable {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {D : E → Prop} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
  (A : Hang k d runs G D P Q ts F' z) {H : Exec (ids (Thread k) Nat Nat Loc) {e // D e}} (hp : G.RestrictsTo D H) (hH : H.Admitted)
  {t u : Thread k} {i i' j j' m n : Nat} {x x' y : Entry} {b e : E} {v : Ev Loc} {acc : Access Loc Empty .thread}
include A

/-- An entry's wait comes after its arrival. -/
theorem halt_late (h : Halt k d runs G D P ts F' t x i j acc b) (hs : x.act.site.isSome) : x.act.at_ < j := by
  rcases h.what with ⟨r, m, -, -, ha⟩ | ⟨-, hj, -⟩
  · have hb := h.blocks
    generalize x.act = a at ha hs
    cases ha <;> first | (cases hb; done) | (cases hs; done) | (simp only [Act.at_]; omega) | exact Nat.lt_succ_self _
  · omega

variable (hb : G.WaitsAt D b) (hmin : ∀ b', G.WaitsAt D b' → rk k d runs P ts F' G b ≤ rk k d runs P ts F' G b')
include hp hH hb hmin

/-- **At a meeting that is not later, every lane has come.** -/
theorem all_come (hx : x ∈ plan t) (hs : x.act.site.isSome) (hr : 8 * tau k t.1 (wp t) x ≤ rk k d runs P ts F' G b) (hc : u.1 = t.1) (hw : wp u = wp t) : Warp.Early G D u (.meet t.1 (wp t) full x.m) := by
  have hxu := mem_mate hx hs hc hw
  have hat : x.act.at_ ≤ 1 := by unfold Act.at_; split <;> omega
  rcases A.reach hp hH hb hmin hxu (by rw [hc, hw]; exact hr) with ⟨i, r, h1, h2⟩ | ⟨i, j, acc, b', h1, -⟩
  · obtain ⟨s, v, hv⟩ := Did.comes h1.is hs
    obtain ⟨e, he⟩ := A.he.own_event (t := u) (i := i) (k := x.act.at_) (j := 1) (x := .acc ⟨[.meet u.1 (wp u) full x.m], .rmw s .rendezvousArrive none v⟩) (by simp only [ownAt, A.in_runs h1.rec_, Option.bind_some]; exact hv)
    rw [hc, hw] at he
    exact ⟨e, _, _, s, v, h2 _ _ _ he, hat, he⟩
  · obtain ⟨a, s, v, h3, h4⟩ := h1.come hs (A.halt_late h1 hs)
    rw [hc, hw] at h4
    exact ⟨a, _, _, s, v, h3, hat, h4⟩

/-- A warp's meeting. -/
theorem meet_goes (h : Halt k d runs G D P ts F' t x i j ⟨[.meet t.1 (wp t) full x.m], .read s (.wait (.reached 32)) w⟩ b) (hs : x.act.site.isSome) : G.AnswersLast H b := by
  refine Warp.answer A.set.apart A.isRuns A.he A.hh hp hH h.ev (fun u hc hw _ => A.all_come hp hH hb hmin (A.came_mem h.came) hs ?_ hc hw) (.inl (A.set.peers t).symm)
  rw [A.rk_halt h]; omega

omit hp hH hb hmin in
/-- The lane that allocates comes to its meeting once more, before it waits for that. -/
theorem again {rc : Rec} {q : Nat} (hs : Seen k d runs P ts u i x rc) (hq : x.act = .alloc q) (h0 : ln u = 0) : ∃ (j9 : Nat) (v : Val), 1 < j9 ∧ (rc.own[j9]?).bind (·[0]?) = some (Ev.acc ⟨[Loc.meet u.1 (wp u) full x.m], .rmw .weak .rendezvousArrive none v⟩) ∧
    ∀ (j m : Nat) (w : Val), (rc.own[j]?).bind (·[m]?) = some (Ev.acc ⟨[Loc.meet u.1 (wp u) full x.m], .read .weak (.wait (.reached 33)) w⟩) → j9 < j := by
  have hd := hs.is
  unfold Is at hd; rw [hq] at hd
  cases hd with
  | allocLane hl => exact (hl h0).elim
  | @allocEven _ _ _ _ x9 _ _ _ _ blk =>
    cases blk
    · refine ⟨7, x9, by decide, rfl, fun j m w h => ?_⟩
      rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> rcases m with _ | _ | m <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at h ⊢
    · refine ⟨8, x9, by decide, rfl, fun j m w h => ?_⟩
      rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> rcases m with _ | _ | m <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at h ⊢
  | @allocOdd _ _ _ x9 _ _ =>
    refine ⟨5, x9, by decide, rfl, fun j m w h => ?_⟩
    rcases j with _ | _ | _ | _ | _ | _ | j <;> rcases m with _ | _ | m <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at h ⊢

/-- The end of an allocation. -/
theorem last_goes {q : Nat} {w : Val} (h : Halt k d runs G D P ts F' t x i j ⟨[.meet t.1 (wp t) full x.m], .read .weak (.wait (.reached 33)) w⟩ b) (hq : x.act = .alloc q) : G.AnswersLast H b := by
  have hs : x.act.site.isSome := by rw [hq]; rfl
  have hr : rk k d runs P ts F' G b = 8 * tau k t.1 (wp t) x + 5 := A.rk_halt h
  refine Warp.answer A.set.apart A.isRuns A.he A.hh hp hH h.ev (fun u hc hw _ => A.all_come hp hH hb hmin (A.came_mem h.came) hs (by omega) hc hw) (.inr ⟨by rw [A.set.peers t], ?_⟩)
  have h8 := A.wp8 t
  let u : Thread k := (t.1, ⟨32 * wp t, by rw [A.set.nthreads]; omega⟩)
  have hw : wp u = wp t := by change 32 * wp t / 32 = wp t; omega
  have h0 : ln u = 0 := by change 32 * wp t % 32 = 0; omega
  have hxu := mem_mate (A.came_mem h.came) hs (u := u) rfl hw
  have fin {i j9 : Nat} {rc : Rec} {v : Val} (hs' : Seen k d runs P ts u i x rc) (h9 : 1 < j9) (hv : (rc.own[j9]?).bind (·[0]?) = some (Ev.acc ⟨[Loc.meet u.1 (wp u) full x.m], .rmw .weak .rendezvousArrive none v⟩)) (hd : ∀ e v, G.ev e = .own u (u, i) j9 v → D e) : Warp.Extra G D (.meet t.1 (t.2.val / 32) full x.m) := by
    obtain ⟨e, he⟩ := A.he.own_event (t := u) (i := i) (k := j9) (j := 0) (by simp only [ownAt, A.in_runs hs'.rec_, Option.bind_some]; exact hv)
    refine ⟨e, u, (u, i), j9, .weak, v, hd _ _ he, h9, ?_⟩
    rw [hw] at he; exact he
  rcases A.reach hp hH hb hmin hxu (by rw [hw]; change 8 * tau k t.1 (wp t) x ≤ _; omega) with ⟨i', r, h1, h2⟩ | ⟨i', j', acc, b', h1, h2⟩
  · obtain ⟨j9, v, h9, hv, -⟩ := A.again h1 hq h0
    exact fin h1 h9 hv fun e v he => h2 _ _ _ he
  · have h3 : 5 ≤ sub j' acc.op := by rw [hr, hw] at h2; change 8 * tau k t.1 (wp t) x + 5 ≤ 8 * tau k t.1 (wp t) x + _ at h2; omega
    rcases h1.what with ⟨r, m, hs', hm, ha⟩ | ⟨-, -, s, v, rfl⟩
    · obtain ⟨j9, v, h9, hv, hlt⟩ := A.again hs' hq h0
      have : ∃ w, acc = ⟨[.meet u.1 (wp u) full x.m], .read .weak (.wait (.reached 33)) w⟩ := by
        have hbl := h1.blocks
        rw [hq] at ha
        cases ha <;> first | exact ⟨_, rfl⟩ | (cases hbl; done) | (exfalso; simp [sub] at h3; done) | (exfalso; have := h3.trans sub_hand; omega)
      obtain ⟨w', rfl⟩ := this
      exact fin hs' h9 hv fun e v he => A.done_before h1.waits h1.ev he (.inr ⟨rfl, hlt _ _ _ hm⟩)
    · simp [sub] at h3

/-- A round of the pair. -/
theorem round_goes {w : Val} (h : Halt k d runs G D P ts F' t x i j ⟨[.cround (ld t.1) n], .read s (.wait (.reached 512)) w⟩ b) {q : Nat} (hq : x.act = .clu none q n) : G.AnswersLast H b := by
  classical
  have W := A.play hp hH
  have hr : rk k d runs P ts F' G b = 8 * tau k t.1 (wp t) x + 5 := A.rk_halt h
  have hcl := clu_at _ _ _ _ (A.came_mem h.came)
  unfold Cl at hcl; rw [hq] at hcl; simp only at hcl
  have hC := W.round_counted (ld t.1) n
  have hct := A.set.cta t
  -- an arrival of each thread of the pair
  have come (u : Thread k) (hu : ld u.1 = ld t.1) : ∃ (a : {e // D e}) (r : Thread k × Nat) (j : Nat) (s : Strength (Rd × Wr)) (v : Val), H.ev a = .own u r j (.acc ⟨[.cround (ld t.1) n], .rmw s .rendezvousArrive none v⟩) := by
    obtain ⟨y, hy, ⟨o, p, hya⟩, hlt⟩ : ∃ y ∈ plan u, (∃ o p, y.act = .clu (some o) p n) ∧ tau k u.1 (wp u) y < tau k t.1 (wp t) x := by
      have hits : its k u.1 = its k t.1 := W.its_ld hu
      rcases hcl with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
      · exact ⟨⟨0, 0, 0, .clu (some .relaxed) 8 0⟩, by unfold plan prog start; simp, ⟨_, _, rfl⟩, by unfold tau; simp [h1, h2]⟩
      · obtain ⟨⟨y, hy, ⟨p, hp⟩, h3, h4⟩, -⟩ := has_round k u.1 (wp u) (ln u = Elected k u.1 (wp u)) 1 (.inl rfl)
        exact ⟨y, hy, ⟨_, p, hp⟩, by unfold tau; simp [h1, h2, h3, h4]⟩
      · obtain ⟨⟨y, hy, ⟨p, hp⟩, h3, h4⟩, -⟩ := has_round k u.1 (wp u) (ln u = Elected k u.1 (wp u)) 2 (.inr rfl)
        exact ⟨y, hy, ⟨_, p, hp⟩, by unfold tau; simp [h1, h2, h3, h4, hits]⟩
    obtain ⟨i', r, h1, h2⟩ := A.past_ hb hmin hp hH hy (by omega)
    have hd := h1.is
    unfold Is at hd; rw [hya] at hd
    obtain ⟨v, hv⟩ : ∃ v, (r.own[2]?).bind (·[0]?) = some (Ev.acc ⟨[.cround (ld u.1) n], .rmw (.strong (.relaxed, o) .cluster) .rendezvousArrive none v⟩) := by cases hd; exact ⟨_, rfl⟩
    obtain ⟨e, he⟩ := A.he.own_event (t := u) (i := i') (k := 2) (j := 0) (by simp only [ownAt, A.in_runs h1.rec_, Option.bind_some]; exact hv)
    rw [hu] at he
    exact ⟨⟨e, h2 _ _ _ he⟩, _, _, _, v, (ev_iff hp _).2 he⟩
  let F := (Exec.Counted.finite W.he (.cround (ld t.1) n)).toFinset
  have hF : ∀ a, a ∈ F ↔ H.Arrival (.cround (ld t.1) n) a := by simp [F]
  have hcard : 512 ≤ F.card := by
    have hnt := A.set.nthreads; have hnc := A.set.nctas
    let th (q : Fin 512) : Thread k := (⟨ld t.1 + q.val / 256, by have := q.isLt; unfold ld; omega⟩, ⟨q.val % 256, by omega⟩)
    have hth (q : Fin 512) : ld (th q).1 = ld t.1 := by have := q.isLt; change ld (ld t.1 + q.val / 256) = _; unfold ld; omega
    choose f r j s v hf using fun q => come (th q) (hth q)
    have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := F) f (fun q _ => (hF _).2 ⟨_, _, _, _, _, hf q⟩) (fun q _ q' _ hqq => by
      have h1 := hf q; have h2 := hf q'
      rw [hqq] at h1
      have h3 := (Event.own.inj (h1.symm.trans h2)).1
      have h4 : ld t.1 + q.val / 256 = ld t.1 + q'.val / 256 := congrArg (fun u : Thread k => u.1.val) h3
      have h5 : q.val % 256 = q'.val % 256 := congrArg (fun u : Thread k => u.2.val) h3
      exact Fin.ext (by omega))
    simpa using this
  obtain ⟨w0, hw0⟩ := A.he.initial (.cround (ld t.1) n)
  have hd0 : D w0 := A.hh.1 w0 ⟨_, _, hw0⟩
  obtain ⟨⟨wl, h1, h2, h3⟩, hval⟩ := counted_last hC hH (w0 := ⟨w0, hd0⟩) ((hp.IsInit _).2 ⟨_, _, hw0⟩) ((hp.In _ _).2 (by simp [Exec.In, Exec.fp, hw0])) hF
  refine ⟨.arrived F.card, rfl, ⟨wl, _, by simp [Exec.In, Exec.fp, h.ev, Ev.fp], h1, h2, h3⟩, fun w' l' hbl hw1 hw2 hw3 => ?_, by simp [Exec.acc?, h.ev, Op.mapR, Op.withVal, Op.answers, Cond.eval, hcard]⟩
  obtain rfl : l' = .cround (ld t.1) n := by simpa [Exec.In, Exec.fp, h.ev, Ev.fp] using hbl
  exact hval w' hw1 hw2 hw3

/-- Barrier 8. -/
theorem eight_goes {v : Val} (h : Halt k d runs G D P ts F' t x i 3 ⟨[.bar t.1 8], .read (.strong .acquire .cta) (.wait (.past n)) v⟩ b) {l : Nat} (ha : x.act = .bar8 l) {rc : Rec} (hs : Seen k d runs P ts t i x rc) (hm : (rc.own[3]?).bind (·[m]?) = some (Ev.acc ⟨[.bar t.1 8], .read (.strong .acquire .cta) (.wait (.past n)) v⟩)) : G.AnswersLast H b := by
  have W := A.play hp hH
  have hr : rk k d runs P ts F' G b = 8 * tau k t.1 (wp t) x + 1 := A.rk_halt h
  obtain ⟨hw, hph, N, hN, hn⟩ := W.eight_entry hs ha
  obtain ⟨u0, v0, h2, h3⟩ := W.eight_rec hs ha
  have hnu : n = u0.phase := by rw [h3] at hm; rcases m with _ | m <;> simp at hm; exact hm.1.symm
  obtain ⟨a, hea⟩ := A.he.own_event (t := t) (i := i) (k := 2) (j := 0) (x := barA t.1 u0) (by simp only [ownAt, A.in_runs hs.rec_, Option.bind_some, h2]; rfl)
  have hda := A.done_before hb h.ev hea (.inr ⟨rfl, by decide⟩)
  have Da : Do k d runs P ts H t x i 2 (barA t.1 u0) ⟨a, hda⟩ := ⟨⟨_, hs⟩, (ev_iff hp _).2 hea⟩
  have harr : (eightP k d runs P ts H).arr t.1 N (t.2.val - 128) ⟨a, hda⟩ := ⟨t, x, i, u0, rfl, hw, hph, hn, rfl, ⟨l, ha⟩, Da⟩
  obtain ⟨z0, hz⟩ := W.eight_word (e := ⟨a, hda⟩) (c := t.1) (by simp [Exec.In, Exec.fp, Da.ev, Ev.fp]) (not_init_own Da.ev)
  refine Plan.Rules.bar_answer W.eight_rules hH hz rfl (fun l => ?_) harr ⟨t, (t, i), 3, [.bar t.1 8], .cta, v, ?_⟩ fun p hp128 => ?_
  · have := hz.arr _ ⟨_, _, harr⟩ l
    rw [← this]; simp [Exec.In, Exec.fp, Da.ev, h.ev, Ev.fp]
  · rw [h.ev, hnu]; simp [Exec.rv, acc?, Da.ev, Op.mapR, Op.rv?]
  · change p < 128 at hp128
    let u : Thread k := (t.1, ⟨128 + p, by rw [A.set.nthreads]; omega⟩)
    have hwu : 3 < wp u := by change 3 < (128 + p) / 32; omega
    obtain ⟨y, hy, ⟨l', hya⟩, h4, h5⟩ := W.eight_plan (t := u) (N := N) hwu hN
    have htau : tau k u.1 (wp u) y = tau k t.1 (wp t) x := by
      unfold tau; rw [h4, h5, hph, hn]; simp only [show ¬wp u ≤ 2 by omega, show ¬wp t ≤ 2 by omega, ↓reduceIte, one_ne_zero]
    have fin {i : Nat} {r : Rec} (hs' : Seen k d runs P ts u i y r) (hd : ∀ e v, G.ev e = .own u (u, i) 2 v → D e) : ∃ a, (eightP k d runs P ts H).arr t.1 N p a := by
      obtain ⟨u1, v1, g2, -⟩ := W.eight_rec hs' hya
      obtain ⟨e, he⟩ := A.he.own_event (t := u) (i := i) (k := 2) (j := 0) (x := barA u.1 u1) (by simp only [ownAt, A.in_runs hs'.rec_, Option.bind_some, g2]; rfl)
      exact ⟨⟨e, hd _ _ he⟩, u, y, i, u1, rfl, hwu, h4, h5, by change p = 128 + p - 128; omega, ⟨l', hya⟩, ⟨_, hs'⟩, (ev_iff hp _).2 he⟩
    rcases A.reach hp hH hb hmin hy (by rw [htau]; omega) with ⟨i', r, h1, h2⟩ | ⟨i', j', acc, b', h1, h2⟩
    · exact fin h1 fun e v he => h2 _ _ _ he
    · have h3' : 1 ≤ sub j' acc.op := by omega
      rcases h1.what with ⟨r, m, hs', hm, ha'⟩ | ⟨-, -, s, v, rfl⟩
      · have hj : j' = 3 := by
          have hbl := h1.blocks
          rw [hya] at ha'
          cases ha' <;> first | rfl | (cases hbl; done) | (exfalso; simp [sub] at h3'; done)
        subst hj
        exact fin hs' fun e v he => A.done_before h1.waits h1.ev he (.inr ⟨rfl, by decide⟩)
      · simp [sub] at h3'
end Hang
end Lachesis.MoeGemmSecond
