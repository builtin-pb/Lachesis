import Kernels.FA4Causal.Tales
import Kernels.FA4Causal.Each

/-! # The scheduler's words are set up before all else

Barrier 0 is met twice in the first lines; between the two warp 0 sets the words up.
-/

namespace Lachesis.FA4Causal
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

theorem early_forms {c : Nat} : (∀ m v u, ¬Early c (waitRec c answered m v u)) ∧ (∀ m v u, ¬Early c (waitRec c noted m v u)) ∧ (∀ v, ¬Early c (arriveRec c answered 16 v)) ∧ (∀ v, ¬Early c (arriveRec c noted 0 v)) ∧ (∀ x u, ¬Early c (askRec c x u)) ∧ ∀ v v', ¬Early c (toldRec c v v') := by
  have tk {o : Nat} (h : 2336 ≤ o ∧ o < 2368) : Talk c (sm c o) := .inl ⟨o, h.1, h.2, rfl⟩
  have w {o m v u} (h : 2336 ≤ o ∧ o < 2368) : ¬Early c (waitRec c o m v u) := by
    rintro (h' | ⟨n, ⟨-, h'⟩ | ⟨-, h'⟩⟩ | ⟨rest, u', v', -, h', -⟩)
    · exact h' (.inl ⟨_, .head _, _, .head _, sm c o, mem_mb.2 (by omega), tk h⟩)
    · simp [waitRec] at h'
    · simp [waitRec] at h'
    · have h1 := congrArg List.length h'
      rcases rest with _ | ⟨_, rest⟩
      · simp [waitRec] at h'
      · simp [waitRec] at h1
  have a {o tx v} (h : 2336 ≤ o ∧ o < 2368) : ¬Early c (arriveRec c o tx v) := by
    rintro (h' | ⟨n, ⟨-, h'⟩ | ⟨-, h'⟩⟩ | ⟨rest, u', v', -, h', -⟩)
    · exact h' (.inl ⟨_, .head _, _, .head _, sm c o, mem_mb.2 (by omega), tk h⟩)
    · simp [arriveRec] at h'
    · simp [arriveRec] at h'
    · have h1 := congrArg List.length h'
      simp [arriveRec] at h1
  refine ⟨fun _ _ _ => w (by decide), fun _ _ _ => w (by decide), fun _ => a (by decide), fun _ => a (by decide), fun x u => ?_, fun v v' => ?_⟩
  · rintro (h' | ⟨n, ⟨-, h'⟩ | ⟨-, h'⟩⟩ | ⟨rest, u', v', -, h', -⟩)
    · exact h' (.inr ⟨_, .head _, _, .tail _ (.head _), rfl, sm c answered, mem_mb.2 (by omega), tk (by decide)⟩)
    · simp [askRec] at h'
    · simp [askRec] at h'
    · have h1 := congrArg List.length h'
      simp [askRec] at h1
  · rintro (h' | ⟨n, ⟨-, h'⟩ | ⟨-, h'⟩⟩ | ⟨rest, u', v', -, h', -⟩)
    · exact h' (.inl ⟨_, .head _, _, .head _, sm c answerAt, mem_by.2 ⟨_, rfl, le_rfl, by omega⟩, tk (by decide)⟩)
    · simp [toldRec] at h'
    · simp [toldRec] at h'
    · have h1 := congrArg List.length h'
      simp [toldRec] at h1

/-- An entry of a trace before another of it stands in what the thread has done before that. -/
theorem mem_before {t : Thread k} (h : Setup k d q) {G F : List Item} {x y : Item} (e : plan q runs t = G ++ x :: F) (hy : y ∈ plan q runs t) (hlt : y.toEntry.lt x.toEntry) : y ∈ G := by
  have ha := asc (k := k) (q := q) (c := t.1) (W := world runs t.1) (l := ln t) (h.wp_lt t)
  rw [(items_split e).1, List.pairwise_append] at ha
  have ir {x : Entry} : ¬x.lt x := by unfold Entry.lt; omega
  have tr {x y : Entry} (h : x.lt y) (h' : y.lt x) : False := by unfold Entry.lt at h h'; omega
  rw [e] at hy
  rcases List.mem_append.1 hy with hy | hy
  · exact hy
  · rcases List.mem_cons.1 hy with rfl | hy
    · exact (ir hlt).elim
    · exact (tr hlt ((List.pairwise_cons.1 ha.2.1).1 _ (List.mem_map_of_mem hy))).elim
theorem before_lt {t : Thread k} (h : Setup k d q) {G F : List Item} {x y : Item} (e : plan q runs t = G ++ x :: F) (hy : y ∈ G) : y.toEntry.lt x.toEntry := by
  have ha := asc (k := k) (q := q) (c := t.1) (W := world runs t.1) (l := ln t) (h.wp_lt t)
  rw [(items_split e).1, List.pairwise_append] at ha
  exact ha.2.2 _ (List.mem_map_of_mem hy) _ (.head _)

theorem entry_mem {t : Thread k} {x : Item} (h : x ∈ plan q runs t) : x.toEntry ∈ prog k q t.1 (world runs t.1) (wp t) (ln t) := (of_items h).1
theorem item_mem {F : List Entry} {x : Entry} (h : x ∈ F) : ∀ m, ∃ m', (⟨x, m'⟩ : Item) ∈ items m F := by
  induction F with
  | nil => cases h
  | cons a F ih =>
    intro m
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨m, .head _⟩
    · obtain ⟨m', h'⟩ := ih h (m + a.act.meets); exact ⟨m', .tail _ h'⟩

theorem mem_cells {c : Nat} {l : Loc} (h : l ∈ cells c) : ∃ r n, l = .cell c r n := by
  unfold cells at h; simp only [List.mem_flatMap, List.mem_map] at h
  obtain ⟨r, -, n, -, h⟩ := h; exact ⟨r, n, h.symm⟩

/-- What meets a barrier of the block is that barrier's entry. -/
theorem Did.at_bar {c w l m : Nat} {a : Act} {r : Rec} {b : BarId} (h : Did k q c w l m a r) (hA : AtBar c b r) : ∃ s n w', a = .bar s b n w' := by
  have nb {o n : Nat} : Loc.bar c b ∉ by_ c o n := by rw [mem_by]; rintro ⟨_, h, -⟩; simp [sm_eq] at h
  obtain ⟨st, hst, x, hx, hl⟩ := hA
  have nm {site arg : Nat} {ord : Bool} {told : Told} (hs : st ∈ met c w m site arg ord told) : False := by
    simp only [met, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp at hx <;> subst hx <;> simp at hl
  cases h with
  | @bar site b' n waits told u v =>
    rcases List.mem_append.1 hst with hst | hst
    · rcases List.mem_append.1 hst with hst | hst
      · exact (nm hst).elim
      · rw [List.mem_singleton.1 hst] at hx; cases List.mem_singleton.1 hx
        cases List.mem_singleton.1 hl; exact ⟨_, _, _, rfl⟩
    · split at hst
      · rw [List.mem_singleton.1 hst] at hx; cases List.mem_singleton.1 hx
        cases List.mem_singleton.1 hl; exact ⟨_, _, _, rfl⟩
      · cases hst
  | shfl | elect | wbar | vote => exact (nm hst).elim
  | tcld | tcst =>
    rcases List.mem_cons.1 hst with rfl | hst
    · simp at hx
    · exact (nm hst).elim
  | allocLead hl0 hb =>
    rcases List.mem_append.1 hst with hst | hst
    · exact (nm hst).elim
    · simp only [allocAgain, allocLast, List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl | rfl | rfl | rfl <;> (rw [List.mem_singleton] at hx; cases hx)
      · simp at hl
      · obtain ⟨_, _, hl⟩ := mem_cells hl; cases hl
      · exact (nb hl).elim
      · simp at hl
      · simp at hl
  | regs | tcwait | allocLane =>
    rcases List.mem_append.1 hst with hst | hst
    · exact (nm hst).elim
    · simp only [allocLast, List.mem_cons, List.not_mem_nil, or_false] at hst
      subst hst; rw [List.mem_singleton] at hx; cases hx <;> simp at hl
  | relinq | dealloc =>
    rcases List.mem_append.1 hst with hst | hst
    · exact (nm hst).elim
    · split at hst
      · rw [List.mem_singleton] at hst; subst hst
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        first
          | (cases hx; simp at hl; done)
          | (rcases hx with hx | hx <;> cases hx
             · simp at hl
             · obtain ⟨_, _, hl⟩ := mem_cells hl; cases hl)
      · cases hst
  | stv hv =>
    rw [List.mem_singleton] at hst; subst hst
    obtain ⟨⟨_, _⟩, -, hx⟩ := List.mem_map.1 hx
    cases hx; exact (nb hl).elim
  | stl hg =>
    rw [List.mem_singleton] at hst; subst hst; rw [List.mem_singleton] at hx; cases hx
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hl
    obtain ⟨_, _, _, _, _, h⟩ := allocLoc_byte (hg.2 j _ hj); cases h
  | wait =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl <;> (rw [List.mem_singleton] at hx; cases hx; exact (nb hl).elim)
  | told =>
    rw [List.mem_singleton] at hst; subst hst
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx <;> (cases hx; exact (nb hl).elim)
  | init | arrive | handle | ld | st => rw [List.mem_singleton] at hst; subst hst; rw [List.mem_singleton] at hx; cases hx; exact (nb hl).elim
  | _ => rw [List.mem_singleton] at hst; subst hst; rw [List.mem_singleton] at hx; cases hx

theorem Quiet.no_bar {c : Nat} {b : BarId} {r : Rec} (h : Quiet r) : ¬AtBar c b r := by
  rintro ⟨st, hst, a, ha, hl⟩
  obtain ⟨-, h | ⟨st', h, hq⟩⟩ := h
  · rw [h] at hst; cases hst
  · rw [h, List.mem_singleton] at hst; subst hst
    have := hq _ ha
    obtain ⟨fp, op⟩ := a
    unfold QuietEv at this; split at this
    · rename_i e; cases e
      obtain ⟨v, -, j, -, e⟩ := this.2 _ hl; cases e
    · rename_i e; cases e
    · exact this

/-- The barriers that an entry meets. -/
def isBar (b : BarId) : Act → Bool | .bar _ b' _ _ => b' == b | _ => false

open Classical in
/-- The rounds of a barrier that a thread has made are its entries'. -/
theorem Upto.pass {u : Thread k} {rs : List Rec} {G : List Item} {j : Nat} (h : Upto k q rs u G j) (b : BarId) : pass u.1 b rs j = G.countP fun x => isBar b x.act := by
  refine h.tally _ _ (fun r hq => by simpa using hq.no_bar) fun y r hd => ?_
  by_cases hA : AtBar u.1 b r
  · obtain ⟨s, n, w', e⟩ := hd.at_bar hA
    rw [e]; simp [hA, isBar]
  · rw [decide_eq_false hA]
    unfold Is at hd
    cases hy : y.act <;> simp only [isBar] <;> try rfl
    rw [hy] at hd
    refine (beq_eq_false_iff_ne.2 fun e => hA ?_).symm
    subst e
    cases hd
    exact ⟨_, List.mem_append_left _ (List.mem_append_right _ (.head _)), _, .head _, .head _⟩

section
variable (V : View k d q pre runs H) {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State} (L : Lanes d q pre runs P Q ts F' z)
  {t u : Thread k} {i i' j k' m c w N p : Nat} {r r' : Rec} {x : Item} {e e' : E} {y : Ev Loc}
include V L

/-- What all of a block do at barrier 0. -/
theorem crosses0 (hC : Clean runs P Q H F' c N) (hN : 1 ≤ N) : (∀ (t : Thread k) (i : Nat) (r : Rec), t.1.val = c → (runs t)[i]? = some r → (∃ e k' y, H.ev e = .own t (t, i) k' y ∧ Real r y) → ∀ u ∈ r.unit, ∀ a ∈ u, a.op.writes = true → .bar c 0 ∉ a.fp) ∧
    ∀ (t : Thread k) (i : Nat) (r : Rec), t.1.val = c → (runs t)[i]? = some r → (∃ e k' y, H.ev e = .own t (t, i) k' y ∧ Real r y) → AtBar c 0 r → Crosses c 0 0 512 true r := by
  have key {t : Thread k} {i : Nat} {r : Rec} (hc : t.1.val = c) (hr : (runs t)[i]? = some r) (he : ∃ e k' y, H.ev e = .own t (t, i) k' y ∧ Real r y) (hT : Touches c r) : Early c r ∨ (∃ v u o m, r = waitRec c o m v u) ∨ (∃ v o tx, r = arriveRec c o tx v) ∨ (∃ x u, r = askRec c x u) ∨ ∃ v v', r = toldRec c v v' := by
    subst hc
    obtain ⟨e, k', y, hev, hy⟩ := he
    rcases story_at V L hC hN rfl hr hev hy (fun h => h.no_touch hT) hT with ⟨h, -⟩ | ⟨⟨hk, -, -, -, -⟩, -⟩
    · exact .inl h
    · rcases hk with ⟨-, v, u, rfl⟩ | ⟨-, -, v, rfl⟩ | ⟨-, x, u, rfl⟩ | ⟨v, u, rfl⟩ | ⟨v, v', rfl⟩ | ⟨v, rfl⟩
      · exact .inr (.inl ⟨_, _, _, _, rfl⟩)
      · exact .inr (.inr (.inl ⟨_, _, _, rfl⟩))
      · exact .inr (.inr (.inr (.inl ⟨_, _, rfl⟩)))
      · exact .inr (.inl ⟨_, _, _, _, rfl⟩)
      · exact .inr (.inr (.inr (.inr ⟨_, _, rfl⟩)))
      · exact .inr (.inr (.inl ⟨_, _, _, rfl⟩))
  have nb {o n : Nat} : Loc.bar c 0 ∉ by_ c o n := by rw [mem_by]; rintro ⟨_, h, -⟩; simp [sm_eq] at h
  refine ⟨fun t i r hc hr he u hu a ha hw hl => ?_, fun t i r hc hr he hA => ?_⟩
  · rcases key hc hr he (.inr ⟨u, hu, a, ha, hw, _, hl, .inr rfl⟩) with (h | ⟨n, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨rest, u', v', h, -, -⟩) | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨x, u, rfl⟩ | ⟨_, _, rfl⟩
    · exact h (.inr ⟨u, hu, a, ha, hw, _, hl, .inr rfl⟩)
    · cases hu
    · cases hu
    · rw [h] at hu; cases hu
    · cases hu
    · cases hu
    · simp only [askRec, List.mem_singleton] at hu; subst hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact nb hl
      · exact nb (n := 8) hl
    · cases hu
  · obtain ⟨st, hst, a, ha, hl⟩ := hA
    have hT : Touches c r := .inl ⟨st, hst, a, ha, _, hl, .inr rfl⟩
    rcases key hc hr he hT with (h | ⟨n, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨rest, u', v', h, ho, hrest⟩) | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨x, u, rfl⟩ | ⟨_, _, rfl⟩
    · exact (h hT).elim
    · simp only [List.mem_singleton] at hst; subst hst; cases List.mem_singleton.1 ha; exact (nb hl).elim
    · simp only [List.mem_singleton] at hst; subst hst; cases List.mem_singleton.1 ha; exact (nb hl).elim
    · exact ⟨rest, u', v', h, fun st hst a ha hl => hrest st hst a ha _ hl (.inr rfl), by rw [ho, List.append_assoc]; rfl⟩
    · simp only [waitRec, List.mem_cons, List.not_mem_nil, or_false] at hst; rcases hst with rfl | rfl <;> (cases List.mem_singleton.1 ha; exact (nb hl).elim)
    · simp only [arriveRec, List.mem_cons, List.not_mem_nil, or_false] at hst; subst hst; cases List.mem_singleton.1 ha; exact (nb hl).elim
    · simp only [askRec, List.mem_cons, List.not_mem_nil, or_false] at hst; subst hst; cases List.mem_singleton.1 ha
    · simp only [toldRec, List.mem_cons, List.not_mem_nil, or_false] at hst; subst hst
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with h | h <;> (cases h; exact (nb hl).elim)

theorem uses0 (hC : Clean runs P Q H F' c N) (hN : 1 ≤ N) : Uses H runs c 0 0 512 :=
  ⟨by decide, (crosses0 V L hC hN).1, fun t i r hc hr he hA => ⟨by have := t.2.isLt; have := V.set.nthreads; omega, true, (crosses0 V L hC hN).2 t i r hc hr he hA, nofun⟩⟩

/-- The record that sets up the word at `o`. -/
def freshRec (c o : Nat) (n : MbCount) : Rec := ⟨[[.acc ⟨mb c o, .fresh n⟩]], []⟩

open Classical in
/-- **The words are set up before all that any thread does with them.** -/
theorem set_up (hC : Clean runs P Q H F' c N) (hN : 4 ≤ N) (hc : t.1.val = c) (hT : Behind runs t i r) (hev : H.ev e = .own t (t, i) k' y) {o cn : Nat} (ho : o = answered ∧ cn = 1 ∨ o = noted ∧ cn = 512) :
    ∃ (z : E) (u : Thread k) (iz : Nat) (n : MbCount), u.1.val = c ∧ (runs u)[iz]? = some (freshRec c o n) ∧ n.1 = cn ∧ H.ev z = .own u (u, iz) 0 (.acc ⟨mb c o, .fresh n⟩) ∧ ∃ (b : E) (ib jb : Nat) (u' v' : Val), ib < i ∧ H.ev b = .own t (t, ib) jb (waitEv c 0 u' v') ∧ H.BasePath z b := by
  subst hc
  have U := uses0 V L hC (by omega)
  obtain ⟨i1, i2, r1, r2, h1, h2, hr1, hr2, b1, b2⟩ := hT.met
  have at_ {r : Rec} (h : Bar0 t.1 r) : AtBar t.1 0 r := let ⟨st, hst, a, ha, hl, _⟩ := h; ⟨st, hst, a, ha, hl⟩
  have b1 := at_ b1; have b2 := at_ b2
  -- the thread's second round
  obtain ⟨st0, m0, a0, n0, l0⟩ := id b2
  obtain ⟨k0, hk0⟩ := List.mem_iff_getElem?.1 m0
  obtain ⟨j0, hj0⟩ := List.mem_iff_getElem?.1 n0
  obtain ⟨e0, he0⟩ := V.back hev (i' := i2) (k'' := k0) (j := j0) (.inl h2) (z := .acc a0) (by simp [ownAt, hr2, hk0, hj0])
  obtain ⟨rest, u', v', -, -, hown⟩ := (crosses0 V L hC (by omega)).2 t i2 r2 rfl hr2 ⟨_, _, _, he0, .inl ⟨a0, rfl, _, l0, by simp⟩⟩ b2
  obtain ⟨b, hb⟩ := V.back hev (i' := i2) (k'' := rest.length + 1) (j := 0) (.inl h2) (z := waitEv t.1 0 u' v') (by simp [ownAt, hr2, hown]; rfl)
  -- the lane that sets up
  have hle : k.leader t.1 0 full % 32 < 32 := Nat.mod_lt _ (by decide)
  let u : Thread k := (t.1, ⟨k.leader t.1 0 full % 32, by have := V.set.nthreads; omega⟩)
  have hwu : wp u = 0 := by change k.leader t.1 0 full % 32 / 32 = 0; omega
  have hlu : ln u = k.leader t.1 0 full % 32 := by change k.leader t.1 0 full % 32 % 32 = _; omega
  obtain ⟨ia, ja, ra, ua, a, hra, hA, hpa, ha, -, hpath⟩ := V.gate U (t := t) rfl hr2 (j := rest.length) (by rw [hown]; simp; rfl) hb (t' := u) rfl (by have := u.2.isLt; have := V.set.nthreads; omega)
  have hpos : 0 < pass t.1 0 (runs u) ia := by
    rw [hpa]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) (cnt_lt (p := fun r => decide (AtBar t.1 0 r)) hr1 (by simpa using b1) h1)
  -- its place in the plan is past the setting up
  let en : Entry := if o = answered then ⟨0, 21, 1, .init answered 1⟩ else ⟨0, 21, 3, .init noted 512⟩
  have hen : en ∈ prog k q u.1 (world runs u.1) (wp u) (ln u) := by
    have he : ln u = (world runs u.1).lead (wp u) := by rw [hwu, hlu]; rfl
    have : en ∈ start (world runs u.1) (wp u) (ln u) := by
      unfold start
      rw [ite_eq_left hwu, ite_eq_left hwu]
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
      rcases ho with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact .tail _ (List.mem_append_left _ (mem_only.2 ⟨he, .head _⟩))
      · exact .tail _ (List.mem_append_right _ (.tail _ (mem_only.2 ⟨he, .head _⟩)))
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ this))
  obtain ⟨mz, hmz⟩ := item_mem hen 0
  have hen1 : en.t = 0 ∧ en.j = 21 := by simp only [en]; split <;> exact ⟨rfl, rfl⟩
  have fin {G F : List Item} {x : Item} {j : Nat} (e : plan q runs u = G ++ x :: F) (hU : Upto k q (runs u) u G j) (hj : j ≤ ia) (hlt : en.lt x.toEntry) : ∃ iz n, iz < ia ∧ (runs u)[iz]? = some (freshRec t.1 o n) ∧ n.1 = cn := by
    obtain ⟨iz, rz, hiz, hrz, hd⟩ := hU.done _ (mem_before V.set e hmz hlt)
    refine ⟨iz, ?_⟩
    unfold Is at hd
    rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have : en.act = .init answered 1 := by simp [en]
      simp only [this] at hd
      cases hd with | init n hn => exact ⟨n, by omega, hrz, hn⟩
    · have : en.act = .init noted 512 := by simp [en, noted, answered]
      simp only [this] at hd
      cases hd with | init n hn => exact ⟨n, by omega, hrz, hn⟩
  obtain ⟨iz, n, hiz, hrz, hn⟩ : ∃ iz n, iz < ia ∧ (runs u)[iz]? = some (freshRec t.1 o n) ∧ n.1 = cn := by
    rcases where_ V L (u := u) hC rfl hra ha (.inl ⟨⟨[.bar t.1 0], _⟩, rfl, _, .head _, by simp⟩) with h | ⟨G, x, F, h3, h4, hU, -⟩ | ⟨G, x, F, h3, h4, h5, hU, -⟩
    · exact (h.no_bar hA).elim
    · refine fin h3 hU le_rfl ?_
      obtain ⟨s, n', w', hx⟩ := h4.at_bar hA
      have hxm : x ∈ plan q runs u := by rw [h3]; simp
      have hs := (seldom (k := k) (q := q) (c := u.1) (W := world runs u.1) (l := ln u) (V.set.wp_lt u)).all _ (entry_mem hxm)
      unfold Seldom at hs; rw [hx] at hs
      obtain ⟨ht, hj, hs'⟩ := hs.1 rfl
      have hp := hU.pass 0
      rw [show pass u.1 0 (runs u) ia = pass t.1 0 (runs u) ia from rfl] at hp
      rw [hp] at hpos
      obtain ⟨g, hg, hgb⟩ := List.countP_pos_iff.1 hpos
      have hlt := before_lt V.set h3 hg
      have hgm : g ∈ plan q runs u := by rw [h3]; simp [hg]
      have hsg := (seldom (k := k) (q := q) (c := u.1) (W := world runs u.1) (l := ln u) (V.set.wp_lt u)).all _ (entry_mem hgm)
      unfold Seldom at hsg
      cases hga : g.act <;> rw [hga] at hgb hsg <;> simp only [isBar, Bool.false_eq_true] at hgb
      obtain ⟨gt, gj, gs⟩ := hsg.1 (by simpa using hgb)
      unfold Entry.lt at hlt ⊢
      omega
    · refine fin h3 hU h5 ?_
      unfold clock at h4
      rw [hwu] at h4
      unfold Entry.lt
      split at h4
      · simp at h4; omega
      · omega
  obtain ⟨z, hz⟩ := V.back ha (i' := iz) (k'' := 0) (j := 0) (.inl hiz) (z := .acc ⟨mb t.1 o, .fresh n⟩) (by simp [ownAt, hrz, freshRec])
  exact ⟨z, u, iz, n, rfl, hrz, hn, hz, b, i2, _, u', v', h2, hb, (V.path hz ha (.inl hiz) (by simp [tcgen05, hz]) (by simp [tcgen05, ha, arrEv])).trans hpath⟩
end
end Lachesis.FA4Causal
