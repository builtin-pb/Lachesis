import Kernels.AllReduceSglOneFence.Feed
import Kernels.MegaMoeEightGpus.Crew
import Kernels.TopkMask.LaneHistory
import Kernels.TopkMask.LaneResource
import Proofs.Kit.Warp.Protect

/-! # A run does nothing wrong

Each location has one use: a byte of a workspace or a tensor (`apart`, `fed`), a rank's word, a parameter, a block's barrier, a warp's meeting. For each, no race, no number read that nobody wrote, nothing owed at the end (`Exec.Protected`). -/

namespace Lachesis
open Exec

/-- A CTA barrier's word is safe. -/
theorem Exec.BarWord.protected {I : Ids} [Fintype I.Th] {E : Type} {G : Exec I E} {l : I.Loc} [lone : I.Lone l] {c : I.Cta} {q n : Nat} {wt : I.Th → Nat} {ι : E → Nat} (B : G.BarWord l c q n wt ι) (ok : G.Admitted) (hs : G.space l = .res) (done : Prop) :
    G.Protected l done := by
  refine .resource hs ?_ (fun _ _ ha hb la lb => B.atomic la lb ha hb) ?_ ?_
  · intro e _ hi hl
    obtain ⟨t, -, ha | ⟨p, hw⟩⟩ := B.acc e hl hi
    · refine ⟨(BarWord.arr_ev ha).1, ?_⟩
      obtain ⟨_, _, _, he⟩ := ha; simp [Exec.obj, acc?, he, Op.obj, Upd.obj]
    · refine ⟨(BarWord.wait_ev hw).1, ?_⟩
      obtain ⟨_, _, _, he⟩ := hw; simp [Exec.obj, acc?, he, Op.obj, Cond.obj]
  · intro e hi hl a ha
    obtain ⟨u, _, arr | ⟨p, wait⟩⟩ := B.acc e hl hi
    · obtain ⟨s, hs, hc⟩ := B.rv_bar ok (BarWord.arr_ev arr).1 hl
      obtain ⟨_, _, v, hv⟩ := arr
      simp [rv, acc?, hv, Op.rv?] at hs
      simp [acc?, hv] at ha
      subst a v
      rcases hc with hc | hc <;> simp [Op.defined, Upd.eval, BarState.arrive, hc]
    · obtain ⟨s, hs, _⟩ := B.rv_bar ok (BarWord.wait_ev wait).1 hl
      obtain ⟨_, _, v, hv⟩ := wait
      simp [rv, acc?, hv, Op.rv?] at hs
      simp [acc?, hv] at ha
      subst a v
      rfl
  · intro _ a hw _ hl _
    obtain ⟨_, hs, _⟩ := B.wv_bar ok hw hl
    rw [hs]; rfl

namespace AllReduceSglOneFence
open Front Flow Exec

namespace Hist
open Host (base stop isSum Takes Arrives wordOf)
variable {S : Launches} {h : Hist S} {t u : S.Thread} {e e' : h.E} {a b k n m i j : Nat} {x y : Ev (Option Nat × Loc)}

theorem heap_space (h : Hist S) (m b : Nat) : h.X.space (none, .heap m b) = .global := by rw [h.graph.space]; rfl

/-- An operation on a word. -/
theorem IsWord.op {v : S.Thread} (w : IsWord t v a k x) : Arrives v ∧ t.1 = v.1 ∧ ∃ y : Op Empty .thread, x = .acc ⟨wordOf v, y⟩ ∧ y.scope? = some .sys := by
  obtain ⟨j, -, A, ⟨v, eq, -, -, rfl⟩ | ⟨eq, -, ⟨v, -, -, rfl⟩ | ⟨-, ⟨v, -, rfl⟩ | ⟨v, -, rfl⟩⟩⟩⟩ := w <;> exact ⟨A, by simp [eq], _, rfl, rfl⟩

theorem word_defined (he : h.At e t a k x) {v : S.Thread} (w : IsWord t v a k x) (hf : h.X.Fed) : ∀ op ∈ h.X.acc? e, op.2.defined := by
  have ev := he.ev
  obtain ⟨j, -, A, ⟨v, eq, -, -, rfl⟩ | ⟨eq, -, ⟨v, -, -, rfl⟩ | ⟨-, ⟨v, -, rfl⟩ | ⟨v, -, rfl⟩⟩⟩⟩ := w
  all_goals
    obtain ⟨n, hn⟩ := hf.value h.ok (r := e) (by simp [Exec.Reads, acc?, ev, Op.reads]) (by simp only [Exec.obj, acc?, ev]; rfl)
    simp [rv, acc?, ev, Op.rv?] at hn
    subst v
    simp [acc?, ev, Op.defined, Upd.eval, owed, Cond.eval_cmp]

/-- What the threads write into a memory are numbers. -/
theorem num_write (he : h.At e t a k x) (hl : h.X.In e (none, .heap m b)) (hw : h.X.Writes e) : ∃ n, h.X.wv e = .num n := by
  have ev := he.ev
  have U := he.uses hl
  rcases U with ⟨i, s, hi, hm, b1, b2, rfl, ⟨rfl, l⟩ | ⟨-, l⟩⟩ | @⟨v, w, hm, h1, h2⟩ | ⟨s, hn, b1, b2, rfl, ⟨rfl, hm, l⟩ | ⟨-, -, l⟩⟩
  · exact (no_write he l hw).elim
  · rw [Puts] at l; subst l; exact ⟨_, by simp [wv, ev, acc?]; rfl⟩
  · obtain ⟨_, -, ⟨s, A⟩, -⟩ := id w
    have q8 : m - 8 < 8 := by omega
    have c : ((none, .heap m b) : Option Nat × Loc) ∈ cell (m - 8) v.2.1 := by rw [cell, mem_bytes]; omega
    exact ⟨_, leaves q8 (h.toHost.block_lt _ s) ((word_writes q8 c hw hl).resolve_left (not_init_own ev))⟩
  · exact (no_write he l hw).elim
  · rw [Puts] at l; subst l; exact ⟨_, by simp [wv, ev, acc?]; rfl⟩

/-- **A byte of a memory is used in order.** -/
theorem safe_heap (m b : Nat) (done : Prop) : h.X.Protected (none, .heap m b) done := by
  have at_ {e : h.E} (hi : ¬h.X.IsInit e) := (h.init_or_at e).resolve_left hi
  have init {w : h.E} (hi : h.X.IsInit w) (hl : h.X.In w (none, .heap m b)) : h.X.wv w = match S.init m b with | some n => Val.num n.val | none => .leftover := by
    obtain ⟨l, v, he⟩ := hi
    obtain rfl : l = (none, .heap m b) := by simpa [In, Exec.fp, he, eq_comm] using hl
    simp only [wv, he, h.graph.initial_value he]; rfl
  have range {e : h.E} {t a k x} (he : h.At e t a k x) (hl : h.X.In e (none, .heap m b)) : (m < 8 ∨ 16 ≤ m) ∨ ∃ v, IsWord t v a k x ∧ m = 8 + v.2.2 ∧ 128 * v.2.1 + 4 ≤ b ∧ b < 128 * v.2.1 + 8 := by
    rcases he.uses hl with ⟨_, _, _, hm, _⟩ | @⟨v, w, h1, h2, h3⟩ | ⟨-, -, -, -, -, d⟩
    · exact .inl (.inl hm)
    · exact .inr ⟨v, w, h1, h2, h3⟩
    · have := ends h.toHost t
      rcases d with ⟨-, d, -⟩ | ⟨-, d, -⟩ <;> omega
  refine ⟨?_, ?_, ?_, ?_, fun _ _ _ _ _ _ => by rw [heap_space]; decide, fun _ _ r => by have := r.2.2.1; rw [heap_space] at this; simp at this, ?_⟩
  · intro e e' ne hw _ hi hi' hl hl' _
    obtain ⟨t, a, k, x, he⟩ := at_ hi; obtain ⟨u, a', k', x', he'⟩ := at_ hi'
    rcases range he hl with data | ⟨v, w, h1, h2, h3⟩
    · exact .inr (((apart he he' hl hl' data hw).resolve_left ne).imp_right .inl)
    rcases range he' hl' with data | ⟨v', w', h1', h2', h3'⟩
    · have := w.op.1.2; omega
    obtain ⟨A, lv, _, rfl, s1⟩ := w.op; obtain ⟨A', lw, _, rfl, s2⟩ := w'.op
    exact .inl (word_strong (q := v.2.2) (c := v.2.1) he he' lv lw A A' ⟨rfl, rfl⟩ ⟨by omega, by omega⟩ s1 s2).atomic
  · intro r w hr hi _ hl hw hl'
    by_cases iw : h.X.IsInit w
    · obtain ⟨t, a, k, x, he⟩ := at_ hi
      rcases range he hl with data | ⟨v, w', h1, h2, h3⟩
      · rcases fed he hl data hr with g | ⟨x, nx, xw, xl, ne, hc⟩
        · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 g
          exact .inl ⟨n.val, by rw [init iw hl', hn]⟩
        · exact .inr (.inr ⟨x, xw, xl, h.ok.wf.co_init _ _ iw xw ⟨_, hl', xl⟩ (by rintro rfl; exact nx iw), ne, hc⟩)
      · obtain ⟨⟨s, A⟩, -⟩ := w'.op
        refine .inl ⟨0, cell_init (q := v.2.2) (c := v.2.1) (i := b - (128 * v.2.1 + 4)) A (h.toHost.block_lt _ s) ?_ iw hl'⟩
        have : b - (128 * v.2.1 + 4) < 4 := by omega
        simp [cell, bytes, List.getElem?_map, List.getElem?_range this, h1]; omega
    · obtain ⟨t, a, k, x, he⟩ := at_ iw
      exact .inl (num_write he hl' hw)
  · intro hf e hi hm hl op hop
    obtain ⟨t, a, k, x, he⟩ := at_ hi
    have ev := he.ev
    have data (d : h.X.Data e) : op.2.defined := d.2.2 op hop fun hr => hf.value h.ok hr d.1
    rcases he.uses hl with ⟨i, s, hi, hm, b1, b2, rfl, ⟨rfl, l⟩ | ⟨-, l⟩⟩ | @⟨v, w, hm, h1, h2⟩ | ⟨s, hn, b1, b2, rfl, ⟨rfl, hm, l⟩ | ⟨-, -, l⟩⟩
    · rw [Loads] at l; subst l; exact data (.read ev)
    · rw [Puts] at l; subst l; exact data (.write ev)
    · exact word_defined he w hf op hop
    · rw [Loads] at l; subst l; exact data (.read ev)
    · rw [Puts] at l; subst l; exact data (.write ev)
  · intro e e' hc _ ho hw hi hl hl'
    have w := (h.ok.wf.co_wf _ _ hc).1
    by_cases i : h.X.IsInit e
    · rw [init i hl] at ho; split at ho <;> cases ho
    · obtain ⟨t, a, k, x, he⟩ := at_ i
      obtain ⟨n, hn⟩ := num_write he hl w
      rw [hn] at ho; cases ho
  · intro _ _ e hw hi hl _
    obtain ⟨t, a, k, x, he⟩ := at_ hi
    obtain ⟨n, hn⟩ := num_write he hl hw
    rw [hn]; rfl

theorem res_space (h : Hist S) (κ : Fin S.launches.length) {l : Loc} (hn : ∀ i j, l ≠ .heap i j) (hr : S.launches[κ].d.V.spaceOf l = .res) : h.X.space (some κ.val, l) = .res := by
  have e := Launches.space_byte κ l
  rw [Launches.byte_word κ hn] at e
  rw [h.graph.space]
  exact e.trans hr

/-- Where the threads' accesses are, by location. -/
theorem places (he : h.At e t a k x) {l} (hl : h.X.In e l) : (∃ m b, l = (none, .heap m b)) ∨
    (∃ (j : Nat) (p : Var) (i w off : Nat) (v : Val), S.launches[t.1].d.params[j]? = some p ∧ l = (some t.1.val, .byte p.name none i) ∧ x = .acc ⟨par t.1 p.name w off, .read .weak .ret v⟩) ∨
    (isSum t ∧ l = barrier t) ∨ ∃ m, l = (some t.1.val, .meet t.2.1.val (t.2.2.val / 32) full m) := by
  obtain ⟨r, m', st, hs, hx⟩ := he.script
  have hs' := List.mem_of_getElem? hs
  rw [In, fp_own he.ev] at hl
  obtain ⟨l0, hq, rfl⟩ := List.mem_map.1 hl
  clear hl
  have mem_ {i w off} (e : x.fp = mem t.1 i w off) : ∃ m b, (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).byte l0 = (none, .heap m b) := by
    rw [e] at hq; obtain ⟨j, -, rfl⟩ := List.mem_map.1 hq
    exact ⟨_, _, Launches.byte_heap (List.getElem?_eq_getElem t.1.isLt)⟩
  have own_ {l1 : Loc} (hn : ∀ i j, l1 ≠ .heap i j) (e : l0 = (some t.1.val, l1)) : (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).byte l0 = (some t.1.val, l1) := by
    rw [e]; exact Launches.byte_own hn
  have mt : (S.prog.env t).meet full = fun n => (some t.1.val, .meet t.2.1.val (t.2.2.val / 32) full n) := funext fun n => TopkMask.History.meet _ _ _
  have br : (S.prog.env t).bar 0 = (some t.1.val, .bar t.2.1.val 0) := TopkMask.History.bar _ _
  cases h.toHost.line t m' with
  | bar0 s | bar1 s =>
    unfold bar at hs'
    split at hs' <;> simp [met, unmet, syncEvs, meetEv, barEvs] at hs' <;> casesm* _ ∨ _ <;> subst st <;> simp at hx <;> (try casesm* _ ∨ _) <;> subst x <;>
      simp only [Ev.fp, mt, br, List.mem_singleton, List.not_mem_nil] at hq
    all_goals first
      | exact .inr (.inr (.inl ⟨s, own_ (by simp) hq⟩))
      | exact .inr (.inr (.inr ⟨_, own_ (by simp) hq⟩))
  | @param _ j w off v ha hj _ =>
    simp [arg, one] at hs'; subst st; simp at hx; subst x
    obtain ⟨p, hp⟩ : ∃ p : Var, S.launches[t.1].d.params[j]? = some p := by
      rcases (h.launch t.1).2 with ⟨q, d, -⟩ | ⟨q, d, -⟩ <;> rw [d] <;> simp only [q, ite_true, ite_false] at hj
      · obtain ⟨p, hp, -⟩ := sum_params
        obtain rfl : j = 0 := by omega
        exact ⟨p, hp⟩
      · obtain ⟨p, hp, -⟩ : ∃ p, copyK.params[j]? = some p ∧ True := by
          rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
          · obtain ⟨p, hp, -⟩ := copy_params 0 8 262144 (by simp); exact ⟨p, hp, trivial⟩
          · obtain ⟨p, hp, -⟩ := copy_params 1 8 524288 (by simp); exact ⟨p, hp, trivial⟩
          · obtain ⟨p, hp, -⟩ := copy_params 2 4 786432 (by simp); exact ⟨p, hp, trivial⟩
        exact ⟨p, hp⟩
    have nm : Host.pname t j = p.name := by unfold Host.pname; rw [hp]; rfl
    rw [nm] at hq ⊢
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hq
    exact .inr (.inl ⟨j, p, _, w, off, v, hp, own_ (by simp) rfl, rfl⟩)
  | @arrive j u _ A eq =>
    subst t; simp [arrive, add, one] at hs'; subst st; simp at hx; subst x
    exact .inl (mem_ (i := 8 + u.2.2) (w := 4) (off := 128 * u.2.1 + 4) (by simp [Ev.fp, Host.wordOf, word, Host.sender_launch]))
  | take | look =>
    simp [take, add, look, one] at hs'; (try casesm* _ ∨ _) <;> subst st <;> simp at hx <;> subst x <;> exact .inl (mem_ rfl)
  | gather =>
    rw [gather_eq] at hs'; obtain rfl := List.mem_singleton.1 hs'
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; exact .inl (mem_ rfl)
  | scatter =>
    rw [scatter_eq] at hs'; obtain rfl := List.mem_singleton.1 hs'
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; exact .inl (mem_ rfl)
  | fetch | put =>
    obtain rfl := List.mem_singleton.1 hs'
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; exact .inl (mem_ rfl)
  | _ =>
    simp [one, letGo] at hs'; subst st; simp at hx; subst x; simp [Ev.fp] at hq

/-- **Each location a run uses is safe.** -/
theorem safe_at (hx : S.prog.Executes h.runs h.X) {l} (hi : ¬h.X.IsInit e) (hl : h.X.In e l) : h.X.Protected l (S.prog.Complete h.runs) := by
  obtain ⟨t, a, k, x, he⟩ := (h.init_or_at e).resolve_left hi
  rcases places he hl with ⟨m, b, rfl⟩ | ⟨j, p, i, w, off, v, hp, rfl, -⟩ | ⟨s, rfl⟩ | ⟨m, rfl⟩
  · exact safe_heap m b _
  · have sp := h.param_space hp i
    refine hx.read_only h.ok ⟨_, h.param_init hp i⟩ (by rw [sp]; simp) fun {e'} hi' hl' => ⟨?_, fun hw => hi' (h.param_only sp hw hl')⟩
    obtain ⟨t', a', k', x', he'⟩ := (h.init_or_at e').resolve_left hi'
    have ev := he'.ev
    rcases places he' hl' with ⟨m, b, eq⟩ | ⟨_, _, _, _, _, _, -, -, rfl⟩ | ⟨_, eq⟩ | ⟨m, eq⟩
    · simp at eq
    · exact .read ev
    · simp [barrier] at eq
    · simp at eq
  · have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).Lone (barrier t) := by unfold barrier; infer_instance
    exact (barWord s).protected h.ok (h.res_space t.1 nofun rfl) _
  · have hc : h.X.Counted (some t.1.val, .meet t.2.1.val (t.2.2.val / 32) full m) := MegaMoeEightGpus.Crew.meet_counted (K := ⟨S, t.1⟩) h.issued.1 h.graph _ _ _ _
    exact .resource (h.res_space t.1 nofun rfl) hc.reads hc.atomic (fun _ hl _ ho => hc.defined h.graph h.ok hl ho) fun _ _ hw _ hl _ => hc.owed h.graph h.ok hw hl

/-! ## No failed meeting, and the rest -/

/-- The line of a block's meeting `m`. -/
def site (m : Nat) : Nat := if m = 0 then 52 else 72

theorem meeting (he : h.At e t a k x) {l o ins} (hx : x = .meet l o ins) : ∃ m < 2, a = gate m ∧ l = (some t.1.val, .meet t.2.1.val (t.2.2.val / 32) full m) ∧ o = ⟨site m, 0⟩ := by
  obtain ⟨r, m', st, hs, hm⟩ := he.script
  have hs' := List.mem_of_getElem? hs
  subst hx
  have mt : (S.prog.env t).meet full = fun n => (some t.1.val, .meet t.2.1.val (t.2.2.val / 32) full n) := funext fun n => TopkMask.History.meet _ _ _
  cases h.toHost.line t m' with
  | bar0 s =>
    refine ⟨0, by decide, rfl, ?_⟩
    unfold bar at hs'; split at hs' <;> simp [met, unmet, syncEvs, meetEv, barEvs] at hs' <;> casesm* _ ∨ _ <;> subst st <;> simp at hm <;> exact ⟨by rw [hm.1, mt], hm.2.1⟩
  | bar1 s =>
    refine ⟨1, by decide, rfl, ?_⟩
    unfold bar at hs'; split at hs' <;> simp [met, unmet, syncEvs, meetEv, barEvs] at hs' <;> casesm* _ ∨ _ <;> subst st <;> simp at hm <;> exact ⟨by rw [hm.1, mt], hm.2.1⟩
  | gather | scatter | fetch | put =>
    obtain rfl := List.mem_singleton.1 hs'
    obtain ⟨_, -, hx⟩ := List.mem_map.1 hm; cases hx
  | _ => simp [arg, one, letGo, arrive, take, add, look] at hs'; (try casesm* _ ∨ _) <;> subst st <;> simp at hm

/-- **No meeting fails**: a warp's threads all come to the same line. -/
theorem no_failure (hx : S.prog.Executes h.runs h.X) : ¬h.X.Failed := by
  rintro ⟨e, t, q, k, he⟩
  obtain ⟨a, ha⟩ := at_of he
  obtain ⟨r, m', st, hs, hm⟩ := ha.script
  have hs' := List.mem_of_getElem? hs
  have go : ∀ {pc m : Nat} {w : Answer}, (a, bar (S.prog.env t) pc m w) ∈ h.script t (h.o t) → r = bar (S.prog.env t) pc m w → False := fun {pc m w} hr eq => by
    subst eq
    unfold bar at hr hs hs'
    split at hs'
    · simp [met, syncEvs, meetEv, barEvs] at hs'; casesm* _ ∨ _ <;> subst st <;> simp at hm
    · rename_i no
      rw [ite_eq_right no] at hr hs
      rcases k with _ | _ | k <;> simp [unmet] at hs <;> subst st <;> simp at hm
      obtain ⟨e0, h0⟩ := ha.before (.inr ⟨rfl, Nat.zero_lt_one⟩) hr (k := 0) rfl (.head _)
      obtain ⟨i, j, -, own⟩ := h.own h0.ev
      obtain ⟨m0, -, a0, l0, o0⟩ := meeting h0 rfl
      apply no
      have all : ∀ t' i' k' j' o y, ownAt h.runs t' i' k' j' = some (.meet ((S.prog.env t).meet full m) o y) → o = ⟨pc, 0⟩ := fun t' i' k' j' o y ho => by
        obtain ⟨b, hb⟩ := hx.own_event ho
        obtain ⟨a', hb⟩ := at_of hb
        obtain ⟨m1, -, a1, l1, o1⟩ := meeting hb rfl
        rw [l0] at l1
        simp only [Prod.mk.injEq, Loc.meet.injEq] at l1
        rw [o1, ← l1.2.2.2.2, o0]
      rw [agrees, Bool.and_eq_true]
      exact ⟨h.issued.2.1.all own fun _ _ _ _ _ _ ho => by rw [all _ _ _ _ _ _ ho]; exact beq_self_eq_true pc, h.issued.2.1.all own fun _ _ _ _ _ _ ho => by rw [all _ _ _ _ _ _ ho]; rfl⟩
  cases h.toHost.line t m' with
  | bar0 s | bar1 s => exact go m' rfl
  | gather | scatter | fetch | put =>
    obtain rfl := List.mem_singleton.1 hs'
    obtain ⟨_, -, hx⟩ := List.mem_map.1 hm; cases hx
  | _ => simp [arg, one, letGo, arrive, take, add, look] at hs'; (try casesm* _ ∨ _) <;> subst st <;> simp at hm

/-- What an access is: it names a byte, and no asynchronous barrier. -/
theorem access (he : h.At e t a k x) : (∀ y, x = .acc y → y.fp ≠ []) ∧ ¬h.X.mbUpdate e := by
  obtain ⟨r, m', st, hs, hx⟩ := he.script
  have hs := List.mem_of_getElem? hs
  have ev := he.ev
  have nm : ∀ {p i w off}, 0 < w → mem p i w off ≠ [] := fun hw => by simp [mem]; omega
  have np : ∀ {n w off}, 0 < w → par t.1 n w off ≠ [] := fun hw => by simp [par]; omega
  cases h.toHost.line t m' with
  | bar0 | bar1 => unfold bar at hs; split at hs <;> simp [met, unmet, syncEvs, meetEv, barEvs] at hs <;> casesm* _ ∨ _ <;> subst st <;> simp at hx <;> (try casesm* _ ∨ _) <;> subst x <;> simp [mbUpdate, Exec.upd?, acc?, ev]
  | gather =>
    rw [gather_eq] at hs; obtain rfl := List.mem_singleton.1 hs
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
    simp [mbUpdate, Exec.upd?, acc?, ev, nm]
  | scatter =>
    rw [scatter_eq] at hs; obtain rfl := List.mem_singleton.1 hs
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
    simp [mbUpdate, Exec.upd?, acc?, ev, nm]
  | fetch | put =>
    obtain rfl := List.mem_singleton.1 hs
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
    simp [mbUpdate, Exec.upd?, acc?, ev, nm]
  | param _ _ hk =>
    simp [arg, one] at hs; subst st; simp at hx; subst x; simp [mbUpdate, Exec.upd?, acc?, ev, np hk]
  | _ => simp [one, letGo, arrive, take, add, look] at hs; (try casesm* _ ∨ _) <;> subst st <;> simp at hx <;> subst x <;> simp [mbUpdate, Exec.upd?, acc?, ev, nm, wordOf, word]

/-- **A run does nothing wrong**, and whatever it reads has been written. -/
theorem right (hx : S.prog.Executes h.runs h.X) : h.X.Fed ∧ ¬h.X.Wrong ∧ (S.prog.Complete h.runs → ¬h.X.OutsideLifetime ∧ ¬h.X.Leak) := by
  obtain ⟨race, fed, valid, rest⟩ := hx.checked h.ok (TopkMask.History.initial_clear S) (fun e l hc => by
    obtain ⟨-, i, r, issued, -⟩ := hc
    rcases h.init_or_at e with ⟨_, _, he⟩ | ⟨_, _, _, _, he⟩
    · simp [issueOf, he] at issued
    · simp [issueOf, he.ev] at issued) (fun _ e hi hm no => by
    obtain ⟨t, a, k, x, he⟩ := (h.init_or_at e).resolve_left hi
    have ev := he.ev
    rw [fp_own ev, List.map_eq_nil_iff] at no
    cases x with
    | acc y => exact ((access he).1 y rfl no).elim
    | _ => simp [IsMemOp, Exec.Reads, Exec.Writes, acc?, ev] at hm) fun hi _ hl => h.safe_at hx hi hl
  refine ⟨fed, ?_, rest⟩
  rintro (r | ⟨e, ho, w, l, rf, left⟩ | u | i | c | f)
  · exact race r
  · obtain ⟨_, hv⟩ := fed.source h.ok ho rf
    rw [hv] at left; cases left.1
  · obtain ⟨e, ue, -⟩ := u
    rcases h.init_or_at e with ⟨_, _, he⟩ | ⟨_, _, _, _, he⟩
    · simp [mbUpdate, Exec.upd?, acc?, he] at ue
    · exact (access he).2 ue
  · exact valid i
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hr, _⟩ := c
    exact no_request hr
  · exact no_failure hx f

end Hist
end AllReduceSglOneFence
end Lachesis
