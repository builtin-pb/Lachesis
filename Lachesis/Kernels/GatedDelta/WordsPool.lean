import Kernels.GatedDelta.WordsPlace
import Kernels.GatedDelta.HangTake
import Proofs.Kit.RegisterRound
import Proofs.Kit.Allocator.History

/-! # The registers and the Tensor Memory are used well

Each warp gives registers back once, and the four warps of a group at
one line. One lane takes the Tensor Memory, gives up the right to take
more, and frees it. -/

namespace Lachesis.GatedDelta
open Front Flow Exec

variable {k : KLaunch} {d : KDecoded}

/-- The warp gives registers back. -/
def Beat.reg : Beat → Bool
  | .regs _ => true
  | _ => false

/-- What the warps do beside the protocol: registers go back once, at the line `pc` of the group, and warp 4 has the Tensor Memory.
It takes that before the second barrier. -/
structure Pools (bs : Nat → Nat → List Beat) : Prop where
  regs : ∃ pc : Nat → Nat, ∀ c w, w < 12 → (bs c w).filter Beat.reg = [.regs (pc (w/4))]
  tmem : ∀ c w, w < 12 → (bs c w).filter Beat.tmem = if w = 4 then [.take, .give, .free] else []
  soon : ∀ c, ∃ A R, bs c 4 = A ++ .take :: R ∧ .bar .alloc ∈ R

namespace Paths
variable {P : Paths k d} {H : History k d} {h : ∀ t, P.Halt H t} {bs bt : Nat → Nat → List Beat}

namespace Ledger
variable (L : Ledger h bs) {e e' : H.E} {l : Loc} {c g : Nat} {t : Thread k} {i i' : Nat} {x x' : Tree.Item} {b b' : Beat} {f : Beat → Bool}

variable {L} in
/-- Of the beats of one kind that are ahead, the one that is done now is the first. -/
theorem Special.kinds (s : L.Special t i x b) (hb : f b = true) : (L.due t i).beats.filter f = b :: (L.due t (i+1)).beats.filter f := by
  rw [s.now, List.filter_cons_of_pos hb]

variable {L} in
theorem Special.among (s : L.Special t i x b) (hx : L.At t i x) (hb : f b = true) : b :: (L.due t (i+1)).beats.filter f <:+ (bs t.1 (wp t)).filter f := by
  rw [← s.kinds hb]
  have := (L.suffix (Nat.zero_le i) hx.le).filter f
  rwa [L.first] at this

variable {L} in
/-- The later of two has fewer ahead. -/
theorem Special.later (s : L.Special t i x b) (s' : L.Special t i' x' b') (hx' : L.At t i' x') (hb' : f b' = true) (lt : i < i') :
    (b' :: (L.due t (i'+1)).beats.filter f) <:+ (L.due t (i+1)).beats.filter f := by
  rw [← s'.kinds hb']; exact (L.suffix (show i+1 ≤ i' from lt) hx'.le).filter f

include L in
/-- A thread at its end has done all that was ahead. -/
theorem did (fin : (h t).last = .done) (m : b ∈ bs t.1 (wp t)) (more : b ≠ .meet ∧ ∀ o, b ≠ .op o) (one : b.meets = true) : ∃ i x, L.At t i x ∧ L.Special t i x b := by
  obtain ⟨A, R, e⟩ := List.append_of_mem m
  obtain ⟨i, -, x, hx, -, e1, e2⟩ := L.passed (t := t) (b := b) (r := R) (by rw [L.first]; exact ⟨A, e.symm⟩) le_rfl (by rw [L.over t fin]; exact Nat.zero_le _)
  refine ⟨i, x, hx, ?_⟩
  rcases hx.special L (hx.one (by rw [e1, e2]) one) with ⟨b', sp⟩ | ⟨bs', e3, -⟩
  · obtain rfl : b' = b := by have := sp.now; rw [e1] at this; exact (List.cons.inj this).1.symm
    exact sp
  · rw [e1] at e3; exact absurd (List.cons.inj e3).1 more.1

/-! ## The registers -/

/-- What touches a group's word. -/
theorem at_wg (hl : H.X.In e (.wg c g)) (hi : ¬H.X.IsInit e) : ∃ t i x pc v, (t.1 : Nat) = c ∧ wp t / 4 = g ∧ L.At t i x ∧ L.Special t i x (.regs pc) ∧
    H.X.ev e = .own t (t, i) 2 (.acc ⟨[.wg c g], .rmw .weak (.wg pc (32 * (wp t % 4) + ln t) (2^128 - 1)) none v⟩) ∧ Protocol.name H e = .own t i 2 0 := by
  obtain ⟨t, i, x, hx, K⟩ := L.kind hi
  have no {c' o : Nat} (h : Loc.wg c g ∈ mb c' o) : False := by obtain ⟨_, _, h⟩ := mb_mem.1 h; cases h
  cases K with
  | own ev is =>
    rename_i y
    rw [Exec.In, Exec.fp, ev] at hl
    cases y with
    | acc => exact (is.2.calm hl nofun).elim
    | meet => exact is.elim
    | _ => simp [Ev.fp] at hl
  | unit ev from_ is => rw [Exec.In, Exec.fp, ev] at hl; exact (is.2.calm hl nofun).elim
  | meet ev is =>
    rw [Exec.In, Exec.fp, ev] at hl
    obtain ⟨_, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ := is <;> simp [Ev.fp] at hl
  | handle _ _ _ ev => rw [Exec.In, Exec.fp, ev] at hl; obtain ⟨_, -, e⟩ := List.mem_map.1 hl; cases e
  | seed _ ev => rw [Exec.In, Exec.fp, ev] at hl; exact (no hl).elim
  | test tick hn => obtain ⟨_, ev⟩ := (hx.record tick).test hn; rw [Exec.In, Exec.fp, ev] at hl; exact (no hl).elim
  | mark tick hn => rw [Exec.In, fp_mark (hx.record tick) hn] at hl; exact (no hl).elim
  | @tail b p y is ev at_ =>
    obtain ⟨j, v, hy, -, hn⟩ := at_
    rw [Exec.In, Exec.fp, ev] at hl
    have mem := staged hy
    cases b with
    | regs pc =>
      rcases p with _ | p <;> rcases j with _ | j <;> simp [Beat.tail] at hy
      subst hy; simp [Ev.fp] at hl; obtain ⟨rfl, rfl⟩ := hl
      exact ⟨t, i, x, pc, _, rfl, rfl, hx, is, ev, hn⟩
    | take =>
      simp only [Beat.tail, Tree.allocTail] at mem
      split at mem <;> simp at mem
      · rcases mem with rfl | rfl | rfl | rfl | rfl
        · simp [Ev.fp] at hl
        · simp only [Ev.fp] at hl; obtain ⟨_, _, _, _, e⟩ := mem_rectangle.1 hl; cases e
        · obtain ⟨_, -, e⟩ := List.mem_map.1 hl; cases e
        · simp [Ev.fp] at hl
        · simp [Ev.fp] at hl
      · subst mem; simp [Ev.fp] at hl
    | free =>
      simp only [Beat.tail] at mem
      split at mem <;> simp at mem
      rcases mem with rfl | rfl
      · simp [Ev.fp] at hl
      · simp only [Ev.fp] at hl; obtain ⟨_, _, _, _, e⟩ := mem_rectangle.1 hl; cases e
    | give => simp only [Beat.tail] at mem; split at mem <;> simp at mem; subst mem; simp [Ev.fp] at hl
    | bar z => simp [Beat.tail, barEvs] at mem; rcases mem with rfl | rfl <;> simp [Ev.fp] at hl
    | _ => simp [Beat.tail] at mem

include L in
/-- **A group's word is used well.** -/
theorem protect_wg (pools : Pools bs) (he : (k.prog d).Executes H.runs H.X) (fin : (k.prog d).Complete H.runs → ∀ t, (h t).last = .done) (c g : Nat) :
    H.X.Protected (.wg c g) ((k.prog d).Complete H.runs) := by
  classical
  obtain ⟨pc, line⟩ := pools.regs
  have ln_lt (t : Thread k) : ln t < 32 := Nat.mod_lt _ (by decide)
  have set : Set.Finite {e | ¬H.X.IsInit e ∧ H.X.In e (.wg c g)} := H.graph.finite_noninitial.subset fun e h => h.1
  have hA : ∀ e, e ∈ set.toFinset ↔ ¬H.X.IsInit e ∧ H.X.In e (.wg c g) := fun e => by simp
  let bit : H.E → Nat := fun e => match H.X.ev e with | .own _ _ _ (.acc ⟨_, .rmw _ (.wg _ b _) _ _⟩) => b | _ => 0
  have hbit {e : H.E} {t : Thread k} {r : Thread k × Nat} {j s b m : Nat} {fp : List Loc} {v : Val} (h : H.X.ev e = .own t r j (.acc ⟨fp, .rmw .weak (.wg s b m) none v⟩)) : bit e = b := by simp only [bit, h]
  -- the one line of the group
  have at_ {e : H.E} (hi : ¬H.X.IsInit e) (hl : H.X.In e (.wg c g)) : ∃ t i x v, (t.1 : Nat) = c ∧ wp t / 4 = g ∧ L.At t i x ∧ L.Special t i x (.regs (pc g)) ∧ (L.due t (i+1)).beats.filter Beat.reg = [] ∧
      H.X.ev e = .own t (t, i) 2 (.acc ⟨[.wg c g], .rmw .weak (.wg (pc g) (32 * (wp t % 4) + ln t) (2^128 - 1)) none v⟩) ∧ Protocol.name H e = .own t i 2 0 := by
    obtain ⟨t, i, x, q, v, hc, hg, hx, sp, ev, hn⟩ := L.at_wg hl hi
    have := sp.among hx (f := Beat.reg) rfl
    rw [line _ _ (H.setup.wp_lt t), hg, List.suffix_cons_iff] at this
    rcases this with e | e
    · obtain ⟨e, r⟩ := List.cons.inj e
      obtain rfl : q = pc g := by simpa using e
      exact ⟨t, i, x, v, hc, hg, hx, sp, r, ev, hn⟩
    · simp at e
  have hmask : ∀ b, (2 ^ 128 - 1).testBit b = decide (b < 128) := fun b => Nat.testBit_two_pow_sub_one ..
  obtain ⟨h1, h2⟩ := register_round H.ok (l := .wg c g) (A := set.toFinset) (site := pc g) (mask := 2 ^ 128 - 1) (bit := bit)
    (fun w hi hl => by
      obtain ⟨l, v, hw⟩ := hi
      obtain rfl : Loc.wg c g = l := by simpa [Exec.In, Exec.fp, hw] using hl
      obtain ⟨_, hz⟩ := H.initial (.wg c g)
      rw [Exec.wv, H.graph.init_unique hw hz, hz]; rfl)
    (fun w _ hl => by by_cases hi : H.X.IsInit w <;> [exact .inl hi; exact .inr ((hA w).2 ⟨hi, hl⟩)])
    (fun a ha => by
      obtain ⟨hi, hl⟩ := (hA a).1 ha
      obtain ⟨t, i, x, v, -, -, -, -, -, ev, -⟩ := at_ hi hl
      rw [hbit ev]; exact ⟨t, _, _, v, ev⟩)
    (fun a ha => by
      obtain ⟨hi, hl⟩ := (hA a).1 ha
      obtain ⟨t, i, x, v, -, -, -, -, -, ev, -⟩ := at_ hi hl
      rw [hbit ev, hmask]; have := ln_lt t; simp; omega)
    (fun a ha a' ha' e => by
      obtain ⟨hi, hl⟩ := (hA a).1 ha
      obtain ⟨hi', hl'⟩ := (hA a').1 ha'
      obtain ⟨t, i, x, v, hc, hg, hx, sp, r, ev, hn⟩ := at_ hi hl
      obtain ⟨t', i', x', v', hc', hg', hx', sp', r', ev', hn'⟩ := at_ hi' hl'
      rw [hbit ev, hbit ev'] at e
      have b1 := ln_lt t; have b2 := ln_lt t'
      obtain rfl : t = t' := by
        refine Prod.ext (Fin.ext (hc.trans hc'.symm)) (Fin.ext ?_)
        unfold wp at *; unfold ln at *; omega
      refine Protocol.name_inj H (hn.trans (Eq.trans ?_ hn'.symm))
      rcases Nat.lt_trichotomy i i' with lt | rfl | lt
      · have := sp.later sp' hx' (f := Beat.reg) rfl lt; rw [r] at this; simp at this
      · rfl
      · have := sp'.later sp hx (f := Beat.reg) rfl lt; rw [r'] at this; simp at this)
  have mode {e : H.E} (hi : ¬H.X.IsInit e) (hl : H.X.In e (.wg c g)) : H.X.Reads e ∧ H.X.obj e = true ∧ H.X.fp e = [.wg c g] := by
    obtain ⟨t, i, x, v, -, -, -, -, -, ev, -⟩ := at_ hi hl
    exact ⟨by simp [Exec.Reads, Exec.acc?, ev, Op.reads], by simp [Exec.obj, Exec.acc?, ev, Op.obj, Upd.obj], by simp [Exec.fp, ev, Ev.fp]⟩
  refine .resource (by rw [he.space]; rfl) (fun _ hi hl => ⟨(mode hi hl).1, (mode hi hl).2.1⟩)
    (fun _ _ hi hj hl hl' => .inr ⟨(mode hi hl).2.1, (mode hj hl').2.1, fun l => by rw [Exec.In, Exec.In, (mode hi hl).2.2, (mode hj hl').2.2]⟩)
    (fun {e} hi hl op hop => h1 e ((hA e).2 ⟨hi, hl⟩) op hop) fun hd a hw hi hl last => ?_
  -- every lane of the group has come
  rw [h2 (fun b hb => ?_) a ((hA a).2 ⟨hi, hl⟩) last]; · rfl
  rw [hmask, decide_eq_true_eq] at hb
  obtain ⟨t0, _, _, _, hc, hg, -⟩ := at_ hi hl
  have := H.setup.wp_lt t0
  obtain ⟨t, h1, h2, h3⟩ := H.setup.seated t0.1 (w := 4 * g + b / 32) (l := b % 32) (by omega) (Nat.mod_lt _ (by decide))
  have mem : Beat.regs (pc g) ∈ (bs t.1 (wp t)).filter Beat.reg := by rw [line _ _ (H.setup.wp_lt t), h2, show (4 * g + b / 32) / 4 = g by omega]; exact .head _
  obtain ⟨i, x, hx, sp⟩ := L.did (fin hd t) (List.mem_of_mem_filter mem) ⟨nofun, nofun⟩ rfl
  obtain ⟨p, q, v, -, r⟩ := sp.recd
  obtain ⟨f, hf⟩ := he.own_event (t := t) (i := i) (k := 2) (j := 0) (x := .acc ⟨[.wg t.1 (wp t / 4)], .rmw .weak (.wg (pc g) (32 * (wp t % 4) + ln t) (2^128 - 1)) none (x.told.own 2)⟩)
    (by rw [ownAt, hx.runs, r]; rfl)
  refine ⟨f, (hA f).2 ⟨not_init_own hf, ?_⟩, ?_⟩
  · simp only [Exec.In, Exec.fp, hf, Ev.fp, List.mem_singleton]; rw [h1, hc, h2, show (4 * g + b / 32) / 4 = g by omega]
  · rw [hbit hf, h2, h3]; omega

/-! ## The Tensor Memory -/

/-- What is left of the three steps after one. -/
def _root_.Lachesis.GatedDelta.Beat.after : Beat → List Beat
  | .take => [.give, .free]
  | .give => [.free]
  | _ => []

variable {L} in
theorem Special.step (pools : Pools bs) (s : L.Special t i x b) (hx : L.At t i x) (hb : b.tmem = true) : wp t = 4 ∧ (L.due t (i+1)).beats.filter Beat.tmem = b.after := by
  have := s.among hx hb
  rw [pools.tmem _ _ (H.setup.wp_lt t)] at this
  split at this
  · refine ⟨‹_›, ?_⟩
    simp only [List.suffix_cons_iff, List.suffix_nil] at this
    rcases this with e | e | e | e
    · obtain ⟨rfl, e'⟩ := List.cons.inj e; exact (List.cons.inj e).2
    · obtain ⟨rfl, e'⟩ := List.cons.inj e; exact (List.cons.inj e).2
    · obtain ⟨rfl, e'⟩ := List.cons.inj e; exact (List.cons.inj e).2
    · cases e
  · simp at this

/-- A step at the word that counts the Tensor Memory. -/
structure Pool (c : Nat) (t : Thread k) (i : Nat) (x : Tree.Item) (b : Beat) (n : Nat) (v : Val) (e : H.E) : Prop where
  blk : (t.1 : Nat) = c
  lane : ln t = 0
  warp : wp t = 4
  at_ : L.At t i x
  special : L.Special t i x b
  tmem : b.tmem = true
  rest : (L.due t (i+1)).beats.filter Beat.tmem = b.after
  ev : H.X.ev e = .own t (t, i) 2 (.acc ⟨[.alloc c 1], .rmw .weak (b.grab n) b.asks v⟩)
  name : Protocol.name H e = .own t i 2 0
  room : b = .take → (Cond.room 16).eval v = some true → v.fits n 16

theorem pool (pools : Pools bs) (hl : H.X.In e (.alloc c 1)) (hi : ¬H.X.IsInit e) : ∃ t i x b n v, L.Pool c t i x b n v e := by
  obtain ⟨t, i, x, b, n, v, h1, h2, hx, sp, h3, h4, h5, h6⟩ := Stall.at_alloc L hl hi
  obtain ⟨h7, h8⟩ := sp.step pools hx h3
  exact ⟨t, i, x, b, n, v, h1, h2, h7, hx, sp, h3, h8, h4, h5, h6⟩

variable {L} {n n' : Nat} {v v' : Val} {t' : Thread k}

theorem Pool.same (p : L.Pool c t i x b n v e) (p' : L.Pool c t' i' x' b' n' v' e') : t = t' := by
  refine Prod.ext (Fin.ext (p.blk.trans p'.blk.symm)) (Fin.ext ?_)
  have := p.lane; have := p.warp; have := p'.lane; have := p'.warp
  unfold wp ln at *; omega

theorem Pool.mode (p : L.Pool c t i x b n v e) : H.X.Reads e ∧ H.X.Writes e ∧ H.X.obj e = true ∧ H.X.fp e = [.alloc c 1] ∧ H.X.proxy e = .generic ∧ ¬H.X.IsInit e ∧ H.X.rv e = v := by
  have ev := p.ev
  exact ⟨by simp [Exec.Reads, Exec.acc?, ev, Op.reads], by simp [Exec.Writes, Exec.acc?, ev, Op.writes], by cases b <;> simp [Exec.obj, Exec.acc?, ev, Beat.grab, Op.obj, Upd.obj],
    by simp [Exec.fp, ev, Ev.fp], proxy_own ev, not_init_own ev, by simp [Exec.rv, Exec.acc?, ev, Op.rv?]⟩

/-- The three steps are done in their order, each once. -/
theorem Pool.order (p : L.Pool c t i x b n v e) (p' : L.Pool c t' i' x' b' n' v' e') :
    e = e' ∧ b = b' ∨ e ≠ e' ∧ (H.X.Cause e e' ∧ b'.after.length < b.after.length ∨ H.X.Cause e' e ∧ b.after.length < b'.after.length) := by
  obtain rfl := p.same p'
  have go {i i' x x' b b' n n' v v' e e'} (p : L.Pool c t i x b n v e) (p' : L.Pool c t i' x' b' n' v' e') (lt : i < i') : e ≠ e' ∧ H.X.Cause e e' ∧ b'.after.length < b.after.length := by
    have ne : e ≠ e' := by rintro rfl; have := p.name.symm.trans p'.name; simp at this; omega
    have := (p.special.later p'.special p'.at_ p'.tmem lt).length_le
    rw [p.rest, p'.rest, List.length_cons] at this
    exact ⟨ne, (BaseCause.of_po_acc (H.po p.ev p'.ev (.inl lt)) p.ev p'.ev).cause ne p.mode.2.2.2.2.1 p'.mode.2.2.2.2.1, this⟩
  rcases Nat.lt_trichotomy i i' with lt | rfl | lt
  · have := go p p' lt; exact .inr ⟨this.1, .inl this.2⟩
  · exact .inl ⟨Protocol.name_inj H (p.name.trans p'.name.symm), by have := p.special.now.symm.trans p'.special.now; exact (List.cons.inj this).1⟩
  · have := go p' p lt; exact .inr ⟨this.1.symm, .inr this.2⟩

/-- The event of a step that is done. -/
theorem Special.pool (pools : Pools bs) (s : L.Special t i x b) (hx : L.At t i x) (tm : b.tmem = true) (lane : ln t = 0) (hc : (t.1 : Nat) = c)
    (here : ∀ {z}, ownAt H.runs t i 2 0 = some z → ∃ e, H.X.ev e = .own t (t, i) 2 z) : ∃ n v e, L.Pool c t i x b n v e := by
  obtain ⟨_, _, u, -, r⟩ := s.recd
  obtain ⟨n, v, e⟩ : ∃ n v, ownAt H.runs t i 2 0 = some (.acc ⟨[.alloc t.1 1], .rmw .weak (b.grab n) b.asks v⟩) := by
    rw [ownAt, hx.runs, r]
    cases b with
    | take => simp only [Beat.tail, Tree.allocTail, lane, ite_true]; exact ⟨_, _, rfl⟩
    | give | free => simp only [Beat.tail, lane, ite_true]; exact ⟨0, _, rfl⟩
    | _ => cases tm
  obtain ⟨f, hf⟩ := here e
  obtain ⟨t', i', x', b', n', v', q⟩ := L.pool pools (e := f) (c := c) (by simp [Exec.In, Exec.fp, hf, Ev.fp, hc]) (not_init_own hf)
  have e := hf.symm.trans q.ev
  simp only [Event.own.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, ⟨-, rfl⟩, -⟩ := e
  obtain rfl : b = b' := by have := s.now.symm.trans q.special.now; exact (List.cons.inj this).1
  obtain rfl : c = t.1 := q.blk.symm
  exact ⟨n, v, f, rfl, lane, q.warp, hx, s, tm, q.rest, hf, q.name, fun e1 e2 => by
    have h1 := hf.symm.trans q.ev
    have h2 := q.room e1
    subst e1
    simp [Beat.grab] at h1
    rw [h1.1, h1.2]; exact h2 (h1.2 ▸ e2)⟩

/-- What the word holds after a step. -/
def held : Beat → Val
  | .take => .tmem [⟨TmemState.init.sizes.set 0 16, 16⟩]
  | .give => .tmem [⟨TmemState.init.sizes.set 0 16, 0⟩]
  | _ => .tmem [⟨(TmemState.init.sizes.set 0 16).set 0 0, 0⟩]

/-- A step reads what the step before it left. -/
theorem Pool.next (pools : Pools bs) (p : L.Pool c t i x b n v e) (p' : L.Pool c t' i' x' b' n' v' e') (e1 : b.after = b' :: b'.after) (w : H.X.wv e = held b) : v' = held b := by
  have m := p.mode; have m' := p'.mode
  obtain ⟨ne, h⟩ := (p.order p').resolve_left (by rintro ⟨-, rfl⟩; have := congrArg List.length e1; simp at this)
  have hc := (h.resolve_right (by rintro ⟨-, lt⟩; rw [e1] at lt; simp at lt)).1
  rw [← m'.2.2.2.2.2.2, ← w]
  refine H.ok.read_last m'.1 m'.2.2.2.2.2.1 m.2.1 m.2.2.2.2.2.1 (m.2.2.2.1.trans m'.2.2.2.1.symm) (.inl ⟨by rw [w]; cases b <;> rfl, by rw [m'.2.2.2.1]; simp⟩) ne hc fun {y l} _ hy hl hl' h1 h2 => ?_
  obtain rfl : l = .alloc c 1 := by simpa [Exec.In, m'.2.2.2.1] using hl'
  obtain ⟨_, _, _, b2, _, _, q⟩ := L.pool pools hl hy
  have o := (q.order p).resolve_left fun h => h2 h.1
  have o' := (q.order p').resolve_left fun h => h1 h.1
  have len := congrArg List.length e1
  simp only [List.length_cons] at len
  rcases o.2 with o | o
  · exact .inl o.1
  · rcases o'.2 with o' | o'
    · omega
    · exact .inr o'.1

/-- What a step reads and leaves. -/
theorem Pool.value (pools : Pools bs) (p : L.Pool c t i x b n v e) : (∀ op ∈ H.X.acc? e, op.2.defined) ∧ H.X.wv e = held b := by
  -- an earlier step has happened
  have back {b b' : Beat} {i x n v e} (p : L.Pool c t i x b n v e) (e1 : b'.after = b :: b.after) (tm : b'.tmem = true) : ∃ i' x' n' v' e', L.Pool c t i' x' b' n' v' e' := by
    have mem : b' ∈ (bs t.1 (wp t)).filter Beat.tmem := by
      rw [pools.tmem _ _ (H.setup.wp_lt t), ite_eq_left p.warp]; cases b' <;> first | (simp; done) | cases tm
    obtain ⟨A, R, e2⟩ := List.append_of_mem (List.mem_of_mem_filter mem)
    have sub := L.suffix (t := t) (Nat.zero_le i) p.at_.le
    rw [L.first] at sub
    obtain ⟨j, lt, y, hy, good, e3, e4⟩ := L.passed (t := t) (b := b') (r := R) (i := i) (by rw [L.first]; exact ⟨A, e2.symm⟩) p.at_.le (Nat.le_of_lt_succ (Nat.lt_of_not_le fun le => by
      have : b' ∈ (L.due t i).beats.filter Beat.tmem := List.mem_filter.2 ⟨(List.suffix_of_suffix_length_le ⟨A, e2.symm⟩ sub le).subset (.head _), tm⟩
      rw [p.special.kinds p.tmem, p.rest, ← e1] at this
      cases b' <;> first | (simp [Beat.after] at this; done) | cases tm))
    have sp : L.Special t j y b' := by
      rcases hy.special L (hy.one (by rw [e3, e4]) (by cases b' <;> first | rfl | cases tm)) with ⟨b2, sp⟩ | ⟨bs', e5, -⟩
      · obtain rfl : b2 = b' := by have := sp.now; rw [e3] at this; exact (List.cons.inj this).1.symm
        exact sp
      · rw [e3] at e5; have := (List.cons.inj e5).1; subst this; cases tm
    obtain ⟨n', v', e', q⟩ := sp.pool pools hy tm p.lane p.blk fun hz => H.earlier p.ev (.inl lt) hz
    exact ⟨j, y, n', v', e', q⟩
  have first {i x n v e} (p : L.Pool c t i x .take n v e) : v = .tmem [.init] ∧ n = 0 := by
    have m := p.mode
    have hv : v = .tmem [.init] := by
      rw [← m.2.2.2.2.2.2]
      refine H.ok.read_initial m.1 m.2.2.2.2.2.1 ⟨.alloc c 1, by simp [Exec.In, m.2.2.2.1]⟩ rfl (fun {y l} hy hl hl' => ?_) fun {y l} _ hy hl hl' ne => ?_
      · obtain rfl : l = .alloc c 1 := by simpa [Exec.In, m.2.2.2.1] using hl'
        obtain ⟨l, v, hw⟩ := hy
        obtain rfl : Loc.alloc c 1 = l := by simpa [Exec.In, Exec.fp, hw] using hl
        obtain ⟨_, hz⟩ := H.initial (.alloc c 1)
        rw [Exec.wv, H.graph.init_unique hw hz, hz]; rfl
      · obtain rfl : l = .alloc c 1 := by simpa [Exec.In, m.2.2.2.1] using hl'
        obtain ⟨_, _, _, b2, _, _, q⟩ := L.pool pools hl hy
        rcases ((p.order q).resolve_left fun h => ne h.1.symm).2 with o | o
        · exact o.1
        · exfalso; have := o.2; cases b2 <;> simp [Beat.after] at this
    subst hv
    have := p.room rfl (by decide)
    simp only [Val.fits, List.all_cons, List.all_nil, Bool.and_true] at this
    unfold TmemState.fits at this
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    exact ⟨rfl, by have : allocUnits = 16 := rfl; omega⟩
  have take {i x n v e} (p : L.Pool c t i x .take n v e) : (∀ op ∈ H.X.acc? e, op.2.defined) ∧ H.X.wv e = held .take := by
    obtain ⟨rfl, rfl⟩ := first p
    exact ⟨by simp [Exec.acc?, p.ev, Op.mapR]; rfl, by simp only [Exec.wv, Exec.acc?, p.ev]; rfl⟩
  have give {i x n v e} (p : L.Pool c t i x .give n v e) (q : ∃ i' x' n' v' e', L.Pool c t i' x' .take n' v' e') : (∀ op ∈ H.X.acc? e, op.2.defined) ∧ H.X.wv e = held .give := by
    obtain ⟨_, _, _, _, _, q⟩ := q
    obtain rfl := q.next pools p rfl (take q).2
    exact ⟨by simp [Exec.acc?, p.ev, Op.mapR]; rfl, by simp only [Exec.wv, Exec.acc?, p.ev]; rfl⟩
  have tm := p.tmem
  cases b with
  | take => exact take p
  | give => exact give p (back p rfl rfl)
  | free =>
    obtain ⟨_, _, _, _, _, q⟩ := back p (b' := .give) rfl rfl
    obtain rfl := q.next pools p rfl (give q (back q rfl rfl)).2
    exact ⟨by simp [Exec.acc?, p.ev, Op.mapR]; rfl, by simp only [Exec.wv, Exec.acc?, p.ev]; rfl⟩
  | _ => cases tm

variable (L) in
include L in
/-- **The word that counts the Tensor Memory is used well.** -/
theorem protect_alloc (pools : Pools bs) (he : (k.prog d).Executes H.runs H.X) (fin : (k.prog d).Complete H.runs → ∀ t, (h t).last = .done) (c : Nat) :
    H.X.Protected (.alloc c 1) ((k.prog d).Complete H.runs) := by
  refine .resource (by rw [he.space]; rfl) (fun _ hi hl => ?_) (fun _ _ hi hj hl hl' => ?_) (fun {e} hi hl => ?_) fun hd a hw hi hl last => ?_
  · obtain ⟨_, _, _, _, _, _, p⟩ := L.pool pools hl hi; exact ⟨p.mode.1, p.mode.2.2.1⟩
  · obtain ⟨_, _, _, _, _, _, p⟩ := L.pool pools hl hi; obtain ⟨_, _, _, _, _, _, q⟩ := L.pool pools hl' hj
    exact .inr ⟨p.mode.2.2.1, q.mode.2.2.1, fun l => by rw [Exec.In, Exec.In, p.mode.2.2.2.1, q.mode.2.2.2.1]⟩
  · obtain ⟨_, _, _, _, _, _, p⟩ := L.pool pools hl hi; exact (p.value pools).1
  · obtain ⟨t, i, x, b, n, v, p⟩ := L.pool pools hl hi
    have : b.after = [] := by
      have mem : Beat.free ∈ (bs t.1 (wp t)).filter Beat.tmem := by rw [pools.tmem _ _ (H.setup.wp_lt t), ite_eq_left p.warp]; simp
      obtain ⟨j, y, hy, sp⟩ := L.did (fin hd t) (List.mem_of_mem_filter mem) ⟨nofun, nofun⟩ rfl
      obtain ⟨_, _, f, q⟩ := sp.pool pools hy rfl p.lane p.blk fun hz => he.own_event hz
      rcases p.order q with ⟨-, rfl⟩ | ⟨ne, ⟨o, -⟩ | ⟨-, o⟩⟩
      · rfl
      · exact (last f (H.ok.co_of_cause hw q.mode.2.1 ⟨_, hl, by simp [Exec.In, q.mode.2.2.2.1]⟩ ne o)).elim
      · simp [Beat.after] at o
    rw [(p.value pools).2]
    have tm := p.tmem
    cases b <;> first | rfl | (simp [Beat.after] at this; done) | cases tm

end Ledger
end Paths
end Lachesis.GatedDelta
