import Kernels.GemmListener.Trace
import Proofs.Kit.Flow.Rules
import Proofs.Kit.Lines
import Proofs.Kit.Warp.LaneStep
import Proofs.Kit.Ordinary

/-! # A thread's records against its list

`Step` says how a record takes a thread along its list. It holds whatever the thread is told: a wrong answer is one of its own answers `a`; an election or a meeting that fails lets it go on; behind a wrong base of Tensor Memory some lines have no step, and it goes on too. So the list describes also what a thread does that has been misled, and what a thread issues behind a line that failed (`Next`). `Stop` has the three things behind which it says no more: a parameter's number that is not the host's, a meeting of the opening that is not as it should be, an answer that is not the `a` of the list; the last can be chosen away, `a` being what the thread's register got (`got`).

`Go … n pc m cl q b F`: from line `pc`, with `m` of the list's meetings behind it, the numbers `b` in its registers and told `q`, a thread does within `n` steps what the list `F` says.
-/

namespace Lachesis.GemmListener
open Front Flow

/-- A thread's warp and lane, and the lane that its warp elects. -/
abbrev wp {k : KLaunch} (t : Thread k) : Nat := t.2.val / 32
abbrev ln {k : KLaunch} (t : Thread k) : Nat := t.2.val % 32
abbrev el {k : KLaunch} (t : Thread k) : Nat := chosen k t.1 (wp t)

section
variable {k : KLaunch} {d : KDecoded} {t u : Thread k}

theorem thread_ext (h1 : t.1.val = u.1.val) (h2 : wp t = wp u) (h3 : ln t = ln u) : t = u := by
  have a : t.2.val / 32 = u.2.val / 32 := h2
  have b : t.2.val % 32 = u.2.val % 32 := h3
  exact Prod.ext (Fin.ext h1) (Fin.ext (by omega))
theorem ln_lt (t : Thread k) : ln t < 32 := Nat.mod_lt _ (by decide)
theorem Setup.wp_lt (h : Setup k d) (t : Thread k) : wp t < 8 := by have := h.tid t; change t.2.val / 32 < 8; omega
theorem Setup.steps_pos (h : Setup k d) : 0 < steps k := by have := h.host.depth.1; unfold steps; omega
theorem Setup.thread (h : Setup k d) {c w l : Nat} (hc : c < k.nctas) (hw : w < 8) (hl : l < 32) : ∃ u : Thread k, u.1.val = c ∧ wp u = w ∧ ln u = l :=
  ⟨(⟨c, hc⟩, ⟨32 * w + l, by rw [h.nthreads]; omega⟩), rfl, by change (32 * w + l) / 32 = w; omega, by change (32 * w + l) % 32 = l; omega⟩

theorem not_all {ins : Offers} {p : Offer → Bool} (h : ins.all p = false) : ∃ j o, ins j = some o ∧ p o = false := by
  simp only [Offers.all, List.all_eq_false] at h
  obtain ⟨j, -, h⟩ := h
  cases hj : ins j with
  | none => rw [hj] at h; exact (h rfl).elim
  | some o => rw [hj] at h; exact ⟨j, o, hj, by simpa using h⟩
end

variable (k : KLaunch) (d : KDecoded) (t : Thread k) (a : Nat → Nat)

/-- What lane `j` offers at a meeting of the opening. -/
def offer (w : Nat) : Act → Option Nat
  | .shfl => some w
  | _ => none

/-- All lanes came to the meeting at line `p`, and offered what they should. -/
def Right (w p : Nat) (x : Act) (ins : Offers) : Prop := ∀ j : Fin 32, ∃ o, ins j = some o ∧ o.site = p ∧ ∀ v ∈ offer w x, o.arg = v

def Heeds (r : Rec) (P : Offers → Prop) : Prop := ∀ st ∈ r.own, ∀ l o ins, Ev.meet l o ins ∈ st → P ins

/-- What touches global memory at a place reckoned from the square: the load of a scale, the copy of the results. -/
def Act.glob : Act → Bool | .row _ | .colOne _ | .store .. => true | _ => false

/-- What the load of a scale leaves for a senseless square, whose scale may lie anywhere: no step, or a read of some place in global memory. -/
def Astray (r : Rec) : Prop := r = .fail ⟨[], []⟩ ∨ ∃ fp v, r = ⟨[[.acc ⟨fp, .read .weak .ret v⟩]], []⟩ ∧ fp ≠ [] ∧ ∀ l ∈ fp, ∃ i o, l = .heap i o

/-- Record `r` of a thread that was told `q` and has the list `F` before it, after `m` meetings: which entry it is (`none`: no entry's), and what is then. -/
inductive Step (m : Nat) (q : St) : List Entry → Rec → Option Entry → Nat → St → List Entry → Prop
  | quiet {F r} (h : Quiet k d r) (o : Heard k d r) : Step m q F r none m q F
  /-- The load of a scale for a senseless square: one that is no entry, and one that is. -/
  | dull {x F r} (hg : x.act.glob = true) (hv : 0 < x.v ∧ ¬Real k a (x.v - 1)) (h : Astray r) : Step m q (x :: F) r none m q (x :: F)
  | blind {x F r q'} (hv : 0 < x.v ∧ ¬Real k a (x.v - 1)) (h : Astray r) (hl : x.lead = true → q.fl = true)
      (hx : (∃ n, x.act = .row n) ∧ q' = { q with row := q'.row } ∨ (∃ n, x.act = .colOne n) ∧ q' = { q with scale := q'.scale, col := fun _ => q'.scale }) : Step m q (x :: F) r (some x) m q' F
  | did {x F r m' q'} (hm : x.m = m + q.slip) (hl : x.lead = true → q.fl = true) (h : Did k d t.1 (wp t) (ln t) x.i m x.act q r m' q')
      (ho : x.v = 0 → x.act.isMeet = true → Heeds r (Right (wp t) x.i x.act)) (ha : ∀ s v, x.act = .answer s v → ∀ fp y, r = ⟨[[.acc ⟨fp, .read .weak .ret (.num y)⟩]], []⟩ → y % 2 ^ 128 = a v)
      (hb : ∀ i n, x.act = .barSync i n → r.fails = false) : Step m q (x :: F) r (some x) m' q' F
  /-- A meeting at a barrier of the block that fails: the thread is at its end. -/
  | over {x F r m' q' i n} (hm : x.m = m + q.slip) (hl : x.lead = true → q.fl = true) (h : Did k d t.1 (wp t) (ln t) x.i m x.act q r m' q') (hx : x.act = .barSync i n) (hf : r.fails = true) : Step m q (x :: F) r (some x) m' q' []
  /-- The copy of a senseless square's results. -/
  | lost {x F j X Y Z} (hv : 0 < x.v ∧ ¬Real k a (x.v - 1)) (hx : x.act = .store j X Y Z) (hl : x.lead = true → q.fl = true) : Step m q (x :: F) (.fail ⟨[], []⟩) (some x) m q F

/-- What the register of the load just behind the state got. -/
noncomputable def got (z : State) : Nat := match Instr.dsts (text.line (z.pc - 1)).2 with | [x] => (z.regs x).getD 0 | _ => 0

/-- Record `r`, which leaves the thread at `z`, tells it something behind which its list says no more. -/
inductive Stop (m : Nat) (q : St) (z : State) : List Entry → Rec → Prop
  | param {F r} (h : Quiet k d r) (o : ¬Heard k d r) : Stop m q z F r
  | meet {x F told arg rest} (hv : x.v = 0) (hs : x.act.isMeet = true) (hm : x.m = m + q.slip) (ha : ∀ v, offer (wp t) x.act = some v → arg = v) (hg : ∀ o, x.act.given k t.1 q = some o → arg = o) (hw : ¬Right (wp t) x.i x.act told.ins) : Stop m q z (x :: F) ⟨met t.1 (wp t) m x.i arg x.act.ord told ++ rest, []⟩
  | bad {x F arg ins} (hv : x.v = 0) (hs : x.act.isMeet = true) (hm : x.m = m + q.slip) (ha : ∀ v, offer (wp t) x.act = some v → arg = v) (hg : ∀ o, x.act.given k t.1 q = some o → arg = o)
      (hb : ∃ (j : Fin 32) (o : Offer), ins j = some o ∧ (o.site ≠ x.i ∨ x.act ≠ .elect ∧ x.act ≠ .shfl ∧ x.act ≠ .clu true ∧ x.act ≠ .clu false ∧ o.arg ≠ arg)) (hw : ¬Right (wp t) x.i x.act ins) : Stop m q z (x :: F) ⟨[[.meet (.meet t.1 (wp t) full m) ⟨x.i, arg⟩ ins], [.fail]], []⟩
  | answer {x F s v u} (hx : x.act = .answer s v) (h : got z ≠ a v) : Stop m q z (x :: F) ⟨[[.acc ⟨by_ t.1 (respAt s) 16, .read .weak .ret u⟩]], []⟩

/-- What the next line may find no step for: a wrong base, a senseless square. -/
def Frail (q : St) : List Entry → Prop
  | [] => False
  | x :: _ => q.ptr ≠ 0 ∨ x.act.glob = true ∧ 0 < x.v ∧ ¬Real k a (x.v - 1)

/-- Within `n` steps the thread at `s`, told `q`, does what the list `F` says. -/
def Sim : Nat → State → St → List Entry → Prop
  | 0, _, _, _ => False
  | n + 1, s, q, F => (F = [] ∧ Exited (env k d t) s) ∨ (∃ x F', F = x :: F' ∧ x.lead = true ∧ q.fl = false ∧ Sim n s q F') ∨
    (((∃ r z, Valid (env k d t) s r z) ∨ Frail k a q F) ∧ ∀ r z, Next (env k d t) s r z →
      (∃ tg q' F', Step k d t a s.meets q F r tg z.meets q' F' ∧ Sim n z q' F') ∨ Stop k d t a s.meets q z F r)

/-- The records `rs` take the thread along its list, `ts` saying what each was, and what the thread had been told before it. -/
inductive Path : Nat → St → List Entry → List Rec → List (Option (Entry × Nat × St × St)) → Nat → St → List Entry → Prop
  | nil {m q F} : Path m q F [] [] m q F
  | skip {m q x F rs ts m' q' F'} (hl : x.lead = true) (hf : q.fl = false) (p : Path m q F rs ts m' q' F') : Path m q (x :: F) rs ts m' q' F'
  | step {m q F r tg m1 q1 F1 rs ts m' q' F'} (h : Step k d t a m q F r tg m1 q1 F1) (p : Path m1 q1 F1 rs ts m' q' F') : Path m q F (r :: rs) (tg.map (·, m, q, q1) :: ts) m' q' F'

variable {k d t a}

/-- A run by its states: `st i` stands before record `i`. -/
def Along (k : KLaunch) (d : KDecoded) (t : Thread k) (rs : List Rec) (st : Nat → State) : Prop := ∀ i r, rs[i]? = some r → Next (env k d t) (st i) r (st (i + 1))

theorem _root_.Lachesis.Issues.along {rs : List Rec} : ∀ {s z : State}, Issues (env k d t) s rs z → ∃ st, st 0 = s ∧ st rs.length = z ∧ Along k d t rs st := by
  induction rs with
  | nil => intro s z h; exact ⟨fun _ => s, rfl, h.symm, fun _ _ h => by simp at h⟩
  | cons r rs ih =>
    rintro s z ⟨y, hn, hr⟩
    obtain ⟨st, h0, h1, h2⟩ := ih hr
    refine ⟨fun i => i.casesOn s st, rfl, h1, fun i r' hr' => ?_⟩
    cases i with
    | zero => cases hr'; change Next _ s _ (st 0); rw [h0]; exact hn
    | succ i => exact h2 i r' (by simpa using hr')

/-- **What a thread issues follows its list**: up to its end, or up to a record that stops the list. -/
theorem Sim.follow : ∀ {n : Nat} {rs : List Rec} {st : Nat → State} {q : St} {F : List Entry}, Sim k d t a n (st 0) q F → Along k d t rs st →
    ∃ pre post ts m q' F', rs = pre ++ post ∧ pre.length ≤ n ∧ Path k d t a (st 0).meets q F pre ts m q' F' ∧ m = (st pre.length).meets ∧
      ((post = [] ∧ ((∃ r y, Valid (env k d t) (st pre.length) r y) ∨ Frail k a q' F' ∨ F' = [] ∧ Exited (env k d t) (st pre.length))) ∨ ∃ r post', post = r :: post' ∧ Stop k d t a m q' (st (pre.length + 1)) F' r)
  | 0, _, _, _, _, h, _ => h.elim
  | n + 1, rs, st, q, F, h, hr => by
    rcases h with ⟨rfl, he⟩ | ⟨x, F', rfl, h1, h2, h⟩ | ⟨hc, h⟩
    · cases rs with
      | nil => exact ⟨[], [], [], _, q, [], rfl, Nat.zero_le _, .nil, rfl, .inl ⟨rfl, .inr (.inr ⟨rfl, he⟩)⟩⟩
      | cons r rs =>
        rcases hr 0 r rfl with hv | hf
        · exact (Exited.stuck he _ _ hv).elim
        · exact (hf.noStep.1 he).elim
    · obtain ⟨pre, post, ts, m, q', F'', h3, h4, p, h5⟩ := Sim.follow h hr
      exact ⟨pre, post, ts, m, q', F'', h3, by omega, .skip h1 h2 p, h5⟩
    · cases rs with
      | nil => exact ⟨[], [], [], _, q, F, rfl, Nat.zero_le _, .nil, rfl, .inl ⟨rfl, hc.imp_right .inl⟩⟩
      | cons r rs =>
        rcases h r _ (hr 0 r rfl) with ⟨tg, q', F', hd, h⟩ | hs
        · obtain ⟨pre, post, ts, m, q'', F'', h1, h2, p, h3⟩ := Sim.follow (st := fun i => st (i + 1)) h fun i r' hr' => hr (i + 1) r' (by simpa using hr')
          exact ⟨r :: pre, post, _ :: ts, m, q'', F'', by rw [h1]; rfl, Nat.succ_le_succ h2, .step hd p, h3⟩
        · exact ⟨[], r :: rs, [], _, q, F, rfl, Nat.zero_le _, .nil, rfl, .inr ⟨r, rs, rfl, hs⟩⟩

theorem Sim.mono : ∀ {n n' : Nat} {s : State} {q : St} {F : List Entry}, Sim k d t a n s q F → n ≤ n' → Sim k d t a n' s q F
  | 0, _, _, _, _, h, _ => h.elim
  | _ + 1, 0, _, _, _, _, h => (Nat.not_succ_le_zero _ h).elim
  | n + 1, n' + 1, s, q, F, h, hn => by
    have hn := Nat.le_of_succ_le_succ hn
    rcases h with h | ⟨x, F', h1, h2, h3, h⟩ | ⟨hc, h⟩
    · exact .inl h
    · exact .inr (.inl ⟨x, F', h1, h2, h3, h.mono hn⟩)
    · exact .inr (.inr ⟨hc, fun r z hv => (h r z hv).imp_left fun ⟨tg, q', F', hd, h⟩ => ⟨tg, q', F', hd, h.mono hn⟩⟩)

/-! ## Walking along the text -/

variable (k d t a)

/-- A state at line `pc`, `m` of the list's meetings behind it, after `cl` steps at the cluster's barrier, told `q`, with the registers `b`. -/
structure At (s : State) (pc m cl : Nat) (q : St) (b : Regs) : Prop where
  pc : s.pc = pc
  mt : m = s.meets + q.slip
  kn : Knows s b
  clu : s.clu = cl

def Go (n pc m cl : Nat) (q : St) (b : Regs) (F : List Entry) : Prop := ∀ s, At s pc m cl q b → Sim k d t a n s q F

variable {k d t a} {n pc m cl : Nat} {q : St} {b b' : Regs} {F F' : List Entry} {g : Guard Reg} {i : Instr Reg} {s : State}

/-- Where the thread's shared memory is, among the cluster's. -/
abbrev win {k : KLaunch} (t : Thread k) : Nat := rk k t.1 * 2 ^ 24
theorem Setup.text (h : Setup k d) (t : Thread k) : OfText (env k d t) text.line 1952 (win t) := ⟨h.code t, h.window t⟩

theorem At.fetch (hs : At s pc m cl q b) (h : Setup k d) {l : Flow.Line} (hp : Nat.blt pc 1952 = true) (hc : text.line pc = l) : (env k d t).code[s.pc]? = some l := by
  rw [hs.pc, ← hc]; exact h.code t hp
theorem At.next (h : At s pc m cl q b) : At s.adv (pc + 1) m cl q b := ⟨congrArg (· + 1) h.pc, h.mt, h.kn, h.clu⟩
theorem At.set (h : At s pc m cl q b) (x v : Nat) : At (s.set x v) pc m cl q ((x, v) :: b) := ⟨h.pc, h.mt, h.kn.add x v, h.clu⟩
theorem At.opd (hs : At s pc m cl q b) (h : Setup k d) {a : Src Reg} {v : Nat} (he : opd (win t) b a = some v) : s.val (env k d t) a = some v := hs.kn.opd (h.text t) he
theorem At.guard (hs : At s pc m cl q b) {r v : Nat} (hv : b.lookup r = some v) : Guard.eval (env k d t) s (some (r, true)) = some (v != 0) := by
  simp [Guard.eval, TState.val, hs.kn hv]

theorem Go.mono {n' : Nat} (h : Go k d t a n pc m cl q b F) (hn : n ≤ n') : Go k d t a n' pc m cl q b F := fun s hs => (h s hs).mono hn

/-- Keep some registers. -/
theorem Go.sel (hb : Keeps b b') (h : Go k d t a n pc m cl q b' F) : Go k d t a n pc m cl q b F := fun s hs =>
  h s ⟨hs.pc, hs.mt, fun _ _ hx => hs.kn (hb.lookup hx), hs.clu⟩

/-- What only the elected lane does, another passes over. -/
theorem Go.leave {x : Entry} (hx : x.lead = true) (hf : q.fl = false) (h : Go k d t a n pc m cl q b F) : Go k d t a (n + 1) pc m cl q b (x :: F) := fun s hs => .inr (.inl ⟨x, F, rfl, hx, hf, h s hs⟩)

/-- Where the line has a step, what comes next is one. -/
theorem next_valid {e : Env Nat Loc} {s z : State} {r : Rec} (can : ∃ r z, Valid e s r z) (h : Next e s r z) : Valid e s r z :=
  h.resolve_right fun hf => let ⟨_, _, hv⟩ := can; hf.noStep.2 _ _ hv

/-- **A line that makes a record**: the step can be made, and what it gives is as the list has it, or stops it. -/
theorem Go.step (h : Setup k d) (hp : Nat.blt pc 1952 = true) (hc : text.line pc = (none, i)) (can : ∀ s, At s pc m cl q b → Can (env k d t) s i)
    (did : ∀ s r z, At s pc m cl q b → Took (env k d t) s i r z → (∃ tg q' pc' m' cl' b' F', Step k d t a s.meets q F r tg z.meets q' F' ∧ At z pc' m' cl' q' b' ∧ Go k d t a n pc' m' cl' q' b' F') ∨ Stop k d t a s.meets q z F r) :
    Go k d t a (n + 1) pc m cl q b F := fun s hs => by
  have hl := hs.fetch (t := t) h hp hc
  have hv := (can s hs).valid hl rfl
  refine .inr (.inr ⟨.inl hv, fun r z hn => ?_⟩)
  exact (did s r z hs (took hl rfl (next_valid hv hn))).imp_left fun ⟨tg, q', _, _, _, _, F', hd, hz, cont⟩ => ⟨tg, q', F', hd, cont z hz⟩

/-- **A line that may have no step**: then its failure alone is its record, and the thread goes on at the next line, the numbers that the line would have written being any. -/
theorem Go.frail (h : Setup k d) (hp : Nat.blt pc 1952 = true) (hc : text.line pc = (none, i)) (hf : Frail k a q F) (set : ∀ x ∈ i.srcs, ∃ v, opd (win t) b x = some v) (hh : i.holds = false)
    (did : ∀ s r z, At s pc m cl q b → Took (env k d t) s i r z → (∃ tg q' pc' m' cl' b' F', Step k d t a s.meets q F r tg z.meets q' F' ∧ At z pc' m' cl' q' b' ∧ Go k d t a n pc' m' cl' q' b' F') ∨ Stop k d t a s.meets q z F r)
    (fell : ∀ s, At s pc m cl q b → ∀ vs : Nat → Nat, ∃ tg q' m' F', Step k d t a s.meets q F (.fail ⟨[], []⟩) tg s.meets q' F' ∧ m' = s.meets + q'.slip ∧ Go k d t a n (pc + 1) m' cl q' (i.dsts.map (fun x => (x, vs x)) ++ b) F') :
    Go k d t a (n + 1) pc m cl q b F := fun s hs => by
  have hl := hs.fetch (t := t) h hp hc
  refine .inr (.inr ⟨.inr hf, fun r z hn => ?_⟩)
  rcases hn with hv | hfl
  · exact (did s r z hs (took hl rfl hv)).imp_left fun ⟨tg, q', _, _, _, _, F', hd, hz, cont⟩ => ⟨tg, q', F', hd, cont z hz⟩
  · obtain ⟨rfl, hu, hr⟩ := hfl.of_set hl fun x hx => by
      obtain ⟨v, hv⟩ := set x (by simpa [Guard.srcs] using hx)
      rw [hs.opd h hv]; rfl
    obtain ⟨tg, q', m', F', hst, hm, cont⟩ := fell s hs fun x => (z.regs x).getD 0
    have hz : z.meets = s.meets := by rw [hu]
    refine .inl ⟨tg, q', F', by rw [hz]; exact hst, cont z ⟨?_, by rw [hz]; exact hm, ?_, by rw [hu]; exact hs.clu⟩⟩
    · rw [hu]; simp [hh, hs.pc]
    · intro x v hx
      rw [List.lookup_append] at hx
      by_cases hm : x ∈ i.dsts
      · have h1 := hr x; rw [ite_eq_left hm] at h1
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h1
        have : ∀ (l : List Nat), x ∈ l → (l.map (fun x => (x, (z.regs x).getD 0))).lookup x = some ((z.regs x).getD 0) := by
          intro l; induction l with
          | nil => exact nofun
          | cons y l ih =>
            intro hm
            by_cases e : x = y
            · subst e; simp [List.lookup_cons]
            · rw [List.map_cons, List.lookup_cons, beq_eq_false_iff_ne.2 e]; exact ih ((List.mem_cons.1 hm).resolve_left e)
        rw [this _ hm] at hx
        cases hx; simp [hy]
      · have : ∀ (l : List Nat), x ∉ l → (l.map (fun x => (x, (z.regs x).getD 0))).lookup x = none := by
          intro l; induction l with
          | nil => exact fun _ => rfl
          | cons y l ih =>
            intro hm
            rw [List.mem_cons, not_or] at hm
            rw [List.map_cons, List.lookup_cons, beq_eq_false_iff_ne.2 hm.1]; exact ih hm.2
        rw [this _ hm, Option.none_or] at hx
        have h1 := hr x; rw [ite_eq_right hm] at h1
        rw [h1]; exact hs.kn hx

/-- A line that makes no record. -/
theorem Go.silent {pc' : Nat} (h : Setup k d) (hp : Nat.blt pc 1952 = true) (hc : text.line pc = (g, i))
    (hg : ∀ s, At s pc m cl q b → g.eval (env k d t) s = some true) (can : ∀ s, At s pc m cl q b → Can (env k d t) s i)
    (did : ∀ s r z, At s pc m cl q b → Took (env k d t) s i r z → r = ⟨[], []⟩ ∧ ∃ b', At z pc' m cl q b' ∧ Go k d t a n pc' m cl q b' F) : Go k d t a (n + 1) pc m cl q b F := fun s hs => by
  have hl := hs.fetch (t := t) h hp hc
  have hv := (can s hs).valid hl (hg s hs)
  refine .inr (.inr ⟨.inl hv, fun r z hn => .inl ?_⟩)
  obtain ⟨rfl, b', hz, cont⟩ := did s r z hs (took hl (hg s hs) (next_valid hv hn))
  have : z.meets = s.meets := by have h1 := hs.mt; have h2 := hz.mt; omega
  exact ⟨none, q, F, by rw [this]; exact .quiet ⟨rfl, .inl rfl⟩ fun _ h => (by cases h), cont z hz⟩

/-- A line whose guard does not hold. -/
theorem Go.skip (h : Setup k d) (hp : Nat.blt pc 1952 = true) (hc : text.line pc = (g, i))
    (hg : ∀ s, At s pc m cl q b → g.eval (env k d t) s = some false) (cont : Go k d t a n (pc + 1) m cl q b F) : Go k d t a (n + 1) pc m cl q b F := fun s hs => by
  obtain ⟨can, after⟩ := Flow.skip (hs.fetch (t := t) h hp hc) (hg s hs)
  refine .inr (.inr ⟨.inl ⟨_, _, can⟩, fun r z hn => .inl ?_⟩)
  obtain ⟨rfl, rfl⟩ := after r z (next_valid ⟨_, _, can⟩ hn)
  exact ⟨none, q, F, .quiet ⟨rfl, .inl rfl⟩ fun _ h => (by cases h), cont _ hs.next⟩

/-! ## Arithmetic -/

section
variable {o : AluOp} {x r w v : Nat} {as : List (Src Nat)} {ns : List Nat}

theorem alu_can (h : Setup k d) (hs : At s pc m cl q b) (hv : vals (win t) b as = some ns) (hl : as.length = o.arity) (hg : o.gives ns v) : Can (env k d t) s (.alu o x as) :=
  ⟨.all, .all v, ⟨[], []⟩, (s.set x v).adv, by simp [Instr.step, hs.kn.opds (h.text t) hv, hl, guard, hg]⟩

theorem alu_did (h : Setup k d) (hs : At s pc m cl q b) (hv : vals (win t) b as = some ns) (hl : as.length = o.arity) {r z} (ht : Took (env k d t) s (.alu o x as) r z) :
    r = ⟨[], []⟩ ∧ ∃ v, o.gives ns v ∧ At z (pc + 1) m cl q ((x, v) :: b) := by
  obtain ⟨_, c, hc⟩ := ht
  simp only [Instr.step, hs.kn.opds (h.text t) hv, hl, Option.bind_eq_bind, Option.bind_some, true_and, Option.bind_eq_some_iff, Option.guard_eq_some', Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hc
  obtain ⟨_, hg, rfl, rfl⟩ := hc
  exact ⟨rfl, _, hg, (hs.set x _).next⟩

/-- A line whose result the model leaves open. -/
theorem Go.any (h : Setup k d) (hp : Nat.blt pc 1952 = true) (hc : text.line pc = (none, .alu o x as)) (hs : vals (win t) b as = some ns) (hl : as.length = o.arity) (he : ∃ v, o.gives ns v)
    (cont : ∀ v, o.gives ns v → Go k d t a n (pc + 1) m cl q ((x, v) :: b) F) : Go k d t a (n + 1) pc m cl q b F :=
  .silent (pc' := pc + 1) h hp hc (fun _ _ => rfl) (fun _ ha => alu_can h ha hs hl he.choose_spec) fun _ _ _ ha ht =>
    let ⟨e1, v, hv, hz⟩ := alu_did h ha hs hl ht
    ⟨e1, _, hz, cont v hv⟩

theorem Go.alu (h : Setup k d) (hp : Nat.blt pc 1952 = true) (hc : text.line pc = (none, .alu o x as)) (hs : vals (win t) b as = some ns) (hl : as.length = o.arity) (hu : o.unspec ns = none) (hw : o.apply ns = w)
    (cont : Go k d t a n (pc + 1) m cl q ((x, w) :: b) F) : Go k d t a (n + 1) pc m cl q b F :=
  .any h hp hc hs hl ⟨w, (gives_apply hu).2 hw.symm⟩ fun v hv => by rw [(gives_apply hu).1 hv, hw]; exact cont

theorem Go.aluYes (h : Setup k d) (hp : Nat.blt pc 1952 = true) (hc : text.line pc = (some (r, true), .alu o x as)) (hr : b.lookup r = some w) (hs : vals (win t) b as = some ns) (hl : as.length = o.arity)
    (hu : o.unspec ns = none) (hv : o.apply ns = v) (hw : w ≠ 0) (cont : Go k d t a n (pc + 1) m cl q ((x, v) :: b) F) : Go k d t a (n + 1) pc m cl q b F :=
  .silent (pc' := pc + 1) h hp hc (fun s ha => by rw [ha.guard hr]; simp [hw]) (fun _ ha => alu_can h ha hs hl ((gives_apply hu).2 hv.symm)) fun _ _ _ ha ht => by
    obtain ⟨e1, u, hg, hz⟩ := alu_did h ha hs hl ht
    rw [(gives_apply hu).1 hg, hv] at hz
    exact ⟨e1, _, hz, cont⟩

theorem Go.unpack {y : Nat} {a' : Src Nat} (h : Setup k d) (hp : Nat.blt pc 1952 = true) (hc : text.line pc = (none, .unpack 32 [x, y] a')) (ha : opd (win t) b a' = some v)
    (cont : Go k d t a n (pc + 1) m cl q ((y, bits v 32 32) :: (x, bits v 0 32) :: b) F) : Go k d t a (n + 1) pc m cl q b F := by
  refine .silent (pc' := pc + 1) h hp hc (fun _ _ => rfl) (fun s hs => ⟨.all, .all, ⟨[], []⟩, ((s.set x (bits v 0 32)).set y (bits v 32 32)).adv, by rw [Instr.step, hs.opd h ha]; rfl⟩) fun s r z hs ⟨_, _, hc⟩ => ?_
  rw [Instr.step, hs.opd h ha] at hc; cases hc
  exact ⟨rfl, _, ((hs.set _ _).set _ _).next, cont⟩
end

/-! ## Branches -/

section
variable {r w j : Nat}

theorem Go.jump (h : Setup k d) (hp : Nat.blt pc 1952 = true) (hc : text.line pc = (none, .bra j)) (cont : Go k d t a n j m cl q b F) : Go k d t a (n + 1) pc m cl q b F := by
  refine .silent (pc' := j) h hp hc (fun _ _ => rfl) (fun s _ => ⟨.all, .all, _, _, rfl⟩) fun s r z ha ⟨_, _, hc⟩ => ?_
  cases hc
  exact ⟨rfl, b, ⟨rfl, ha.mt, ha.kn, ha.clu⟩, cont⟩

theorem Go.taken (h : Setup k d) (hp : Nat.blt pc 1952 = true) (hc : text.line pc = (some (r, true), .bra j)) (hr : b.lookup r = some w) (hw : w ≠ 0) (yes : Go k d t a n j m cl q b F) : Go k d t a (n + 1) pc m cl q b F := by
  refine .silent (pc' := j) h hp hc (fun s ha => by rw [ha.guard hr]; simp [hw]) (fun s _ => ⟨.all, .all, _, _, rfl⟩) fun s r z ha ⟨_, _, hc⟩ => ?_
  cases hc
  exact ⟨rfl, b, ⟨rfl, ha.mt, ha.kn, ha.clu⟩, yes⟩

theorem Go.past (h : Setup k d) (hp : Nat.blt pc 1952 = true) (hc : text.line pc = (some (r, true), i)) (hr : b.lookup r = some w) (hw : w = 0) (no : Go k d t a n (pc + 1) m cl q b F) : Go k d t a (n + 1) pc m cl q b F :=
  .skip h hp hc (fun s hs => by rw [hs.guard hr, hw]; rfl) no

end

end Lachesis.GemmListener
