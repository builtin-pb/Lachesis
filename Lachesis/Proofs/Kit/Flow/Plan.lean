import Proofs.Kit.Warp.Lanes

/-!
# A thread's run against a plan

A plan says what a thread does without saying how: over states `Q` of the kernel's own (a list of what is to come; a tree, where what comes next hangs on what the thread is told), which record makes it go where (`does`), and which it may skip to without a record. `Sim n s q` says of a thread at `s` with the plan at `q` that, whatever its reads return, it has a next step until the plan ends, within `n` steps, and makes the plan's records. The kernel's text is followed once, for `Sim` (`Rules`); `Sim.follow` then reads any run, whole or stopped or failing, as a path of the plan. Two examples: `script` (`Kernels/MoeGemm/Sim.lean`), a list; `treePlan` (`Kernels/Llama4Routing/Tree.lean`), a tree.
-/

namespace Lachesis.Flow

variable {L Q T : Type}

/-- What a thread is to do, each record with a tag that tells what it was. `m` and `m'` count the thread's warp meetings before the record and after it. -/
structure Plan (L Q T : Type) where
  /-- At `q`, record `r` is as planned. -/
  does : (m : Nat) → (q : Q) → (r : StepOut L) → T → (m' : Nat) → (q' : Q) → Prop
  /-- At `q` the plan may be taken to be at `q'`, with no record. -/
  skips : Q → Q → Prop := fun _ _ => False
  /-- Nothing is left to do, and the thread's state is one without a step: it exited, or is at a trap. -/
  ends : Q → TState Nat → Prop
  /-- At `q`, record `r` ends what the plan can say: something it was told is not as it should be. -/
  stops : Nat → Q → StepOut L → T → Prop
  /-- The tag of a line that makes no record. -/
  idle : T
  idles : ∀ m q, does m q ⟨[], []⟩ idle m q

/-- From `s`, within `n` steps, the thread does what the plan says from `q`, as far as what its steps read is as `Ok` says. -/
def Sim (e : Env Nat L) (Ok : TState Nat → StepOut L → Prop) (P : Plan L Q T) : Nat → TState Nat → Q → Prop
  | 0, _, _ => False
  | n + 1, s, q => (P.ends q s ∧ ∀ r z, ¬Valid e s r z) ∨ (∃ q', P.skips q q' ∧ Sim e Ok P n s q') ∨
    ((∃ r z, Valid e s r z) ∧ ∀ r z, Valid e s r z → Ok s r →
      (∃ tg q', P.does s.meets q r tg z.meets q' ∧ Sim e Ok P n z q') ∨ ∃ tg, P.stops s.meets q r tg)

/-- The records `rs` take the plan from `q`, after `m` meetings, to `q'`, after `m'`; `ts` are their tags. -/
inductive Plan.Path (P : Plan L Q T) : Nat → Q → List (StepOut L) → List T → Nat → Q → Prop
  | nil {m q} : Plan.Path P m q [] [] m q
  | skip {m q q' rs ts m' q''} (h : P.skips q q') (p : Plan.Path P m q' rs ts m' q'') : Plan.Path P m q rs ts m' q''
  | does {m q r tg m' q' rs ts m'' q''} (h : P.does m q r tg m' q') (p : Plan.Path P m' q' rs ts m'' q'') : Plan.Path P m q (r :: rs) (tg :: ts) m'' q''

variable {e : Env Nat L} {Ok : TState Nat → StepOut L → Prop} {P : Plan L Q T}

theorem Sim.mono : ∀ {n n' : Nat} {s : TState Nat} {q : Q}, Sim e Ok P n s q → n ≤ n' → Sim e Ok P n' s q
  | 0, _, _, _, h, _ => h.elim
  | _ + 1, 0, _, _, _, h => (Nat.not_succ_le_zero _ h).elim
  | n + 1, n' + 1, s, q, h, hn => by
    have hn := Nat.le_of_succ_le_succ hn
    rcases h with h | ⟨q', hs, h⟩ | ⟨hc, h⟩
    · exact .inl h
    · exact .inr (.inl ⟨q', hs, h.mono hn⟩)
    · exact .inr (.inr ⟨hc, fun r z hv ho => (h r z hv ho).imp_left fun ⟨tg, q', hd, h⟩ => ⟨tg, q', hd, h.mono hn⟩⟩)

theorem runP_of {R : TState Nat → StepOut L → Prop} (hR : ∀ s r, R s r) : ∀ {rs : List (StepOut L)} {s z : TState Nat}, Run e s rs z → Warp.RunP e R s rs z
  | [], _, _, h => h
  | _ :: _, _, _, ⟨y, hv, h⟩ => ⟨y, hv, hR _ _, runP_of hR h⟩

/-- **A run follows its plan**: of its records, `pre` are a path of the plan, no more than the bound; then the thread can go on, or the plan is at its end, or the next record, within the bound, stops it. -/
theorem Sim.follow : ∀ {n : Nat} {rs : List (StepOut L)} {s z : TState Nat} {q : Q}, Sim e Ok P n s q → Warp.RunP e Ok s rs z →
    ∃ pre post ts m q', rs = pre ++ post ∧ pre.length ≤ n ∧ P.Path s.meets q pre ts m q' ∧
      ((post = [] ∧ ((∃ r y, Valid e z r y) ∨ P.ends q' z)) ∨ pre.length < n ∧ ∃ r post' tg, post = r :: post' ∧ P.stops m q' r tg) := by
  intro n
  induction n with
  | zero => intro rs s z q h; exact h.elim
  | succ n ih =>
    intro rs s z q h hr
    rcases h with ⟨he, hn⟩ | ⟨q', hs, h⟩ | ⟨hc, h⟩
    · cases rs with
      | nil => obtain rfl : z = s := hr; exact ⟨[], [], [], _, q, rfl, Nat.zero_le _, .nil, .inl ⟨rfl, .inr he⟩⟩
      | cons r rs => obtain ⟨y, hv, -⟩ := hr; exact (hn _ _ hv).elim
    · obtain ⟨pre, post, ts, m, q'', h1, h2, p, h3⟩ := ih h hr
      exact ⟨pre, post, ts, m, q'', h1, by omega, .skip hs p, h3.imp_right (.imp_left fun h => by omega)⟩
    · cases rs with
      | nil => obtain rfl : z = s := hr; exact ⟨[], [], [], _, q, rfl, Nat.zero_le _, .nil, .inl ⟨rfl, .inl hc⟩⟩
      | cons r rs =>
        obtain ⟨y, hv, ho, hr⟩ := hr
        rcases h r y hv ho with ⟨tg, q', hd, h⟩ | ⟨tg, hs⟩
        · obtain ⟨pre, post, ts, m, q'', h1, h2, p, h3⟩ := ih h hr
          exact ⟨r :: pre, post, tg :: ts, m, q'', by rw [h1]; rfl, Nat.succ_le_succ h2, .does hd p, h3.imp_right (.imp_left Nat.succ_lt_succ)⟩
        · exact ⟨[], r :: rs, [], _, q, rfl, Nat.zero_le _, .nil, .inr ⟨Nat.succ_pos _, r, rs, tg, rfl, hs⟩⟩

end Lachesis.Flow
