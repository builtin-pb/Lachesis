import Kernels.Llama4RoutingNext.Host
import Proofs.Kit.Phased
import Proofs.Kit.Warp.Lanes

/-! # A thread's run against a tree of actions

`Tree` is what a thread does, as it depends on what it is told: an action with a label, and what follows each answer to it; or a place where the thread writes the words of a region, each at least once, and nothing else (`D` are those it has written). `Sim` says of a state that whatever its thread reads, it has a next step until it exits, within a bound, and follows the tree. `Sim.follow` turns a run into the tree's trace for one function of answers, record by record (`Path`).
-/

namespace Lachesis.Llama4RoutingNext
open Front

abbrev Fp := List Loc
abbrev Rec := StepOut Loc

/-- Words, each with a number. -/
abbrev Words := Fp → Nat → Prop
/-- No word. -/
def noWords : Words := fun _ _ => False

inductive Act
  | ld (k : Nat) (fps : List Fp)
  | st (fp : Fp) (n : Nat)
  | atom (fp : Fp) (n : Nat)
  | shfl (site arg : Nat) (src : Fin 32)
  | elect (site : Nat)
  | bar (site : Nat)

def Act.meets : Act → Nat | .shfl .. | .elect _ | .bar _ => 1 | _ => 0
def Act.bars : Act → Nat | .bar _ => 1 | _ => 0
/-- The line of a meeting, and whether it is a CTA barrier. -/
def Act.site : Act → Option (Nat × Bool) | .shfl p .. | .elect p => some (p, false) | .bar p => some (p, true) | _ => none

inductive Tree
  | done
  | act (σ : Nat) (a : Act) (k : List Nat → Tree)
  | free (σ : Nat) (R D : Words) (k : Tree)

inductive Item
  | act (a : Act) (ans : List Nat)
  | free (R D : Words)

/-- An action of a trace: its label, the CTA barriers and the meetings before it. -/
structure Entry where
  label : Nat
  ph : Nat
  mt : Nat
  item : Item

/-- The trace of a tree for the answers `A`. -/
def Tree.run (A : Nat → List Nat) : Tree → Nat → Nat → List Entry
  | .done, _, _ => []
  | .act σ a k, p, m => ⟨σ, p, m, .act a (A σ)⟩ :: (k (A σ)).run A (p + a.bars) (m + a.meets)
  | .free σ R D k, p, m => ⟨σ, p, m, .free R D⟩ :: k.run A p m

/-- The labels go up, from `n` on. -/
def Tree.Asc : Nat → Tree → Prop
  | _, .done => True
  | n, .act σ _ k => n ≤ σ ∧ ∀ ans, (k ans).Asc (σ + 1)
  | n, .free σ _ _ k => n ≤ σ ∧ k.Asc (σ + 1)

theorem Tree.Asc.mono {T : Tree} {n m : Nat} (h : T.Asc n) (hm : m ≤ n) : T.Asc m := by
  cases T <;> simp only [Tree.Asc] at h ⊢ <;> first | trivial | exact ⟨hm.trans h.1, h.2⟩

theorem Tree.Asc.label {A : Nat → List Nat} : ∀ {T : Tree} {n p m : Nat}, T.Asc n → ∀ x ∈ T.run A p m, n ≤ x.label
  | .done, _, _, _, _, x, hx => by simp [Tree.run] at hx
  | .act σ a k, n, p, m, h, x, hx => by
    simp only [Tree.run, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h.1
    · have := (h.2 (A σ)).label x hx; have := h.1; omega
  | .free σ R D k, n, p, m, h, x, hx => by
    simp only [Tree.run, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h.1
    · have := Tree.Asc.label (T := k) h.2 x hx; have := h.1; omega

theorem Tree.run_congr {A B : Nat → List Nat} : ∀ {T : Tree} {n p m : Nat}, T.Asc n → (∀ σ, n ≤ σ → A σ = B σ) → T.run A p m = T.run B p m
  | .done, _, _, _, _, _ => rfl
  | .act σ a k, n, p, m, h, e => by
    simp only [Tree.run]
    rw [e σ h.1, Tree.run_congr (h.2 (B σ)) fun τ hτ => e τ (by have := h.1; omega)]
  | .free σ R D k, n, p, m, h, e => by
    simp only [Tree.run]
    rw [Tree.run_congr (T := k) h.2 fun τ hτ => e τ (by have := h.1; omega)]

/-! ## Records -/

variable (k : KLaunch) (e : Env Reg Loc)

/-- A warp meeting's record: the meeting and the arrival, then the wait. -/
def meetRec (m site arg : Nat) (told : Told) : Rec :=
  ⟨[[.meet (e.meet full m) { site, arg } told.ins, .acc ⟨[e.meet full m], .rmw .weak .rendezvousArrive none (told.own 0)⟩],
    [.acc ⟨[e.meet full m], .read .weak (.wait (.reached (e.peers full))) (told.own 1)⟩]], []⟩

/-- Record `r` is action `a`'s, the `m`-th meeting if it is one, answered by `ans`. -/
inductive Did (m : Nat) : Act → List Nat → Rec → Prop
  | ld {k fps} {cs : List (Val × Nat)} (hl : cs.length = fps.length) (hc : ∀ c ∈ cs, Loaded k c.1 c.2) :
      Did m (.ld k fps) (cs.map (·.2)) ⟨[(fps.zip cs).map fun (l, v, _) => .acc ⟨l, .read .weak .ret v⟩], []⟩
  | st {fp n} : Did m (.st fp n) [] ⟨[[.acc ⟨fp, .write .weak n⟩]], []⟩
  | atom {fp n v x} (hx : Loaded 4 v x) :
      Did m (.atom fp n) [x] ⟨[[.acc ⟨fp, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 32)) [n] 4) (some .ret) v⟩]], []⟩
  | shfl {site arg src told o} (ho : told.ins src = some o) : Did m (.shfl site arg src) [o.arg] (meetRec e m site arg told)
  | elect {site told} : Did m (.elect site) [] (meetRec e m site 0 told)
  | bar {site ins u0 w0 u w} : Did m (.bar site) [] (barRec e m site ins u0 w0 u w)

/-- Record `r` is a failed meeting, and says so: another lane offered elsewhere, or the lane it listens to offered nothing. -/
inductive Failed (m : Nat) : Act → Rec → Prop
  | off {a site b arg} {ins : Offers} {q o} (hs : a.site = some (site, b)) (hq : ins q = some o)
      (ho : o.site ≠ site ∨ (b = true ∧ o.arg ≠ 0))
      (ha : (∀ s arg' src, a = .shfl s arg' src → arg = arg') ∧ (b = true → arg = 0)) : Failed m a ⟨[[.meet (e.meet full m) { site, arg } ins], [.fail]], []⟩
  | lone {site arg src told} (h : told.ins src = none) : Failed m (.shfl site arg src) (meetRec e m site arg told).fail

/-- An event that no other thread minds: a read of the parameter or of the count of active tokens, a fence, the exit. -/
def QuietEv (k : KLaunch) : Ev Loc → Prop
  | .acc ⟨fp, .read .weak .ret _⟩ => fp ≠ [] ∧ ∀ l ∈ fp, ∃ b, l = .byte parameter.name none b
  | .acc ⟨fp, .nc _⟩ => Arr.live.addr k ≠ 0 ∧ fp = word k .live 0
  | .fence (.thread ..) | .exit => True
  | _ => False

def Quiet (k : KLaunch) (r : Rec) : Prop := r.unit = [] ∧ (r.own = [] ∨ ∃ xs, r.own = [xs] ∧ ∀ x ∈ xs, QuietEv k x)

/-- Record `r` stores words of the region `R`, with their numbers. -/
def Stores (R : Words) (r : Rec) : Prop := r.unit = [] ∧ ∃ xs, r.own = [xs] ∧ ∀ x ∈ xs, ∃ fp n, x = .acc ⟨fp, .write .weak n⟩ ∧ R fp n
/-- Record `r` stores `n` at `fp`. -/
def Stored (r : Rec) (fp : Fp) (n : Nat) : Prop := ∃ j : Nat, (r.own[0]?).bind (·[j]?) = some (Ev.acc ⟨fp, .write .weak n⟩)

section
variable {k : KLaunch} {e : Env Reg Loc} {m : Nat} {a : Act} {ans : List Nat} {r : Rec}
theorem Quiet.passes (h : Quiet k r) : r.fails = false := by
  obtain ⟨-, h | ⟨xs, h, hx⟩⟩ := h
  · simp [StepOut.fails, h]
  · refine Bool.eq_false_iff.2 fun hf => ?_
    obtain ⟨st, hs, hf⟩ := StepOut.fails_iff.1 hf
    rw [h, List.mem_singleton] at hs
    exact hx _ (hs ▸ hf)
theorem Stores.passes {R : Words} (h : Stores R r) : r.fails = false := by
  obtain ⟨-, xs, h, hx⟩ := h
  refine Bool.eq_false_iff.2 fun hf => ?_
  obtain ⟨st, hs, hf⟩ := StepOut.fails_iff.1 hf
  rw [h, List.mem_singleton] at hs
  obtain ⟨_, _, h, -⟩ := hx _ (hs ▸ hf); cases h
theorem Did.passes (h : Did e m a ans r) : r.fails = false := by
  cases h <;> simp [StepOut.fails, meetRec, barRec]
theorem Failed.fails (h : Failed e m a r) : r.fails = true := by cases h <;> simp [StepOut.fails, StepOut.fail]
end

/-! ## The simulation -/

variable (Ok : TState Reg → Rec → Prop)

def Sim : Nat → TState Reg → Tree → Prop
  | 0, _, _ => False
  | n + 1, s, T => (T = .done ∧ Exited e s) ∨ (∃ σ R D K, T = .free σ R D K ∧ (∀ f n, R f n → D f n) ∧ Sim n s K) ∨
    ((∃ r z, Valid e s r z) ∧ ∀ r z, Valid e s r z → Ok s r →
      (Quiet k r ∧ z.meets = s.meets ∧ Sim n z T) ∨
      (∃ σ R D D' K, T = .free σ R D K ∧ Stores R r ∧ (∀ f n, D' f n → D f n ∨ Stored r f n) ∧ z.meets = s.meets ∧ Sim n z (.free σ R D' K)) ∨
      (∃ σ a K ans, T = .act σ a K ∧ Did e s.meets a ans r ∧ z.meets = s.meets + a.meets ∧ Sim n z (K ans)) ∨
      ∃ σ a K, T = .act σ a K ∧ Failed e s.meets a r)

variable {k e Ok}

theorem Sim.mono : ∀ {n m : Nat} {s : TState Reg} {T : Tree}, Sim k e Ok n s T → n ≤ m → Sim k e Ok m s T
  | 0, _, _, _, h, _ => h.elim
  | n + 1, 0, _, _, _, h => by omega
  | n + 1, m + 1, s, T, h, hm => by
    have hm : n ≤ m := by omega
    rcases h with h | ⟨σ, R, D, K, rfl, hl, h⟩ | ⟨hc, h⟩
    · exact .inl h
    · exact .inr (.inl ⟨σ, R, D, K, rfl, hl, h.mono hm⟩)
    · refine .inr (.inr ⟨hc, fun r z hv ho => ?_⟩)
      rcases h r z hv ho with h | ⟨σ, R, D, D', K, hT, hs, hD, hc, h⟩ | ⟨σ, a, K, ans, hT, hd, hc, h⟩ | h
      · exact .inl ⟨h.1, h.2.1, h.2.2.mono hm⟩
      · exact .inr (.inl ⟨σ, R, D, D', K, hT, hs, hD, hc, h.mono hm⟩)
      · exact .inr (.inr (.inl ⟨σ, a, K, ans, hT, hd, hc, h.mono hm⟩))
      · exact .inr (.inr (.inr h))

/-! ## Paths: the records beside the trace -/

inductive Tag | quiet | free (σ : Nat) | did (σ : Nat) | failed (σ : Nat)
  deriving DecidableEq

variable (k e)

/-- The records `rs`, beside the trace `F`, up to its rest `F'`: what each record is. -/
inductive Path : List Entry → List Rec → List Tag → List Entry → Prop
  | nil {F} : Path F [] [] F
  | quiet {F r rs ts F'} (h : Quiet k r) (p : Path F rs ts F') : Path F (r :: rs) (.quiet :: ts) F'
  | free {σ ph mt R D D' F r rs ts F'} (h : Stores R r) (hD : ∀ f n, D' f n → D f n ∨ Stored r f n) (p : Path (⟨σ, ph, mt, .free R D'⟩ :: F) rs ts F') :
      Path (⟨σ, ph, mt, .free R D⟩ :: F) (r :: rs) (.free σ :: ts) F'
  | leave {σ ph mt R D F rs ts F'} (hl : ∀ f n, R f n → D f n) (p : Path F rs ts F') : Path (⟨σ, ph, mt, .free R D⟩ :: F) rs ts F'
  | did {σ ph mt a ans F r rs ts F'} (h : Did e mt a ans r) (p : Path F rs ts F') :
      Path (⟨σ, ph, mt, .act a ans⟩ :: F) (r :: rs) (.did σ :: ts) F'
  | failed {σ ph mt a ans F r} (h : Failed e mt a r) : Path (⟨σ, ph, mt, .act a ans⟩ :: F) [r] [.failed σ] F

variable {k e}

/-- A path without a failed meeting has no record of a failure. -/
theorem Path.passes {F rs ts F'} (h : Path k e F rs ts F') (hf : ∀ σ, .failed σ ∉ ts) : ∀ r ∈ rs, r.fails = false := by
  induction h with
  | nil => simp
  | quiet h _ ih => exact List.forall_mem_cons.2 ⟨h.passes, ih fun σ hm => hf σ (.tail _ hm)⟩
  | free h _ _ ih => exact List.forall_mem_cons.2 ⟨h.passes, ih fun σ hm => hf σ (.tail _ hm)⟩
  | leave _ _ ih => exact ih hf
  | did h _ ih => exact List.forall_mem_cons.2 ⟨h.passes, ih fun σ hm => hf σ (.tail _ hm)⟩
  | failed => exact (hf _ (.head _)).elim

/-- **A run follows its tree**, up to a failure: its length is bounded, it is a path of the tree's trace for some answers, and it can go on, unless it exited, the whole trace behind it, or its last meeting failed. -/
theorem Sim.follow : ∀ {rs : List Rec} {n : Nat} {s z : TState Reg} {T : Tree} {lo ph : Nat}, Sim k e Ok n s T → T.Asc lo →
    Warp.RunP e Ok s rs z → (∀ r ∈ rs.dropLast, r.fails = false) → rs.length ≤ n ∧ ∃ A ts F', Path k e (T.run A ph s.meets) rs ts F' ∧
      (((∀ σ, .failed σ ∉ ts) ∧ ((∃ r y, Valid e z r y) ∨ (Exited e z ∧ F' = []))) ∨ ∃ σ ts', ts = ts' ++ [.failed σ]) := by
  intro rs n
  induction n generalizing rs with
  | zero => intro s z T lo ph h; exact h.elim
  | succ n ih =>
    intro s z T lo ph h ha hr hq
    have more {tg : Tag} {ts : List Tag} {F' : List Entry} (h : ∀ σ, tg ≠ .failed σ) :
        ((∀ σ, .failed σ ∉ ts) ∧ ((∃ r y, Valid e z r y) ∨ (Exited e z ∧ F' = []))) ∨ (∃ σ ts', ts = ts' ++ [.failed σ]) →
        ((∀ σ, .failed σ ∉ tg :: ts) ∧ ((∃ r y, Valid e z r y) ∨ (Exited e z ∧ F' = []))) ∨ ∃ σ ts', tg :: ts = ts' ++ [.failed σ] :=
      Or.imp (fun ⟨a, b⟩ => ⟨fun σ hm => (List.mem_cons.1 hm).elim (fun e => h σ e.symm) (a σ), b⟩) fun ⟨σ, ts', b⟩ => ⟨σ, tg :: ts', by rw [b]; rfl⟩
    rcases h with ⟨rfl, hx⟩ | ⟨σ, R, D, K, rfl, hlv, h⟩ | ⟨hc, h⟩
    · cases rs with
      | nil =>
        obtain rfl : z = s := hr
        exact ⟨by simp, fun _ => [], [], _, .nil, .inl ⟨by simp, .inr ⟨hx, rfl⟩⟩⟩
      | cons r rs =>
        obtain ⟨y, hv, -⟩ := hr
        unfold Valid at hv; rw [show e.code[s.pc]? = none from hx] at hv; exact hv.elim
    · obtain ⟨hl, A, ts, F', hp, hz⟩ := ih (ph := ph) h ha.2 hr hq
      exact ⟨by omega, A, ts, F', .leave hlv hp, hz⟩
    · cases rs with
      | nil =>
        obtain rfl : z = s := hr
        exact ⟨by simp, fun _ => [], [], _, .nil, .inl ⟨by simp, .inl hc⟩⟩
      | cons r rs =>
        obtain ⟨y, hv, ho, hr⟩ := hr
        have hq' : ∀ r ∈ rs.dropLast, r.fails = false := fun r' h' => hq r' (by cases rs with | nil => cases h' | cons => exact .tail _ h')
        rcases h r y hv ho with ⟨hs, hm, h⟩ | ⟨σ, R, D, D', K, rfl, hs, hD, hm, h⟩ | ⟨σ, a, K, ans, rfl, hd, hm, h⟩ | ⟨σ, a, K, rfl, hd⟩
        · obtain ⟨hl, A, ts, F', hp, hz⟩ := ih (ph := ph) h ha hr hq'
          exact ⟨by simpa using hl, A, _, F', .quiet hs (hm ▸ hp), more (by simp) hz⟩
        · obtain ⟨hl, A, ts, F', hp, hz⟩ := ih (ph := ph) h ha hr hq'
          exact ⟨by simpa using hl, A, _, F', .free hs hD (hm ▸ hp), more (by simp) hz⟩
        · obtain ⟨hl, A, ts, F', hp, hz⟩ := ih (ph := ph + a.bars) h (ha.2 ans) hr hq'
          let B := Function.update A σ ans
          have hB : B σ = ans := by simp [B]
          have hrun : (K ans).run A (ph + a.bars) y.meets = (K (B σ)).run B (ph + a.bars) (s.meets + a.meets) := by
            rw [hB, ← hm]
            exact Tree.run_congr (ha.2 ans) fun τ hτ => by simp [B, Function.update, show τ ≠ σ by omega]
          exact ⟨by simpa using hl, B, .did σ :: ts, F', .did (hB ▸ hd) (hrun ▸ hp), more (by simp) hz⟩
        · cases rs with
          | nil => exact ⟨by simp, fun _ => [], [.failed σ], _, .failed hd, .inr ⟨σ, [], rfl⟩⟩
          | cons r' rs => cases hd.fails.symm.trans (hq r (.head _))

end Lachesis.Llama4RoutingNext
