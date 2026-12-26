import Kernels.Llama4Routing.Code
import Proofs.Kit.Phased
import Proofs.Kit.Flow.Plan

/-! # A thread's run against a tree of actions

`Tree` is what a thread does, as it depends on what it is told: an action with a label, and what follows each answer to it; or a place where the thread writes the words of a region, each at least once, and nothing else (`D` are those it has written). `treePlan` makes a plan of it (`Proofs/Kit/Flow/Plan`). `follow` turns a run into the tree's trace for one function of answers, record by record (`Path`).
-/

namespace Lachesis.Llama4Routing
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

variable (e : Env Reg Loc)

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

/-- An event that no other thread minds: a read of the parameter, a fence, the exit. -/
def QuietEv : Ev Loc → Prop
  | .acc ⟨fp, .read .weak .ret _⟩ => fp ≠ [] ∧ ∀ l ∈ fp, ∃ b, l = .byte parameter.name none b
  | .fence (.thread ..) | .exit => True
  | _ => False

def Quiet (r : Rec) : Prop := r.unit = [] ∧ (r.own = [] ∨ ∃ xs, r.own = [xs] ∧ ∀ x ∈ xs, QuietEv x)

/-- Record `r` stores words of the region `R`, with their numbers. -/
def Stores (R : Words) (r : Rec) : Prop := r.unit = [] ∧ ∃ xs, r.own = [xs] ∧ ∀ x ∈ xs, ∃ fp n, x = .acc ⟨fp, .write .weak n⟩ ∧ R fp n
/-- Record `r` stores `n` at `fp`. -/
def Stored (r : Rec) (fp : Fp) (n : Nat) : Prop := ∃ j : Nat, (r.own[0]?).bind (·[j]?) = some (Ev.acc ⟨fp, .write .weak n⟩)

section
variable {e : Env Reg Loc} {m : Nat} {a : Act} {ans : List Nat} {r : Rec}
theorem Quiet.passes (h : Quiet r) : r.fails = false := by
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

/-! ## Paths: the records beside the trace -/

inductive Tag | quiet | free (σ : Nat) | did (σ : Nat) | failed (σ : Nat)
  deriving DecidableEq

/-- The records `rs`, beside the trace `F`, up to its rest `F'`: what each record is. -/
inductive Path : List Entry → List Rec → List Tag → List Entry → Prop
  | nil {F} : Path F [] [] F
  | quiet {F r rs ts F'} (h : Quiet r) (p : Path F rs ts F') : Path F (r :: rs) (.quiet :: ts) F'
  | free {σ ph mt R D D' F r rs ts F'} (h : Stores R r) (hD : ∀ f n, D' f n → D f n ∨ Stored r f n) (p : Path (⟨σ, ph, mt, .free R D'⟩ :: F) rs ts F') :
      Path (⟨σ, ph, mt, .free R D⟩ :: F) (r :: rs) (.free σ :: ts) F'
  | leave {σ ph mt R D F rs ts F'} (hl : ∀ f n, R f n → D f n) (p : Path F rs ts F') : Path (⟨σ, ph, mt, .free R D⟩ :: F) rs ts F'
  | did {σ ph mt a ans F r rs ts F'} (h : Did e mt a ans r) (p : Path F rs ts F') :
      Path (⟨σ, ph, mt, .act a ans⟩ :: F) (r :: rs) (.did σ :: ts) F'
  | failed {σ ph mt a ans F r} (h : Failed e mt a r) : Path (⟨σ, ph, mt, .act a ans⟩ :: F) [r] [.failed σ] F

variable {e}

/-- A path without a failed meeting has no record of a failure. -/
theorem Path.passes {F rs ts F'} (h : Path e F rs ts F') (hf : ∀ σ, .failed σ ∉ ts) : ∀ r ∈ rs, r.fails = false := by
  induction h with
  | nil => simp
  | quiet h _ ih => exact List.forall_mem_cons.2 ⟨h.passes, ih fun σ hm => hf σ (.tail _ hm)⟩
  | free h _ _ ih => exact List.forall_mem_cons.2 ⟨h.passes, ih fun σ hm => hf σ (.tail _ hm)⟩
  | leave _ _ ih => exact ih hf
  | did h _ ih => exact List.forall_mem_cons.2 ⟨h.passes, ih fun σ hm => hf σ (.tail _ hm)⟩
  | failed => exact (hf _ (.head _)).elim

/-! ## The tree as a plan -/

/-- The tree as a plan: a record is quiet, a store into the region, or the action's; a failed meeting stops it. -/
def treePlan (e : Env Reg Loc) : Flow.Plan Loc Tree Tag where
  does m q r tg m' q' := match tg with
    | .quiet => Quiet r ∧ m' = m ∧ q' = q
    | .free σ => ∃ R D D' k, q = .free σ R D k ∧ Stores R r ∧ (∀ f n, D' f n → D f n ∨ Stored r f n) ∧ m' = m ∧ q' = .free σ R D' k
    | .did σ => ∃ a k ans, q = .act σ a k ∧ Did e m a ans r ∧ m' = m + a.meets ∧ q' = k ans
    | .failed _ => False
  skips q q' := ∃ σ R D, q = .free σ R D q' ∧ ∀ f n, R f n → D f n
  ends q s := q = .done ∧ Exited e s
  stops m q r tg := ∃ σ a k, q = .act σ a k ∧ tg = .failed σ ∧ Failed e m a r
  idle := .quiet
  idles _ _ := ⟨⟨rfl, .inl rfl⟩, rfl, rfl⟩

/-- A path of the plan is one of the trace, for some answers; its rest is the trace of the tree's rest. -/
theorem Path.of_tree {m m' : Nat} {T T' : Tree} {rs : List Rec} {ts : List Tag} (p : (treePlan e).Path m T rs ts m' T') : ∀ {lo : Nat} (ph : Nat), T.Asc lo →
    ∃ A F', Path e (T.run A ph m) rs ts F' ∧ (∃ A' ph', F' = T'.run A' ph' m') ∧ ∀ σ, .failed σ ∉ ts := by
  induction p with
  | nil => exact fun ph _ => ⟨fun _ => [], _, .nil, ⟨_, _, rfl⟩, by simp⟩
  | skip h _ ih =>
    intro lo ph ha
    obtain ⟨σ, R, D, rfl, hl⟩ := h
    obtain ⟨A, F', p, h'⟩ := ih ph ha.2
    exact ⟨A, F', .leave hl p, h'⟩
  | @does m q r tg m' q' rs ts m'' q'' h _ ih =>
    intro lo ph ha
    have no {ts : List Tag} (h : ∀ σ, tg ≠ .failed σ) (h' : ∀ σ, .failed σ ∉ ts) : ∀ σ, .failed σ ∉ tg :: ts := fun σ hm => (List.mem_cons.1 hm).elim (fun e => h σ e.symm) (h' σ)
    cases tg with
    | quiet =>
      obtain ⟨hq, rfl, rfl⟩ := h
      obtain ⟨A, F', p, h', hf⟩ := ih ph ha
      exact ⟨A, F', .quiet hq p, h', no nofun hf⟩
    | free σ =>
      obtain ⟨R, D, D', k, rfl, hs, hD, rfl, rfl⟩ := h
      obtain ⟨A, F', p, h', hf⟩ := ih ph ha
      exact ⟨A, F', .free hs hD p, h', no nofun hf⟩
    | did σ =>
      obtain ⟨a, k, ans, rfl, hd, rfl, rfl⟩ := h
      obtain ⟨A, F', p, h', hf⟩ := ih (ph + a.bars) (ha.2 ans)
      let B := Function.update A σ ans
      have hB : B σ = ans := by simp [B]
      have hrun : (k ans).run A (ph + a.bars) (m + a.meets) = (k (B σ)).run B (ph + a.bars) (m + a.meets) := by
        rw [hB]; exact Tree.run_congr (ha.2 ans) fun τ hτ => by simp [B, Function.update, show τ ≠ σ by omega]
      exact ⟨B, F', .did (hB ▸ hd) (hrun ▸ p), h', no nofun hf⟩
    | failed => exact h.elim

theorem Path.stop {F F' F'' rs ts r tg} (p : Path e F rs ts F') (hf : ∀ σ, .failed σ ∉ ts) (q : Path e F' [r] [tg] F'') : Path e F (rs ++ [r]) (ts ++ [tg]) F'' := by
  induction p with
  | nil => exact q
  | quiet h _ ih => exact .quiet h (ih (fun σ hm => hf σ (.tail _ hm)) q)
  | free h hD _ ih => exact .free h hD (ih (fun σ hm => hf σ (.tail _ hm)) q)
  | leave hl _ ih => exact .leave hl (ih hf q)
  | did h _ ih => exact .did h (ih (fun σ hm => hf σ (.tail _ hm)) q)
  | failed => exact (hf _ (.head _)).elim

/-- **A run follows its tree**, up to a failure: its length is bounded, it is a path of the tree's trace for some answers, and it can go on, unless it exited, the whole trace behind it, or its last meeting failed. -/
theorem follow {Ok : TState Reg → Rec → Prop} {rs : List Rec} {n : Nat} {s z : TState Reg} {T : Tree} {lo ph : Nat} (h : Flow.Sim e Ok (treePlan e) n s T) (ha : T.Asc lo) (hr : Warp.RunP e Ok s rs z)
    (hq : ∀ r ∈ rs.dropLast, r.fails = false) : rs.length ≤ n ∧ ∃ A ts F', Path e (T.run A ph s.meets) rs ts F' ∧
      (((∀ σ, .failed σ ∉ ts) ∧ ((∃ r y, Valid e z r y) ∨ (Exited e z ∧ F' = []))) ∨ ∃ σ ts', ts = ts' ++ [.failed σ]) := by
  obtain ⟨pre, post, ts, m, T', rfl, hl, p, h⟩ := h.follow hr
  obtain ⟨A, F', p, ⟨A', ph', rfl⟩, hf⟩ := Path.of_tree p ph ha
  rcases h with ⟨rfl, h⟩ | ⟨hl, r, post, tg, rfl, σ, a, k, rfl, rfl, hd⟩
  · rw [List.append_nil]
    exact ⟨hl, A, ts, _, p, .inl ⟨hf, h.imp_right fun ⟨h1, h2⟩ => ⟨h2, by rw [h1]; rfl⟩⟩⟩
  · obtain rfl : post = [] := by
      rcases post with _ | ⟨r', post⟩
      · rfl
      · cases hd.fails.symm.trans (hq r (by rw [List.dropLast_append_of_ne_nil (by simp)]; simp))
    exact ⟨by simpa using hl, A, _, _, p.stop hf (.failed hd), .inr ⟨σ, ts, rfl⟩⟩

end Lachesis.Llama4Routing
