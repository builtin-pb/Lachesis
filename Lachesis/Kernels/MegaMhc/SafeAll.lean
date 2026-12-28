import Kernels.MegaMhc.SafeRest
import Kernels.MegaMhc.SafeAlloc
import Kernels.MegaMhc.SafeCells
import Kernels.MegaMhc.SafeRegs
import Kernels.MegaMhc.Phases
import Kernels.MegaMhc.Lengths
import Kernels.MegaMhc.Safe

/-! # The stream is safe

Each place that is touched is of one kind, and each kind is used well; so no execution goes wrong, and a complete one leaves nothing held. -/

namespace Lachesis.MegaMhc
open Front Flow Exec

variable {S : Launches}

/-- No initial value is owed. -/
theorem initial_clear (S : Launches) (l : Loc) : (S.prog.init l).owed = false := by
  rcases l with ⟨_ | k, v⟩
  · cases v <;> try rfl
    case heap m b =>
      change (match S.init m b with | some n => Val.num n.val | none => .leftover).owed = false
      split <;> rfl
  · change (S.launches[k]?.elim .leftover fun g => g.ℓ.init g.d v).owed = false
    cases S.launches[k]? with
    | none => rfl
    | some g => exact g.ℓ.init_owed g.d v

theorem Run.no_cancels (X : Run S) (e : X.E) (l : Loc) : ¬X.H.CancelIn e l := by
  rintro ⟨-, i, r, -, ha⟩
  unfold Exec.asyncOp at ha
  split at ha
  · next h => cases ha; exact Run.no_request h
  · cases ha

/-- A parameter's byte starts as a number. -/
theorem Run.param_init (X : Run S) (κ : Fin S.launches.length) {y : Var} (hy : y ∈ text.program.params) (b : Nat) : ∃ n, S.prog.init ((some κ.val, .byte y.name none b) : Loc) = .num n := by
  have h := X.setup κ
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hy
  have own : S.prog.init ((some κ.val, .byte y.name none b) : Loc) = S.launches[κ].ℓ.init S.launches[κ].d (.byte y.name none b) := by
    change ((some κ.val).bind (S.launches[·]?)).elim .leftover (fun g => g.ℓ.init g.d (.byte y.name none b)) = _
    rw [show (some κ.val).bind (S.launches[·]?) = some S.launches[κ] from List.getElem?_eq_getElem κ.isLt]; rfl
  exact ⟨_, own.trans (KLaunch.init_arg h.admits (by rw [h.dec]; exact names) (i := i) (by rw [h.dec]; exact hi) b)⟩

/-- A parameter's byte is only read. -/
theorem Run.param_protected (X : Run S) (κ : Fin S.launches.length) {y : Var} (hy : y ∈ text.program.params) (b : Nat) {done : Prop} : X.H.Protected ((some κ.val, .byte y.name none b) : Loc) done := by
  obtain ⟨n, hn⟩ := X.param_init κ hy b
  have sp : X.H.space ((some κ.val, .byte y.name none b) : Loc) ≠ .local ∧ ¬(X.H.space ((some κ.val, .byte y.name none b) : Loc) = .shared ∨ X.H.space ((some κ.val, .byte y.name none b) : Loc) = .tmem) := by
    rw [X.own_space]; simp only [Vars.spaceOf]; split <;> decide
  have start {w : X.E} (hi : X.H.IsInit w) (hl : X.H.In w ((some κ.val, .byte y.name none b) : Loc)) : X.H.wv w = .num n := by
    obtain ⟨l', v, he⟩ := hi
    obtain rfl : l' = _ := by have : _ ∈ X.H.fp w := hl; simpa [Exec.fp, he, eq_comm] using this
    simp only [Exec.wv, he]; exact (X.he.initial_value he).trans hn
  have none_ {w : X.E} (hw : X.H.Writes w) (hl : X.H.In w ((some κ.val, .byte y.name none b) : Loc)) : X.H.IsInit w := by
    by_contra hi; exact (X.ways.argument hi (.inr hw) hl).2 hw
  exact .of_numbers X.ha (fun ⟨_, _, hw, _, hi, _, hl, _⟩ => hi (none_ hw hl)) (@fun _ w _ _ _ _ hw hl => .inl ⟨n, start (none_ hw hl) hl⟩)
    (fun hf e hi hm hl op ho => have D := (X.ways.argument hi hm hl).1; D.2.2 op ho fun hr => hf.value X.ha hr D.1)
    (fun hi hl => by rw [start hi hl]; rfl) (fun hw hi hl => (hi (none_ hw hl)).elim) sp.1 fun hr => sp.2 hr.2.2.1

/-- **Every place that an access names is used well.** -/
theorem Run.all_protected (X : Run S) (hall : ∀ v i, X.Here v i) {done : Prop} (left : done → ∀ u, X.Left u) {e : X.E} {l : Loc} (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) (hl : X.H.In e l) : X.H.Protected l done := by
  have B : X.ways.Begun := X.ways.begun
  obtain ⟨u, j, x, it, p, wr, U, H⟩ := X.ways.touches hi hm
  obtain ⟨l', rfl, H⟩ := H l hl
  rcases H.sort with ⟨l0, rfl, h⟩ | ⟨y, hy, b, rfl⟩ | ⟨o, rfl⟩ | ⟨b, o, rfl⟩ | ⟨q, j, rfl⟩
  · rw [Launches.byte_own (by rintro _ _ rfl; exact h)] at hl ⊢
    obtain ⟨t, r, -, -, T⟩ := X.at_own hi hm hl
    cases l0 with
    | bar c b =>
      by_cases hb : b.val = 0
      · obtain rfl : b = 0 := Fin.ext hb
        have hc : c = t.1.val := by
          generalize h3 : ((some u.1.val, Front.Loc.bar c 0) : Loc) = l at T
          cases T with
          | word h => cases h3; exact h
          | _ => cases h3
        exact X.ways.safe_block u.1 (hc ▸ (X.setup u.1).cta t)
      · exact X.ways.safe_group u.1 c hb
    | meet c w μ n => exact X.safe_meet u.1 c w μ n
    | wg c g => exact X.ways.safe_wg u.1 c g left
    | alloc c n => obtain rfl : n = 1 := h; exact X.ways.safe_alloc X.tells (fun _ => rfl) hall u.1 c left
    | _ => exact h.elim
  · rw [Launches.byte_own (by rintro _ _ ⟨⟩)]; exact X.param_protected u.1 hy b
  · rw [byte_sm (k := ⟨S, u.1⟩)]; exact X.ways.array_protected X.tells hall B _ _ _
  · rw [byte_gl (k := ⟨S, u.1⟩) _ _ (X.setup u.1).mem]
    exact X.ways.heap_protected (fun κ c o => (X.ways.array_protected X.tells hall B κ c o (done := True)).feed) u.1 b o
  · rw [Launches.byte_own (by rintro _ _ ⟨⟩)]
    exact X.ways.cell_protected X.tells (fun _ => rfl) B u.1 _ q j

section
variable {S : Launches} (h : Hosted S) {runs : Threads S → List Rec} (hi : S.prog.Issued runs) {E : Type} {G : Exec (sid S) E} (he : S.prog.Executes runs G) (ha : G.Admitted)
theorem all_here : ∀ v i, (Run.of h hi he ha).Here v i := fun _ _ _ _ _ _ _ hz => he.own_event hz
theorem all_fine : (Run.of h hi he ha).Fine := fun {e t r k} hf => by
  obtain ⟨name, _, h2⟩ := (Run.of h hi he ha).named
  obtain ⟨i, _, rfl, -, -⟩ := Prog.own_name h2 hf
  obtain ⟨r, n, hr, h3⟩ := Run.own_pos hf
  obtain ⟨st, h4, h5⟩ := Option.bind_eq_some_iff.1 h3
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hr
  exact (Run.of h hi he ha).ways.no_fail (all_here h hi he ha) hi' st (List.mem_of_getElem? h4) (List.mem_of_getElem? h5)
/-- In a complete execution every thread has left. -/
theorem all_left (hc : S.prog.Complete runs) (u : Threads S) : (Run.of h hi he ha).Left u := by
  obtain ⟨s, hr, hx | ⟨t', i, r, j, hx, -⟩⟩ := hc u
  · exact Run.exits (X := Run.of h hi he ha) hr (all_here h hi he ha _ _) (all_fine h hi he ha) hx
  · obtain ⟨e, h'⟩ := he.own_event hx
    exact (Run.no_request (X := Run.of h hi he ha) h').elim
end

/-- **The stream is safe.** -/
theorem safe (h : Hosted S) : S.prog.Safe := by
  refine ⟨⟨2 ^ 75, fun runs hi E G he ha => ?_⟩, no_hang h⟩
  let X := Run.of h hi he ha
  have hall := all_here h hi he ha
  have fine : X.Fine := @all_fine S h runs hi E G he ha
  have left := all_left h hi he ha
  have arr := fun (κ : Fin S.launches.length) c o => X.ways.array_protected X.tells hall X.ways.begun κ c o (done := True)
  obtain ⟨race, fed, inv, fin⟩ := he.checked ha (initial_clear S) X.no_cancels (fun _ _ hi hm h0 => X.ways.empties (fun κ c o => (arr κ c o).feed) hi hm h0) (fun hi hm hl => X.all_protected hall left hi hm hl)
  have wrong : ¬G.Wrong := by
    rintro (r | ⟨e, ho, w, l, hr, hw, -⟩ | u | i | c | ⟨e, t, r, k, f⟩)
    · exact race r
    · obtain ⟨n, hn⟩ := fed.source ha ho hr; rw [hn] at hw; cases hw
    · exact X.phases u
    · exact inv i
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := c
      exact Run.no_request (X := X) h
    · exact fine f
  exact ⟨bounded h runs hi E G he ha, wrong, fun hc bad => bad.elim wrong fun b => b.elim (fin hc).1 (fin hc).2⟩
#print axioms safe
end Lachesis.MegaMhc
