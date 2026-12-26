import Kernels.MegaMoeEightGpus.Paired
import Kernels.MegaMoeEightGpus.Crew
import Kernels.MegaMoeEightGpus.Steps

/-!
# Nobody writes the parameters

A line by whose window no parameter is reached does what it does also where the parameters are nowhere (`blind`); so none of its places is a parameter's (`foot`). -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp

set_option maxRecDepth 100000

/-- The surroundings without the parameters. -/
abbrev blind {R L : Type} (ev : Env R L) : Env R L := { ev with locate := fun w al n => if w = .sp .param then none else ev.locate w al n }

/-- The lines by whose window no parameter is reached. -/
def farPar : Instr Nat → Bool
  | .ld _ sp .. | .st _ sp .. | .atom _ sp .. | .red _ sp .. | .arrive _ sp .. => decide (sp ≠ .sp .param)
  | .cpBulk dw sw _ _ _ _ none false => decide (dw ≠ .sp .param) && decide (sw ≠ .sp .param)
  | .alu .. | .approx .. | .unpack .. | .policy .. | .bra .. | .fence .. | .mbInit .. | .stAsync .. | .bar .. | .cluArrive .. | .cluWait | .barWarp .. | .shfl .. | .vote .. | .redux .. | .elect .. | .mapa .. | .groupCommit .. | .asyncWait .. | .tcWait .. | .setmaxnreg | .exit | .trap | .tcLd .. | .stmatrix .. | .alloc .. | .dealloc .. | .prefetchMap .. => true
  | _ => false

section
variable {ev : Env Nat Loc} {w dw sw : Win} {s : State}
theorem blind_mbar (h : w ≠ .sp .param) (n : Nat) : (blind ev).mbar w n = ev.mbar w n := by simp only [Env.mbar, Env.bytes, h, ite_false]
theorem blind_bytes (h : w ≠ .sp .param) (al k n : Nat) : (blind ev).bytes w al k n = ev.bytes w al k n := by simp only [Env.bytes, h, ite_false]
theorem blind_copies (h1 : dw ≠ .sp .param) (h2 : sw ≠ .sp .param) (a b : Nat) (m : Option Tmap) (sz : Span Nat) : (blind ev).copies s dw sw a b m sz = ev.copies s dw sw a b m sz := by
  have h3 : (Win.sp .global = Win.sp .param) = False := by simp
  cases sz <;> simp only [Env.copies, h1, h2, h3, ite_false] <;> rfl
end

theorem blind_step {ev : Env Nat Loc} {s : State} {i : Instr Nat} (h : farPar i = true) {told : Told} {pick : Pick} : i.step (blind ev) s told pick = i.step ev s told pick := by
  cases i
  case ld sem sp n ds a | st sem sp n a xs | atom sem sp n o x a xs | red sem sp n m o a xs | arrive sem sp x a n tx =>
    rcases sp with _ | sp | _
    · rfl
    · cases sp <;> first | rfl | (cases h)
    · rfl
  case cpBulk dw sw dst src sz mb cm g =>
    cases cm with
    | some _ => cases h
    | none =>
    cases g with
    | true => cases h
    | false =>
    simp only [farPar, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have h1 : dw ≠ .sp .param := by simpa using h1
    have h2 : sw ≠ .sp .param := by simpa using h2
    have h3 : (Win.sp .global = Win.sp .param) = False := by simp
    have h4 : (Win.sp .shared = Win.sp .param) = False := by simp
    simp only [Instr.step, Option.mapM_none, Option.bind_eq_bind, Option.pure_def, Option.bind_some, Env.dests, List.zipIdx_cons, List.zipIdx_nil, List.mapM_cons, List.mapM_nil, Bool.false_eq_true, ite_false]
    simp only [blind_copies h1 h2, blind_mbar h1, blind_bytes (show Win.sp .global ≠ .sp .param by decide), h1, h2, h3, h4, ite_false]
    rfl
  all_goals first | (cases h; done) | skip
  all_goals rfl

theorem blind_valid {ev : Env Nat Loc} {s z : State} {r : Rec} (hv : Valid ev s r z) (hf : ∀ g i, ev.code[s.pc]? = some (g, i) → farPar i = true) : Valid (blind ev) s r z := by
  unfold Valid at hv ⊢
  split at hv
  · rename_i g i hc
    obtain ⟨told, pick, hv⟩ := hv
    rw [show (blind ev).code[s.pc]? = some (g, i) from hc]
    refine ⟨told, pick, ?_⟩
    have hg : g.eval (blind ev) s = g.eval ev s := rfl
    unfold step at hv ⊢
    rw [hg, blind_step (hf g i hc)]
    exact hv
  · cases hv

/-! ## The lines' forms -/

/-- A window that a line may write. -/
def winW : Win → Bool | .generic | .sp .shared | .sp .global | .cluster | .sp .tmem => true | _ => false
def wrOk : Instr Nat → Bool
  | .st _ sp .. | .atom _ sp .. | .red _ sp .. | .arrive _ sp .. => winW sp
  | .cpBulk dw sw _ _ _ _ none false => winW dw && winW sw
  | .cpBulk .. | .bar _ _ (.red ..) | .bar _ _ .arrive | .tcLd _ true .. | .commit _ none => false
  | .alu .. | .approx .. | .unpack .. | .policy .. | .bra .. | .fence .. | .mbInit .. | .waitLoop .. | .stAsync .. | .bar .. | .cluArrive .. | .cluWait | .barWarp .. | .shfl .. | .vote .. | .redux .. | .elect .. | .mapa .. | .groupCommit .. | .asyncWait .. | .tcWait .. | .setmaxnreg | .exit | .trap | .ld .. | .spin .. | .commit .. | .mma .. | .tcCp .. | .tcLd .. | .stmatrix .. | .alloc .. | .dealloc .. | .prefetchMap .. => true
  | _ => false
theorem wr_forms : ((List.range len).all fun p => wrOk (line p).2) = true := by decide +kernel
theorem guarded : ((List.range len).all fun p => match line p with | (some _, .bra _) | (some _, .alu ..) | (none, _) => true | _ => false) = true := by decide +kernel

theorem tcStep_iff {e : Env Nat Loc} {s : State} {i : Instr Nat} {x : Nat} {told : Told} {pick : Pick} {rest : Unit → Option (List (List (Ev Loc)))} {after : List (List (Ev Loc))} {q : Rec × State} (h : tcStep e s i x told pick rest after = some q) :
    ∃ rs, (if e.leads then rest () else some []) = some rs ∧ meetStep e s i x false told pick (rs ++ after) (some s) (ArgOk x told.ins) = some q := by
  unfold tcStep at h
  by_cases hl : e.leads = true
  · simp only [hl, ite_true] at h ⊢; exact Option.bind_eq_some_iff.1 h
  · simp only [hl] at h ⊢; exact ⟨[], rfl, h⟩

theorem ite_unit {p : Prop} [Decidable p] {a r : Rec} (h : (if p then a else a.fail) = r) : a.unit = r.unit := by split at h <;> rw [← h] <;> rfl
theorem ite_cases {α : Type} {p : Prop} [Decidable p] {a b r : α} (h : (if p then a else b) = r) : a = r ∨ b = r := by split at h <;> simp [h]

/-- A matrix store's bytes: of an element at the address that a supplier offers. -/
theorem mem_cells {e : Env Nat Loc} {n : Nat} {tr : Bool} {m : Nat} {ins : Offers} {ls : List (List Loc)} (h : e.matrixCells n tr m ins = some ls) {fp : List Loc} (hf : fp ∈ ls) :
    ∃ (mm q : Nat) (hq : q < 32) (o : Offer) (off : Nat), mm < m ∧ (∃ x < 4 / n, matrixCoord e.lane n tr mm x = (q, off)) ∧ ins ⟨q, hq⟩ = some o ∧ e.bytes (.sp .shared) n n (o.arg + off) = some fp := by
  unfold Env.matrixCells at h
  obtain ⟨mm, h1, zs, h2, h3⟩ := Warp.mem_flatMapM h fp hf
  obtain ⟨x, h4, h5⟩ := mapM_mem h2 fp h3
  simp only at h5
  split at h5
  · rename_i hq
    obtain ⟨o, h6, h7⟩ := Option.bind_eq_some_iff.1 h5
    exact ⟨mm, _, hq, o, _, List.mem_range.1 h1, ⟨x, List.mem_range.1 h4, rfl⟩, h6, h7⟩
  · cases h5

section
variable {k : Job} {C : Calls}

/-- A byte of a parameter of the launch. -/
def Par (k : Job) (l : Loc) : Prop := ∃ n j, l = k.own (.byte n none j)

theorem vars_np {V : KDecoded} (h : V.V.vars.filter (·.space != .shared) = pars) {n c u al m : Nat} {sp : Space} (hs : sp ≠ .param) {l : Front.Loc} (hl : (V.vars n).locate c u sp al m = some l) : ∀ v j, l ≠ .byte v none j := by
  by_cases hsh : sp = .shared
  · subst hsh
    unfold Vars.locate at hl
    obtain ⟨x, hm, hx⟩ := List.exists_of_findSome?_eq_some hl
    have hs' : x.space = .shared := by simpa using (List.mem_filter.1 hm).2
    split at hx
    · cases hx; rintro v j h; simp [hs'] at h
    · cases hx
  · rw [V.vars_locate _ hsh, V.locate_none h par_space hs hsh] at hl; cases hl

/-- **No window but the parameters' reaches one.** -/
theorem win_np (h : Setup k C) {t : Thread k} {w : Win} (hw : w ≠ .sp .param) {al v : Nat} {l : Loc} (hl : (env k t).locate w al v = some l) : ¬Par k l := by
  rintro ⟨n, j, rfl⟩
  rw [env_at] at hl
  obtain ⟨l, hl, e⟩ := Option.map_eq_some_iff.1 hl
  cases e
  have V := fun {c u al m sp} (hs : sp ≠ .param) (hl : (k.g.d.vars k.ℓ.dyn).locate c u sp al m = some (.byte n none j)) => vars_np h.dec.nonshared hs hl n j rfl
  have alloc : ∀ {al m}, k.ℓ.allocLoc al m = some (.byte n none j) → False := fun hl => by
    unfold KLaunch.allocLoc at hl
    split at hl
    · obtain ⟨x, -, hx⟩ := List.exists_of_findSome?_eq_some hl
      simp only at hx
      split at hx <;> cases hx
    · cases hl
  have inn : (k.g.d.vars k.ℓ.dyn).locateIn k.ℓ.clusters t.1 t.2 w al v = some (.byte n none j) → False := fun hl => by
    unfold Vars.locateIn at hl
    split at hl
    · simp only at hl
      split at hl
      · exact V (by decide) hl
      · split at hl
        · exact V (by decide) hl
        · exact V (by decide) hl
    · split at hl
      · exact V (by decide) hl
      · cases hl
    · split at hl <;> cases hl
    · exact V (by rintro rfl; exact hw rfl) hl
    · split at hl
      · exact V (by decide) hl
      · cases hl
  change k.ℓ.locate k.g.d t.1 t.2 w al v = _ at hl
  unfold KLaunch.locate at hl
  simp only at hl
  split at hl
  · split at hl
    · rename_i h2; cases hl; exact inn h2
    · exact alloc hl
  · split at hl
    · rename_i h2; cases hl; exact inn h2
    · exact alloc hl
  · exact inn hl

/-- Without the parameters, a thread names none. -/
theorem blind_within (h : Setup k C) (t : Thread k) : Within (blind (env k t)) (¬Par k ·) where
  locate {w al n l} hl := by
    dsimp only at hl
    split at hl
    · cases hl
    · rename_i hw; exact win_np h hw hl
  multi f hf _ _ _ h := by obtain ⟨_, _, rfl⟩ := (env_multi t).1 f hf h; rintro ⟨_, _, e⟩; cases e
  bar b := by rintro ⟨_, _, e⟩; have : (env k t).bar b = _ := e; rw [env_bar] at this; cases this
  round b := by rintro ⟨_, _, e⟩; have : (env k t).round b = _ := e; rw [env_round] at this; cases this
  meet m n := by rintro ⟨_, _, e⟩; have : (env k t).meet m n = _ := e; rw [env_meet] at this; cases this
  alloc l h := by
    rintro ⟨_, _, rfl⟩
    have h : (env k t).alloc = _ := h
    rw [env_alloc] at h
    obtain ⟨p, hp, e⟩ := Option.map_eq_some_iff.1 h
    have : some (if k.g.d.paired then Front.Loc.alloc (evenCta k.ℓ.clusters t.1) 2 else .alloc t.1 1) = some p := hp
    cases this
    split at e <;> cases e
  wg l h := by rintro ⟨_, _, rfl⟩; have h : (env k t).wg = _ := h; rw [env_wg] at h; cases h
  hand p h := by
    have h : (env k t).pair = some p := h
    rw [env_pair] at h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    have : (if k.g.d.paired then some (pairOf k.ℓ.clusters t.1) else none) = some p := hp
    split at this <;> cases this
    rintro ⟨_, _, e⟩; cases e
  peer p h l l' hl := by
    have h : (env k t).pair = some p := h
    rw [env_pair] at h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    have : (if k.g.d.paired then some (pairOf k.ℓ.clusters t.1) else none) = some p := hp
    split at this <;> cases this
    rintro ⟨_, _, rfl⟩
    dsimp only at hl
    split at hl
    · obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.1 hl
      cases e
      cases hl : l.2 <;> rw [hl] at hq <;> simp [pairOf] at hq
    · cases hl

/-- **What a line does that reaches no parameter is at none.** -/
theorem blind_foot (h : Setup k C) {t : Thread k} {s z : State} {r : Rec} (hv : Valid (env k t) s r z) (hf : ∀ g i, (env k t).code[s.pc]? = some (g, i) → farPar i = true) : AllIn (¬Par k ·) r :=
  foot (blind_within h t) (blind_valid hv hf)
end
end Lachesis.MegaMoeEightGpus
