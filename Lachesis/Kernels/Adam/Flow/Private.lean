import Kernels.Adam.Flow.Segment
import Proofs.Kit.Field
import Proofs.Kit.Input

/-!
# Scalar kernels with private data and shared parameters

The thread proof assumes only that parameter loads return the host
fields. It supplies a bound, progress, and ownership of data accesses.
Separation allows ordinary loads of the thread's own initialized data.
-/

namespace Lachesis.Flow

open Front

variable {ℓ : KLaunch} {d : KDecoded} {own : Loc → Prop}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {ρ : Valuation}

/-- Parameter reads in the run have their host values. -/
def Inputs (ℓ : KLaunch) (d : KDecoded) (r : StepOut Loc) : Prop :=
  ∀ ⦃i q o k w n⦄, d.params[i]? = some q → 0 < k → Loaded k w n →
    r = ⟨[[.acc ⟨(List.range k).map (fun j => .byte q.name none (o + j)), .read .weak .ret w⟩]],[]⟩ →
    n = (ℓ.arg i).field o k

/-- Data accesses stay within the owner. Non-coherent loads would
require a read-only region, even when no other thread can write. -/
def Private (d : KDecoded) (own : Loc → Prop) (r : StepOut Loc) : Prop :=
  ∀ st ∈ r.own, ∀ fp (o : Op Empty .thread), Ev.acc ⟨fp,o⟩ ∈ st →
    ∀ l ∈ fp, (o.reads → d.ParamByte l ∨ own l ∧ o.readOp) ∧ (o.writes → own l)

theorem Inputs.load {i k o : Nat} {q : Var} {a : Term} {v : Value}
    (hq : d.params[i]? = some q) (hd : ∀ u ∈ d.params, u ≠ q → Apart u.base u.size q.base q.size)
    (hk : 0 < k) (hal : q.align % k = 0) (ho : o % k = 0) (hend : o + k ≤ q.size)
    (ha : a.eval ρ = q.base + o) (hf : Fits ρ v ((ℓ.arg i).field o k)) :
    Transfer.Ok (ℓ.env d t.1 t.2) ρ (Inputs ℓ d) (Private d own) (.load (.sp .param) k a v) := by
  have hm := List.mem_of_getElem? hq
  refine ⟨_, (ℓ.kenv d t.1 t.2).bytes _ _ _ _ (by rw [ha]; exact KDecoded.field_bytes hm hd hk hal ho hend), ?_⟩
  intro w n hl hp
  refine ⟨?_, (hp hq hk hl rfl).symm ▸ hf⟩
  simp only [Private, List.mem_singleton, forall_eq]
  intro fp op he
  cases he
  intro l hl
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  have := List.mem_range.mp hj
  exact ⟨fun _ => .inl ⟨q,hm,o+j,by omega,rfl⟩,fun h => by cases h⟩

/-- The windows allowed for weak transfers in this class of kernels. -/
def windows : Instr Nat → Bool
  | .ld _ sp .. => decide (sp = .sp .param ∨ sp = .sp .global)
  | .st _ sp .. => decide (sp = .sp .global)
  | _ => true

theorem param_space (d : KDecoded) : ∀ q ∈ d.params, q.space = .param :=
  fun _ h => by simpa using (List.mem_filter.mp h).2

theorem quiet_of_calm {i : Instr Nat} (h : i.calm = true) : i.quiet = true := by
  cases i <;> first | rfl | contradiction

/-- In an admitted execution of the private-data proof over records issued past each thread's prefix (`Prog.Later`),
parameter loads return their host words and each noninitial write of the prefixes belongs to its thread. -/
theorem private_execution (own : Fin ℓ.nctas × Fin ℓ.nthreads → Loc → Prop) (n : Nat)
    (ha : ℓ.Admits d) (hv : d.V.vars.filter (·.space != .shared) = d.params)
    (hn : (d.params.map (·.name)).Nodup)
    (hc : ∀ gi ∈ d.body, gi.2.calm = true) (hw : ∀ gi ∈ d.body, windows gi.2 = true)
    (hd : ∀ t u l, own t l → own u l → t = u)
    (hp : ∀ t l, own t l → ¬d.ParamByte l)
    (run : ∀ t, BoundedFrom ((ℓ.prog d).env t) (Inputs ℓ d) (Private d (own t)) n
      ((ℓ.prog d).env t).start)
    {runs issued : (Fin ℓ.nctas × Fin ℓ.nthreads) → List (StepOut Loc)}
    (hR : ∀ t, ∃ s, Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s)
    (hL : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (issued t)) (hpre : ∀ t, runs t <+: issued t)
    {E : Type} {X : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
    (hx : (ℓ.prog d).Executes issued X) (hadm : X.Admitted) :
    (∀ t, ∀ r ∈ issued t, Inputs ℓ d r) ∧
      Sep runs own d.ParamByte (fun t o l => d.ParamByte l ∨ own t l ∧ o.readOp) ∧
      (∀ t, (runs t).length ≤ n) ∧ ¬(ℓ.prog d).Stuck runs := by
  have hu := runs_units hc hL
  have stores : ∀ g sp k a xs, (g, Instr.st .weak sp k a xs) ∈ d.body → sp = .sp .global :=
    fun g sp k a xs h => of_decide_eq_true (hw _ h)
  have writes := writes_heap hv (param_space d) hc stores hL
  have inputs : ∀ t, ∀ r ∈ issued t, Inputs ℓ d r := by
    rintro t _ hm i q o k w n hq hk hl rfl
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hm
    exact load_param hx hadm ha hn _ hu writes hq (by rintro b ⟨_,_,h⟩; contradiction) (mem_positions hj) hl
  have prefix_inputs (t) : ∀ r ∈ runs t, Inputs ℓ d r := fun r h => inputs t r ((hpre t).subset h)
  have each (t) : (runs t).length ≤ n ∧ ∀ r ∈ runs t, Private d (own t) r := by
    obtain ⟨s,g⟩ := hR t
    obtain ⟨hl,hr,_⟩ := run t g (prefix_inputs t)
    exact ⟨hl,hr⟩
  have acc : ∀ t i k j fp (o : Op Empty .thread), (i,k,j,Ev.acc ⟨fp,o⟩) ∈ positions (runs t) →
      ∀ l ∈ fp, (o.reads → d.ParamByte l ∨ own t l ∧ o.readOp) ∧ (o.writes → own t l) := by
    intro t i k j fp o h
    obtain ⟨r,st,hr,hs,he,_⟩ := positions_pair h h
    exact (each t).2 _ (List.mem_of_getElem? hr) _ (List.mem_of_getElem? hs) _ _ (List.mem_of_getElem? he)
  have hglobal := KLaunch.global_unaliased ℓ hv (param_space d)
  obtain ⟨ev,apart⟩ := Runs.sep hR hc (by
    intro t g sp k ds a h
    have : sp = .sp .param ∨ sp = .sp .global := of_decide_eq_true (hw _ h)
    rcases this with rfl | rfl
    · exact KLaunch.param_unaliased ℓ hv hn _ _
    · exact hglobal _ _) (by
      intro t g sp k a xs h
      rw [stores g sp k a xs h]
      exact hglobal _ _) (fun _ => hglobal _ _)
  refine ⟨inputs,⟨fun t r h => hu t r ((hpre t).subset h),ev,?_,?_,apart,hd,hp⟩, fun t => (each t).1, ?_⟩
  · exact fun t i k j fp o h hr l hl => (acc t i k j fp o h l hl).1 hr
  · exact fun t i k j fp o h hw l hl => (acc t i k j fp o h l hl).2 hw
  · rintro ⟨t,s,g,halt⟩
    obtain ⟨hne,stuck⟩ := halt.noStep g (fun gi hm => quiet_of_calm (hc gi hm))
    obtain ⟨r,z,hv⟩ := (run t g (prefix_inputs t)).2.2.resolve_left hne
    exact stuck r z hv

/-- Reduce launch safety to one bounded thread proof for each thread. -/
theorem private_safe (own : Fin ℓ.nctas × Fin ℓ.nthreads → Loc → Prop) (n : Nat)
    (ha : ℓ.Admits d) (hv : d.V.vars.filter (·.space != .shared) = d.params)
    (hn : (d.params.map (·.name)).Nodup)
    (hc : ∀ gi ∈ d.body, gi.2.calm = true) (hw : ∀ gi ∈ d.body, windows gi.2 = true)
    (hinit : ∀ t l, own t l → ℓ.init d l ≠ .leftover)
    (hd : ∀ t u l, own t l → own u l → t = u)
    (hp : ∀ t l, own t l → ¬d.ParamByte l)
    (run : ∀ t, BoundedFrom ((ℓ.prog d).env t) (Inputs ℓ d) (Private d (own t)) n
      ((ℓ.prog d).env t).start) : (ℓ.prog d).Safe := by
  refine Sep.prog_safe (read := fun t o l => d.ParamByte l ∨ own t l ∧ o.readOp)
    own d.ParamByte n hc (fun _ h => h.init ℓ) ?_
    (fun t _ l h => h.imp_right fun ⟨ho,hr⟩ => ⟨ho,hr,hinit t l ho⟩)
  intro runs issued hR hL hpre _ _ E X hx hadm
  exact (private_execution own n ha hv hn hc hw hd hp run hR hL hpre hx hadm).2

#print axioms private_execution

end Lachesis.Flow
