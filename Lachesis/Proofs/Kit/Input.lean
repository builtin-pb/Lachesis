import Proofs.Kit.Host
import Proofs.Kit.Separate
import Proofs.Kit.FaultSharing

/-!
# Kernel proofs: reading what the host wrote

A kernel that reads its input with `ld.global.nc` (or a weak load) and writes none of it reads the host's numbers:
* `KLaunch.Written.holds`: a written buffer holds a number at each of its ranges (`KLaunch.Holds`);
  `KLaunch.Holds.init`: whose bytes start as that number's;
* `nc_holds`: an `ld.global.nc` read of such bytes, each from its initial value (`rf_init`), returns that number;
  `load_param`: a weak load of a parameter's bytes, none written, returns its argument's (`KLaunch.init_arg`);
* a launch's `.global` and `.param` windows are unaliased (`Env.Unaliased`: grid-wide bytes, one address's each;
  `KLaunch.global_unaliased`, `KLaunch.param_unaliased`), where the decode declares only parameters outside
  `.shared`; an aligned access within an allocation, where no variable is, reaches its bytes (`Env.elems_alloc`); a
  calm kernel whose stores are `.global` writes only allocations' bytes (`writes_heap`); one that also loads only
  `.param` bytes isolates each step (`Prog.Isolated`, `isolated_param_loads`), so it is undefined only by an ordinary
  failure (`Prog.undefined_iff_of_isolated`).
-/

namespace Lachesis

open Lachesis.Front

/-- **A written buffer holds a number at each of its ranges.** -/
theorem KLaunch.Written.holds {ℓ : KLaunch} {p n q k : Nat} (hw : ℓ.Written p n) (hq : p ≤ q) (hk : q + k ≤ p + n) :
    ∃ v, ℓ.Holds q k v := by
  obtain ⟨A, hA, h1, h2, hs⟩ := hw
  have hb : ∀ j < k, ∃ x : Fin 256, A.init (q - A.base + j) = some x := fun j hj =>
    Option.isSome_iff_exists.1 (by
      simpa [show p - A.base + (q - p + j) = q - A.base + j by omega] using hs (q - p + j) (by omega))
  let vs := (List.range k).map fun j => ((A.init (q - A.base + j)).map fun x => Val.num x.val).getD .leftover
  have hv : ∀ v ∈ vs, ∃ x < 256, v = .num x := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hv
    obtain ⟨x, hx⟩ := hb j (List.mem_range.1 hj)
    exact ⟨x.val, x.isLt, by simp [hx]⟩
  refine ⟨bytesNum vs, A, hA, by omega, by omega, fun j hj => ?_⟩
  obtain ⟨x, hx⟩ := hb j hj
  have h := bytesNum_byte hv j (.num x.val) (by simp [vs, hj, hx])
  simp only [Val.num.injEq] at h
  simp [hx, h]

/-- **The bytes the host wrote a number in start as its bytes**, the allocations disjoint (`Admits`). -/
theorem KLaunch.Holds.init {ℓ : KLaunch} {d : KDecoded} (ha : ℓ.Admits d) {q k v j : Nat} {l : Loc}
    (hh : ℓ.Holds q k v) (hj : j < k) (hl : ℓ.allocLoc 1 (q + j) = some l) : ℓ.init d l = .num (v / 256 ^ j % 256) := by
  obtain ⟨a, A, hA, h1, h2, rfl⟩ := allocLoc_byte hl
  obtain ⟨A', hA', h1', h2', hs⟩ := hh
  obtain ⟨a', ha'⟩ := List.mem_iff_getElem?.1 hA'
  obtain rfl : a' = a := by
    by_contra hne
    rcases ha.2.2.2.2.2.1 a' a A' A ha' hA hne with h | h <;> omega
  rw [ha'] at hA; cases hA
  have h := hs j hj
  rw [show q - A.base + j = q + j - A.base by omega] at h
  simp only [KLaunch.init, Loc.init, ha', Option.bind_some]
  cases hx : A.init (q + j - A.base) <;> simp_all

/-- A written buffer is a buffer. -/
theorem KLaunch.Written.buffer {ℓ : KLaunch} {p n : Nat} (h : ℓ.Written p n) : ℓ.Buffer p n :=
  let ⟨A, hA, h1, h2, _⟩ := h; ⟨A, hA, h1, h2⟩

/-- A range within a buffer is a buffer. -/
theorem KLaunch.Buffer.sub {ℓ : KLaunch} {p n q k : Nat} (h : ℓ.Buffer p n) (hq : p ≤ q) (hk : q + k ≤ p + n) :
    ℓ.Buffer q k :=
  let ⟨A, hA, h1, h2⟩ := h; ⟨A, hA, by omega, by omega⟩

variable {ℓ : KLaunch} {d : KDecoded} {E : Type} {X : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}

/-- **An `ld.global.nc` read of bytes the host wrote a number in, each from its initial value, returns that number**
on its width (`nc_of_inits`, `KLaunch.Holds.init`). -/
theorem nc_holds {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)} (hx : (ℓ.prog d).ExecutesUpTo runs X)
    (h : X.Admitted) (ha : ℓ.Admits d) {r : E} {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i k : Nat} {fp : List Loc} {v : Val}
    {q a : Nat} (hr : X.ev r = .own t (t, i) k (.acc ⟨fp, .nc v⟩))
    (hloc : ∀ j l, fp[j]? = some l → ℓ.allocLoc 1 (q + j) = some l) (hh : ℓ.Holds q fp.length a)
    (honly : ∀ w l, X.rf w l r → X.IsInit w) : ∃ y, v = .num y ∧ y % 256 ^ fp.length = a % 256 ^ fp.length :=
  nc_of_inits hx h hr (fun j l hl => KLaunch.Holds.init ha hh (List.getElem?_eq_some_iff.1 hl).1 (hloc j l hl)) honly

/-- **A launch's `.global` window is unaliased**: its bytes grid-wide (`KLaunch.bytes_plain`) and, in a decode that
declares only parameters outside `.shared`, an allocation's, one address's (`KDecoded.global_alloc`,
`KLaunch.allocLoc_inj`). -/
theorem KLaunch.global_unaliased (ℓ : KLaunch) {d : KDecoded} {ps : List Var}
    (hv : d.V.vars.filter (·.space != .shared) = ps) (hps : ∀ q ∈ ps, q.space = .param) (c t : Nat) :
    (ℓ.env d c t).Unaliased (.sp .global) := fun m l h =>
  ⟨ℓ.bytes_plain d c t 1 1 m (ls := [l]) (by simp [Env.bytes, h]) l (List.mem_singleton_self l),
    fun m' h' => KLaunch.allocLoc_inj (KDecoded.global_alloc hv hps h') (KDecoded.global_alloc hv hps h)⟩

/-- **A launch's `.param` window reaches parameters' bytes**, in a decode whose variables outside `.shared` are `ps`. -/
theorem KLaunch.param_locate (ℓ : KLaunch) {d : KDecoded} {ps : List Var}
    (hv : d.V.vars.filter (·.space != .shared) = ps) {c t m : Nat} {l : Loc}
    (h : (ℓ.env d c t).locate (.sp .param) 1 m = some l) : ∃ q ∈ ps, q.base ≤ m ∧ l = .byte q.name none (m - q.base) := by
  simp only [KLaunch.env, Front.threadEnv, KLaunch.locate, Vars.locateIn,
    d.vars_locate _ (sp := .param) (by decide)] at h
  unfold Vars.locate at h
  obtain ⟨v, hv', hs⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨hmem, hsp⟩ := List.mem_filter.1 hv'
  have hsp' : v.space = .param := by simpa using hsp
  split_ifs at hs with hc
  simp only [hsp', Option.some.injEq] at hs
  simp at hc
  exact ⟨v, hv ▸ List.mem_filter.2 ⟨hmem, by simp [hsp']⟩, hc.1.1.1, hs.symm⟩

/-- **A launch's `.param` window is unaliased**, in a decode whose variables outside `.shared` are of distinct names: a
parameter's byte, one address's. -/
theorem KLaunch.param_unaliased (ℓ : KLaunch) {d : KDecoded} {ps : List Var}
    (hv : d.V.vars.filter (·.space != .shared) = ps) (hn : (ps.map (·.name)).Nodup) (c t : Nat) :
    (ℓ.env d c t).Unaliased (.sp .param) := by
  intro m l h
  obtain ⟨q, hq, hb, rfl⟩ := KLaunch.param_locate ℓ hv h
  refine ⟨rfl, fun m' h' => ?_⟩
  obtain ⟨q', hq', hb', he⟩ := KLaunch.param_locate ℓ hv h'
  simp only [Loc.byte.injEq] at he
  obtain ⟨hname, -, hoff⟩ := he
  have : q' = q := List.inj_on_of_nodup_map hn hq' hq hname.symm
  subst this
  omega

/-- **An aligned access within an allocation reaches its bytes**, where no variable is (`Admits`; a decode declaring
only parameters outside `.shared`, `KDecoded.global_alloc`'s premise). -/
theorem Env.elems_alloc {ps : List Var} (ha : ℓ.Admits d) (hv : d.V.vars.filter (·.space != .shared) = ps)
    (hps : ∀ q ∈ ps, q.space = .param) (c t : Nat) {k m n : Nat} (hk : 0 < k * m) (hb : ℓ.Buffer n (k * m))
    (hal : n % (k * m) = 0) : ((ℓ.env d c t).elems (.sp .global) k m n).isSome := by
  obtain ⟨A, hA, h1, h2⟩ := hb
  obtain ⟨a, haA⟩ := List.mem_iff_getElem?.1 hA
  have hdis : ∀ k' A', ℓ.allocs[k']? = some A' → k' ≠ a → A'.base + A'.size ≤ A.base ∨ A.base + A.size ≤ A'.base :=
    fun k' A' h' hne => ha.2.2.2.2.2.1 k' a A' A h' haA hne
  have hn : ∀ al x, (d.vars ℓ.dyn).locateIn (ℓ.clusters d) c t (.sp .global) al x = none := fun al x => by
    simp only [Vars.locateIn, d.vars_locate _ (sp := .global) (by decide),
      KDecoded.locate_none hv hps (sp := .global) (by decide) (by decide)]
  have hloc : ∀ al x, (ℓ.env d c t).locate (.sp .global) al x = ℓ.allocLoc al x := fun al x => by
    simp only [KLaunch.env, Front.threadEnv, KLaunch.locate, hn]
  have hin : ∀ i < m, ∀ j < k, i * k + j < k * m := fun i hi j hj => by
    have : (i + 1) * k ≤ m * k := Nat.mul_le_mul_right _ hi
    rw [Nat.add_one_mul] at this; rw [Nat.mul_comm k m]; omega
  have h0 := allocLoc_eq ℓ haA h1 h2 hal hk hdis
  rw [← hloc] at h0
  obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.1 (mapM_isSome (l := List.range m)
    (f := fun i => (List.range k).mapM fun j => (ℓ.env d c t).locate (.sp .global) 1 (n + i * k + j))
    fun i hi => mapM_isSome fun j hj => by
      have := hin i (List.mem_range.1 hi) j (List.mem_range.1 hj)
      rw [hloc, allocLoc_eq ℓ haA (by omega) (by omega) (Nat.mod_one _) Nat.one_pos hdis]; rfl)
  simp [Env.elems, h0, hys]


/-- **A weak load of a parameter's bytes returns its argument's**, on its width: in an admitted execution of runs that
start no unit and write only bytes `W` holds of, none the parameter's, a load, at any position of a thread's records,
of bytes `o … o + k - 1` of parameter `i` loads `(ℓ.arg i).field o k`: it reads their initial values (`rf_init`), its
argument's (`KLaunch.init_arg`, `load_of_inits`). -/
theorem load_param {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)} (hx : (ℓ.prog d).Executes runs X)
    (hadm : X.Admitted) (ha : ℓ.Admits d) (hnd : (d.params.map (·.name)).Nodup) (W : Loc → Prop)
    (hu : ∀ t, ∀ r ∈ runs t, r.unit = [])
    (hw : ∀ t i k j fp (o : Op Empty .thread), (i, k, j, .acc ⟨fp, o⟩) ∈ positions (runs t) → o.writes → ∀ l ∈ fp, W l)
    {i : Nat} {q : Var} (hq : d.params[i]? = some q) (hW : ∀ b, ¬W (.byte q.name none b))
    {t : Fin ℓ.nctas × Fin ℓ.nthreads} {o k : Nat} {u : Val} {i' k' j' : Nat}
    (hr : (i', k', j', .acc ⟨(List.range k).map fun j => .byte q.name none (o + j), .read .weak .ret u⟩) ∈
      positions (runs t))
    {n : Nat} (hn : Loaded k u n) : n = (ℓ.arg i).field o k := by
  obtain ⟨e, he⟩ := hx.own_event (ownAt_of_mem hr)
  obtain ⟨y, rfl, hy⟩ := load_of_inits hx.upTo hadm he (a := ℓ.arg i / 256 ^ o)
    (fun j l hj => by
      obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hj
      simp only [List.getElem_map, List.getElem_range, KLaunch.init_arg ha hnd hq, Nat.div_div_eq_div_mul, pow_add])
    (rf_init hx hadm W hu hw fun l hl hWl => by
      simp only [Exec.In, Exec.fp, he, Ev.fp, List.mem_map] at hl
      obtain ⟨j, -, rfl⟩ := hl
      exact hW _ hWl)
  simp only [Loaded, List.length_map, List.length_range] at hn hy
  rw [hn, show 2 ^ (8 * k) = 256 ^ k by rw [pow_mul]; norm_num, hy]
  rfl

/-- **A calm kernel whose stores are `.global` writes only allocations' bytes**, its decode declaring only parameters
outside `.shared` (`KDecoded.global_alloc`). -/
theorem writes_heap {ps : List Var} (hv : d.V.vars.filter (·.space != .shared) = ps) (hps : ∀ q ∈ ps, q.space = .param)
    (hcalm : ∀ gi ∈ d.body, gi.2.calm = true)
    (hst : ∀ g sp k a xs, (g, Instr.st .weak sp k a xs) ∈ d.body → sp = .sp .global)
    {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
    (hL : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t)) :
    ∀ t i k j fp (o : Op Empty .thread), (i, k, j, .acc ⟨fp, o⟩) ∈ positions (runs t) → o.writes →
      ∀ l ∈ fp, ∃ a b, l = .heap a b := by
  intro t i k j fp o hp ho l hl
  obtain ⟨g0, sp, k0, a, xs, hm, hloc⟩ := pos_write (env := (ℓ.prog d).env t) hcalm (hL t) hp ho
  obtain rfl := hst _ _ _ _ _ hm
  obtain ⟨m, hm'⟩ := hloc l hl
  obtain ⟨_, _, -, -, -, rfl⟩ := allocLoc_byte (KDecoded.global_alloc hv hps hm')
  exact ⟨_, _, rfl⟩

/-- **A calm kernel loading only `.param` bytes and storing only to `.global` isolates each step**: its writes reach
allocations' bytes, which every thread owns, and its reads reach none. -/
theorem isolated_param_loads {ps : List Var} (hv : d.V.vars.filter (·.space != .shared) = ps)
    (hps : ∀ q ∈ ps, q.space = .param) (hcalm : ∀ gi ∈ d.body, gi.2.calm = true)
    (hld : ∀ g sp k ds a, (g, Instr.ld .weak sp k ds a) ∈ d.body → sp = .sp .param)
    (hnc : ∀ g k ds a, (g, Instr.ldNc k ds a) ∉ d.body)
    (hst : ∀ g sp k a xs, (g, Instr.st .weak sp k a xs) ∈ d.body → sp = .sp .global)
    (t : Fin ℓ.nctas × Fin ℓ.nthreads) {s u : TState Reg} {r : StepOut Loc} (h : Valid ((ℓ.prog d).env t) s r u) :
    Prog.Isolated (fun _ l => ∃ a b, l = .heap a b) t r := by
  refine ⟨(valid_calm hcalm h).1, fun e he => ?_⟩
  obtain ⟨st, hs, hx⟩ := List.mem_flatten.1 he
  rcases h.calm_cases hcalm with rfl | ⟨g, i, c, hgi, hstep, hi⟩
  · simp at hs
  rcases hi with ⟨sp, k, ds, a, rfl⟩ | ⟨k, ds, a, rfl⟩ | ⟨sp, k, a, xs, rfl⟩ | rfl
  on_goal 2 => exact absurd hgi (hnc _ _ _ _)
  all_goals
    simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hstep
    casesm* (∃ _, _), (_ ∧ _)
    subst_vars
    simp only [List.mem_singleton] at hs
    subst hs
  · obtain rfl := hld _ _ _ _ _ hgi
    obtain ⟨⟨fp, v, n⟩, hlv, rfl⟩ := List.mem_map.1 hx
    refine ⟨fun w => by simp [Op.writes] at w, fun _ l hl _ hu => ?_⟩
    obtain ⟨_, _, _, _, hm⟩ := Env.elems_loc ‹_› (List.of_mem_zip hlv).1 hl
    obtain ⟨_, _, _, rfl⟩ := KLaunch.param_locate ℓ rfl hm
    obtain ⟨_, _, hh⟩ := hu
    cases hh
  · obtain rfl := hst _ _ _ _ _ hgi
    obtain ⟨⟨fp, n⟩, hln, rfl⟩ := List.mem_map.1 hx
    refine ⟨fun _ l hl => ?_, fun w => by simp [Op.reads] at w⟩
    obtain ⟨_, _, _, _, hm⟩ := Env.elems_loc ‹_› (List.of_mem_zip hln).1 hl
    obtain ⟨_, _, -, -, -, rfl⟩ := allocLoc_byte (KDecoded.global_alloc rfl hps hm)
    exact ⟨_, _, rfl⟩
  · obtain rfl := List.mem_singleton.1 hx
    exact trivial

#print axioms isolated_param_loads

end Lachesis
