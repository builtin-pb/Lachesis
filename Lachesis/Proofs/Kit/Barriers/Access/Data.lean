import Proofs.Kit.Barriers.Handles.History
import Proofs.Kit.Staging.Copy

/-!
# Data effects, including transfers of length zero

Separate the weak data operations from the nonempty object accesses.
A copy needs a source read in the same unit. Operands, space,
placement and relative order are independent of this property.
-/

namespace Lachesis.Flow.Barriers

open Front

namespace Payloads

def own : Ev Loc → Prop
  | .acc ⟨_,.read s .ret _⟩ => s = .weak
  | .acc ⟨_,.write s _⟩ => s = .weak
  | .acc ⟨fp,.fresh _⟩ => fp ≠ []
  | .acc a => a.fp ≠ [] ∧ a.op.obj
  | _ => True

/-- A unit's access: a weak read (of a map, nonempty and in `.global`), a weak write, a copy of a read in the same
unit, or a nonempty object access. -/
def unit (e : Env Nat Loc) (xs : List (Access Loc Nat .unit)) : Access Loc Nat .unit → Prop
  | ⟨fp,.read s (.feed o) _⟩ => s = .weak ∧ ∀ a ok, o = .map a ok →
      fp ≠ [] ∧ ∀ l ∈ fp, ∃ al n, e.locate (.sp .global) al n = some l
  | ⟨_,.write s _⟩ => s = .weak
  | ⟨_,.copy j⟩ => ∃ fp o v, xs[j]? = some ⟨fp,.read .weak (.feed o) v⟩
  | a => a.fp ≠ [] ∧ a.op.obj

def regular (e : Env Nat Loc) (r : StepOut Loc) :=
  (∀ xs ∈ r.own, ∀ a ∈ xs, own a) ∧ ∀ xs ∈ r.unit, ∀ a ∈ xs, unit e xs a

variable {e : Env Nat Loc} {s s' : State} {r : StepOut Loc} {i : Instr Nat}
  {ℓ : KLaunch} {d : KDecoded} {t : Fin ℓ.nctas × Fin ℓ.nthreads}

private theorem word {w al k x fp} (h : e.bytes w al (k + 1) x = some fp) : fp ≠ [] := by
  simp only [Env.bytes,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,h⟩ := h
  rintro rfl
  simpa using (mapM_getElem? h).1

private theorem grant {a m k fp} (hu : nUnits m = some k)
    (h : e.span a 128 (32*k) = some fp) : fp ≠ [] := by
  intro nil
  have len := (mapM_getElem? h).1
  have hk := GrantSlot.positive_units hu
  have member : tmemAt a 0 0 ∈ (List.range 128).flatMap (fun r => (List.range (32*k)).map (tmemAt a r)) :=
    List.mem_flatMap.mpr ⟨0,List.mem_range.mpr (by decide),List.mem_map.mpr ⟨0,List.mem_range.mpr (by omega),rfl⟩⟩
  have pos := List.length_pos_of_mem member
  rw [←len,nil] at pos
  cases pos

private theorem meet {x : Nat} {ord ok : Bool} {mt : Meet} {rest : List (List (Ev Loc))}
    {so : Option State} (h : meetStep e s i x ord mt rest so ok = some (r,s'))
    (hr : ∀ xs ∈ rest, ∀ a ∈ xs, own a) : regular e r := by
  simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  split at h <;> obtain ⟨rfl,_⟩ := Prod.mk.inj h
  · simpa [regular,syncEvs,meetEv,own,Op.obj,Upd.obj,Cond.obj] using hr
  · simp [regular,meetEv,own]

private theorem issue {x : Nat} {mt : Meet} {op : AsyncOp} {xs : List (Access Loc Nat .unit)} {so : State}
    (h : tcIssue e s i x mt op xs so = some (r,s')) (hu : ∀ a ∈ xs, unit e xs a) : regular e r := by
  simp only [tcIssue,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
  obtain ⟨⟨_,_⟩,hm,h⟩ := h
  cases h
  simpa [regular,own] using And.intro (meet hm (by simp)).1 hu

private theorem alloc {x y} (unpaired : d.paired = false) (ht : Took ((ℓ.prog d).env t) s (.alloc x y) r s') :
    regular ((ℓ.prog d).env t) r := by
  have h := grant_of unpaired ht
  refine ⟨?_,by simp [h.1]⟩
  intro xs hx a ha
  cases a with
  | acc a =>
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp ha
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hk',use,eq⟩ :=
      h.2 (.inr ⟨k,j,a,by rw [hk]; exact hj⟩)
    rw [eq] at hx
    split at hx
    · rename_i lead
      have ok := grant hk' (use lead).2
      simp [syncEvs,meetEv] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at ha <;> subst a <;>
        simp [own,Op.obj,Upd.obj,Cond.obj,ok]
    simp [syncEvs] at hx
    rcases hx with rfl|rfl|rfl <;> simp [meetEv] at ha <;> subst a <;>
      simp [own,Op.obj,Upd.obj,Cond.obj]
  | _ => trivial

private theorem release {x y} (hp : e.pair = none) (ht : Took e s (.dealloc x y) r s') : regular e r := by
  obtain ⟨_,ht⟩ := ht
  simp only [Instr.step,Env.peerWait_unpaired hp,Option.bind_eq_bind,Option.bind_eq_some_iff] at ht
  obtain ⟨_,_,_,_,_,hk,_,_,ht⟩ := ht
  obtain ⟨_,h,⟨_,rfl,_⟩|⟨_,rfl,_⟩⟩ := tcStep_cases ht
  · split at h
    · simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
      obtain ⟨_,h,rfl⟩ := h
      simp [regular,syncEvs,meetEv,own,Op.obj,Upd.obj,Cond.obj,grant hk h]
    cases h
    simp [regular,syncEvs,meetEv,own,Op.obj,Upd.obj,Cond.obj]
  simp [regular,meetEv,own]

private theorem permit (hp : e.pair = none) (ht : Took e s .relinquish r s') : regular e r := by
  obtain ⟨_,h⟩ := ht
  simp only [Instr.step,Env.peerWait_unpaired hp,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,h⟩ := h
  obtain ⟨_,hh,⟨_,rfl,_⟩|⟨_,rfl,_⟩⟩ := tcStep_cases h
  · split at hh <;> cases hh <;> simp [regular,syncEvs,meetEv,own,Op.obj,Upd.obj,Cond.obj]
  simp [regular,meetEv,own]

private theorem mma {k d o a aT b j ms sc en} (ht : Took e s (.mma k d o a aT b j ms sc en) r s') :
    regular e r := by
  obtain ⟨_,h⟩ := ht
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,hus,rfl,_⟩ := h
  refine ⟨by simp [own],?_⟩
  intro xs hx a ha
  obtain ⟨⟨_,_,_⟩,_,he⟩ := Front.mapM_mem hus xs hx
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at he
  obtain ⟨_,hrs,_,_,_,_,_,_,rfl⟩ := he
  rcases List.mem_append.mp ha with before | after
  · obtain ⟨⟨⟨_,_⟩,_⟩,hz,rfl⟩ := List.mem_map.mp before
    exact ⟨rfl,fun a ok h => absurd h (Warp.mmaReads_not_map hrs _ (List.of_mem_zip hz).1 a ok)⟩
  · split at after <;> simp at after
    subst a
    rfl

private theorem bulk {dw sw d a sz mb cm} (ht : Took e s (.cpBulk dw sw d a sz mb cm false) r s') :
    regular e r := by
  obtain ⟨⟨vm,_⟩,h⟩ := ht
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨_,_,_,_,mb',_,_,_,_,_,_,_,lm,hlm,_,_,_,_,_,_,_,_,_,_,us,hus,rfl,_⟩ := h
  have hrm : ∀ l, lm = some l → l ≠ [] ∧ ∀ x ∈ l, ∃ al n, e.locate (.sp .global) al n = some x := by
    rintro l rfl
    split_ifs at hlm <;> simp at hlm
    all_goals
      refine ⟨word hlm,fun x hx => ?_⟩
      obtain ⟨_,_,find⟩ := Option.bind_eq_some_iff.mp hlm
      exact ⟨_,_,(mapM_mem find x hx).choose_spec.2⟩
  refine ⟨by simp [own],?_⟩
  intro xs hx
  obtain ⟨⟨⟨_,_⟩,_,_⟩,_,he⟩ := Front.mapM_mem hus xs hx
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at he
  obtain ⟨_,_,_,_,g,sg,rfl⟩ := he
  intro x hx
  rcases List.mem_append.mp hx with hr | hl
  · simp only [Option.mem_toList, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hr
    obtain ⟨l,hl,_,_,rfl⟩ := hr
    exact ⟨rfl, fun _ _ _ => hrm l hl⟩
  obtain ⟨ok, hl⟩ := List.mem_ite_nil_right.mp hl
  rw [ite_eq_left ok]
  generalize (lm.bind _).toList = rm at hl ⊢
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_ite_nil_left,
    Option.mem_toList] at hl
  rcases hl with ((rfl | rfl) | hm) | ⟨-, rfl⟩
  · exact ⟨rfl, nofun⟩
  · exact ⟨_, _, _, by simp; exact ⟨rfl, rfl, rfl⟩⟩
  · cases mb' <;> simp only [Option.mapM_none,Option.mapM_some,Option.map_eq_map,
      Option.map_eq_some_iff,Option.bind_eq_some_iff,Bool.false_eq_true,ite_false,Option.bind_some] at sg
    · obtain rfl : g = none := by simpa using sg.symm
      cases hm
    simp only [Option.some.injEq] at sg
    obtain ⟨_,⟨_,_,_,hf,rfl⟩,rfl⟩ := sg
    obtain rfl := Option.some.inj hm
    simp [unit,Access.signal,Op.obj,Upd.obj,word hf]
  · rfl

private theorem clc {x m b} (ht : Took e s (.tryCancel x m b) r s') : regular e r := by
  obtain ⟨_,h⟩ := ht
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨_,_,_,_,_,_,_,hus,rfl,_⟩ := h
  refine ⟨by simp [own],?_⟩
  intro xs hx
  obtain ⟨⟨⟨_,_⟩,_⟩,_,he⟩ := Front.mapM_mem hus xs hx
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at he
  obtain ⟨_,_,_,_,_,_,_,hf,rfl⟩ := he
  simp [unit,Access.signal,Op.obj,Upd.obj,word hf]

private theorem commit {a cm} (ht : Took e s (.commit a cm) r s') : regular e r := by
  obtain ⟨_,h⟩ := ht
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨_,_,_,_,_,_,_,hus,rfl,_⟩ := h
  refine ⟨by simp [own],?_⟩
  intro xs hx
  obtain ⟨⟨⟨_,_⟩,_⟩,_,he⟩ := Front.mapM_mem hus xs hx
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at he
  obtain ⟨_,_,_,hf,rfl⟩ := he
  simp [unit,Access.signal,Op.obj,Upd.obj,word hf]

set_option maxHeartbeats 1500000 in
theorem active {u} (unpaired : d.paired = false) (ht : Took ((ℓ.prog d).env t) s i r s') (hu : uses i = some u) :
    regular ((ℓ.prog d).env t) r := by
  unfold uses at hu
  split at hu
  case' h_10 =>
    obtain ⟨p,he,-⟩ := Option.bind_eq_some_iff.mp hu
    fun_cases port i <;> simp only [port] at he
    all_goals try split at he
    all_goals cases he
  case' h_4 fld => cases fld
  all_goals try first
    | exact alloc unpaired ht
    | exact release (Warp.env_pair unpaired t) ht
    | exact permit (Warp.env_pair unpaired t) ht
    | exact mma ht
    | exact bulk ht
    | exact clc ht
    | exact commit ht
  all_goals
    obtain ⟨_,ht⟩ := ht
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at ht
    try cases_type* And Exists
    try subst_vars
  all_goals first
    | refine meet ‹_› ?_
    | refine issue ‹_› ?_
    | unfold regular
  all_goals try have hw := word ‹_›
  all_goals try split
  all_goals simp [own,unit,barEvs,Op.obj,Upd.obj,Cond.obj]
  all_goals first | assumption | (intros; subst_vars; simp)

theorem valid (unpaired : d.paired = false) (hv : Valid ((ℓ.prog d).env t) s r s')
    (supports : ∀ {guard i}, (guard,i) ∈ d.body → ∃ u, uses i = some u) : regular ((ℓ.prog d).env t) r := by
  obtain ⟨_,g,i,hi,_⟩ := Warp.stepFacts hv
  obtain ⟨_,hu⟩ := supports (List.mem_of_getElem? hi)
  unfold Valid at hv
  rw [hi] at hv
  rcases post_of_step hv with ⟨_,ht⟩|⟨_,rfl,_⟩
  · exact active unpaired ht hu
  simp [regular]

end Payloads
end Lachesis.Flow.Barriers

namespace Lachesis.Flow.Barriers.Description.Evidence

open Front Prog Exec.Protocol

variable {Q E : Type} [DecidableEq Q] {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {g : Schedule Q LocalWord Nat} {s : Description Q} {e : E}
  (ready : s.Evidence d g) (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G)
  (ha : G.Admitted) (unpaired : d.paired = false)

include ready hr he ha unpaired

theorem data (hi : ¬G.IsInit e) (mem : G.IsMemOp e)
    (plain : G.fp e = [] ∨ G.obj e = false ∧ ¬G.IsMbarInit e)
    (nomap : G.fp e ≠ [] → ∀ a, G.operand? e ≠ some (.map a false)) :
    G.Data e ∧ (G.Fed → G.Writes e → ∃ n, G.wv e = .num n) := by
  obtain ⟨name,_,_,hn,_⟩ := he.upTo
  have record {t} {n : Nat} {r} (atN : (runs t)[n]? = some r) : Payloads.regular ((ℓ.prog d).env t) r := by
    obtain ⟨_,_,hv⟩ := Warp.valid_at (hr.1 t).choose_spec atN
    exact Payloads.valid unpaired hv (fun h => ready.supports h)
  have special (ne : G.fp e ≠ []) (obj : G.obj e) : False :=
    Bool.false_ne_true ((plain.resolve_left ne).1.symm.trans obj)
  cases ev : G.ev e with
  | init => exact (hi ⟨_,_,ev⟩).elim
  | own t rec k x =>
    obtain ⟨_,_,_,_,atN⟩ := own_name hn ev
    obtain ⟨_,atN,hit⟩ := Option.bind_eq_some_iff.mp atN
    obtain ⟨xs,hx,h⟩ := Option.bind_eq_some_iff.mp hit
    have ok := (record atN).1 xs (List.mem_of_getElem? hx) x (List.mem_of_getElem? h)
    cases x with
    | acc x =>
      obtain ⟨fp,op⟩ := x
      cases op with
      | read mode use v =>
        cases use with
        | ret =>
          obtain rfl : mode = .weak := ok
          exact ⟨.read ev,by simp [Exec.Writes,Exec.acc?,ev,Op.mapR,Op.writes]⟩
        | _ =>
          exact False.elim (special (by rw [Exec.fp,ev]; exact ok.1)
            (by simp only [Exec.obj,Exec.acc?,ev,Option.any]; exact ok.2))
      | write mode n =>
        obtain rfl : mode = .weak := ok
        exact ⟨.write ev,fun _ _ => ⟨n,by rw [Exec.wv,Exec.acc?,ev]; rfl⟩⟩
      | fresh =>
        exact ((plain.resolve_left (by rw [Exec.fp,ev]; exact ok)).2 ⟨_,_,_,_,_,ev⟩).elim
      | nc => exact (ready.coherent hr he e ⟨_,_,_,_,_,ev⟩).elim
      | rmw =>
        exact False.elim (special (by rw [Exec.fp,ev]; exact ok.1)
          (by simp only [Exec.obj,Exec.acc?,ev,Option.any]; exact ok.2))
    | _ => simp [Exec.IsMemOp,Exec.Reads,Exec.Writes,Exec.acc?,ev] at mem
  | unit i a =>
    obtain ⟨t,n,u,j,r,⟨fp,op⟩,_,atN,hit,_,eq⟩ := unit_name hn ev
    obtain ⟨xs,hx,h⟩ := Option.bind_eq_some_iff.mp hit
    have ok := (record atN).2 xs (List.mem_of_getElem? hx) _ (List.mem_of_getElem? h)
    cases op with
    | read mode use v =>
      cases use with | feed o =>
      obtain ⟨rfl,hm⟩ := ok
      rw [Access.mapR_read eq] at ev
      refine ⟨.unit_read ev fun a ho => ?_,by simp [Exec.Writes,Exec.acc?,ev,Op.writes]⟩
      subst ho
      exact nomap (by rw [Exec.fp,ev]; exact (hm a false rfl).1) a (by simp [Exec.operand?,Exec.acc?,ev,Op.operand?])
    | write mode n =>
      obtain rfl : mode = .weak := ok
      rw [Access.mapR_write eq] at ev
      exact ⟨.unit_write ev,fun _ _ => ⟨n,by rw [Exec.wv,Exec.acc?,ev]⟩⟩
    | copy k =>
      obtain ⟨rd,rfl,named⟩ := Access.mapR_copy eq
      obtain ⟨src,o,v,atK⟩ := ok
      obtain ⟨_,_,ev',_,map⟩ := unit_ev hn named atN (by rw [hx]; exact atK)
      rw [Access.mapR_read map] at ev'
      refine ⟨.copy ev,?_⟩
      intro hf _
      rw [Exec.wv,Exec.acc?,ev]
      exact hf.value ha (by simp [Exec.Reads,Exec.acc?,ev',Op.reads])
        (Exec.obj_unit ev') (ready.coherent hr he rd)
    | rmw =>
      obtain ⟨_,op⟩ := a
      cases op <;> simp [Op.mapR] at eq
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := eq
      exact False.elim (special (by rw [Exec.fp,ev]; exact ok.1)
        (by simp only [Exec.obj,Exec.acc?,ev,Option.any]; exact ok.2))

theorem empty (hf : G.Fed) (hi : ¬G.IsInit e) (mem : G.IsMemOp e) (hz : G.fp e = []) :
    G.Data e ∧ (G.Writes e → (G.wv e).owed = false) := by
  obtain ⟨data,w⟩ := ready.data hr he ha unpaired hi mem (.inl hz) fun h => absurd hz h
  refine ⟨data,fun hw => ?_⟩
  obtain ⟨n,eq⟩ := w hf hw
  rw [eq]
  rfl

end Lachesis.Flow.Barriers.Description.Evidence
