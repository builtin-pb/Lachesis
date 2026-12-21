import Proofs.Exist.Cluster.Work

/-!
# Footprints of independent steps

For a multicast, split the transfer into copied bytes and zero fills
after checking the original list of offsets. The same uniqueness then
holds for each write, including when the issue has many destinations.
-/

namespace Lachesis.Exist.Cluster

open Front Realizable Realizable.Single

variable {ℓ : KLaunch} {d : KDecoded} {c t : Nat}

private theorem unitFixed {op : Op Nat .unit} {ls : List Loc} {w : Win} {k : Nat}
    (hp : ls.Nodup ∧ ls.length = k ∧ ∀ l ∈ ls, Layout.Data w l) :
    DataFp ls ∧ Proper (⟨ls,op⟩ : Access Loc Nat .unit) :=
  ⟨⟨w,hp.2.2⟩, fun _ => hp.1⟩

private theorem bulkUnit (geo : Frame ℓ d) (valid : c < ℓ.nctas)
    {s : TState Reg} {dw sw dst src a sz ps w ad ls} {cm : Option Nat}
    (hc : (ℓ.env d c t).copies s dw sw dst src ((ℓ.env d c t).tmap a) sz = some ps)
    (dir : cm.isSome → dw = .cluster ∧ sw = .sp .global)
    (hd : (w, ad) ∈ (ℓ.env d c t).dests dw cm)
    (hs : (((ps.partition (·.1.isSome)).1.filterMap (·.1)).mapM
      ((ℓ.env d c t).locate sw 1)) = some ls)
    {ld lf : List Loc}
    (hw : ((ps.partition (·.1.isSome)).1.mapM fun p => do
      (ℓ.env d c t).locate w 1 (← ad p.2)) = some ld)
    (hf : ((ps.partition (·.1.isSome)).2.mapM fun p => do
      (ℓ.env d c t).locate w 1 (← ad p.2)) = some lf)
    {v : Val} {sg : Option (Access Loc Nat .unit)}
    (hg : ∀ a ∈ sg.toList, ∃ m, (ℓ.env d c t).bytes w 8 8 m = some a.fp) :
    Work ([⟨ls, .read .weak (.feed .src) v⟩, ⟨ld, .copy 0⟩] ++ sg.toList ++
      if lf.isEmpty then [] else [⟨lf, .write .weak 0⟩]) := by
  have dist : cm.isSome → (ps.map fun x => x.2 % PTX.ctaSharedWindow).Nodup := by
    intro hi
    obtain ⟨rfl,rfl⟩ := dir hi
    cases cm with
    | none => cases hi
    | some _ => exact geo.offsets hc hd hw hf
  obtain ⟨nd,_,hdata⟩ := geo.bulk valid hc dist hd subcopy.1 hw
  obtain ⟨nf,_,hfdata⟩ := geo.bulk valid hc dist hd subcopy.2 hf
  intro b hb
  rw [List.mem_append, List.mem_append, List.mem_cons, List.mem_singleton] at hb
  rcases hb with ((rfl | rfl) | hb) | hb
  · refine ⟨⟨sw, fun l hl => ?_⟩, fun h => by cases h⟩
    obtain ⟨_,_,h⟩ := mapM_mem hs _ hl
    exact Layout.locate h
  · exact ⟨⟨w,hdata⟩, fun _ => nd⟩
  · obtain ⟨_,hl⟩ := hg b hb
    exact unitFixed (geo.bytes valid hl)
  · split at hb
    · simp at hb
    · obtain rfl := List.mem_singleton.mp hb
      exact ⟨⟨w,hfdata⟩,fun _ => nf⟩

private theorem onlyOwn {xs : List (Ev Loc)} (h : ∀ x ∈ xs, Action x) :
    Writes Action ⟨[xs],[]⟩ :=
  ⟨by simpa using h,by simp⟩

private theorem one {x} (h : Action x) : Writes Action ⟨[[x]],[]⟩ :=
  onlyOwn (by simpa using h)

private theorem issue {i : AsyncOp} {bs} (h : Work bs) : Writes Action ⟨[[.issue i]],[bs]⟩ :=
  ⟨by simp [Action],by simpa using h⟩

set_option maxHeartbeats 2400000 in
/-- An independent step's accesses are proper data accesses, when a bulk copy reads no map in memory (`nomap`):
a map in memory can have any box or strides. -/
theorem single (geo : Frame ℓ d)
    (valid : c < ℓ.nctas)
    {s z : TState Reg} {i : Instr Reg} {choice : Choice i} {r : StepOut Loc}
    (checked : Reader.Checked i) (hi : Exist.independent i)
    (nomap : ∀ dw sw dst src sz mb cm g, i = .cpBulk dw sw dst src sz mb cm g →
      ∀ u ∈ r.unit, ∀ x ∈ u, ∀ b ok, x.op.operand? ≠ some (.map b ok))
    (h : Instr.step (ℓ.env d c t) s i choice = some (r,z)) : Writes Action r := by
  cases i <;> try cases hi
  case mma => exact mma geo valid h
  case tcCp => exact tcCp geo valid h
  all_goals try (change _ × _ at choice; obtain ⟨_,_⟩ := choice)
  all_goals
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.guard_eq_some',Option.some.injEq,Prod.mk.injEq] at h
  case ld | ldNc =>
    obtain ⟨_,_,_,he,_,_,rfl,_⟩ := h
    apply onlyOwn
    intro x hx
    obtain ⟨⟨l,_⟩,hz,rfl⟩ := List.mem_map.mp hx
    exact ⟨⟨_,((geo.elems valid he).2 l (List.of_mem_zip hz).1).2.2⟩, fun hw => by cases hw⟩
  case st =>
    obtain ⟨_,_,_,he,_,_,rfl,_⟩ := h
    apply onlyOwn
    intro x hx
    obtain ⟨⟨l,_⟩,hz,rfl⟩ := List.mem_map.mp hx
    exact fixed ((geo.elems valid he).2 l (List.of_mem_zip hz).1)
  case atom =>
    obtain ⟨_,_,_,he,_,_,_,_,_,_,rfl,_⟩ := h
    exact one (fixed (geo.bytes valid he))
  case red =>
    obtain ⟨_,_,_,he,_,_,_,_,_,_,rfl,_⟩ := h
    apply onlyOwn
    intro x hx
    obtain ⟨⟨⟨l,_⟩,_⟩,hz,rfl⟩ := List.mem_map.mp hx
    exact fixed ((geo.elems valid he).2 l (List.of_mem_zip (List.of_mem_zip hz).1).1)
  case mbInit | mbInval | arrive | mbTx | test | tmapReplace =>
    obtain ⟨_,_,_,he,_⟩ := h
    cases_type* And Exists
    subst_vars
    exact one (fixed (geo.bytes valid he))
  case cpBulk dw sw dst src sz mb cm g vm vs =>
    have nomap := nomap _ _ _ _ _ _ _ _ rfl
    obtain ⟨_,_,_,_,ms,_,_,_,_,_,_,_,lm,_,_,hvm,ps,hc,_,hs,mask,hm,_,_,us,hu,rfl,_⟩ := h
    cases lm with
    | some l =>
      obtain ⟨v,rfl⟩ := Option.isSome_iff_exists.1 (by simpa using hvm.symm : vm.isSome)
      cases us with
      | nil => exact ⟨by simp,by simp⟩
      | cons u _ =>
        obtain ⟨_,-,hf⟩ := mapM_mem hu u (by simp)
        simp only [Option.bind_eq_some_iff,Option.some.injEq] at hf
        obtain ⟨_,-,_,-,_,-,rfl⟩ := hf
        exact (nomap _ List.mem_cons_self _ (List.mem_append_left _ (List.mem_singleton_self _)) _ _ rfl).elim
    | none =>
      cases vm
      swap
      · simp at hvm
      simp only [Option.bind_none, Option.map_none, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_none,
        Option.toList_none, List.length_nil, List.nil_append] at hc hu
      simp only [hc, Option.isSome_some, ite_true] at hu
      have dir : mask.isSome → dw = .cluster ∧ sw = .sp .global := by
        intro hi
        cases cm with
        | none => simp [Option.mapM_none] at hm; subst mask; cases hi
        | some m => exact checked rfl
      apply unitOf
      intro bs hb
      obtain ⟨⟨⟨w,ad⟩,_,_⟩,hd,ha⟩ := mapM_mem hu bs hb
      simp only [Option.bind_eq_some_iff,Option.some.injEq] at ha
      obtain ⟨_,hw,_,hf,_,hg,rfl⟩ := ha
      apply bulkUnit geo valid hc dir (List.of_mem_zip hd).1 hs hw hf
      intro a h
      cases ms with
      | none =>
        simp only [Option.mapM_none,Option.pure_def,Option.some.injEq] at hg
        subst_vars
        cases h
      | some m =>
        cases g <;>
          simp only [Bool.false_eq_true,ite_false,ite_true,Option.mapM_some,Option.map_eq_map,
            Option.map_eq_some_iff,Option.bind_eq_some_iff,Option.some.injEq] at hg
        all_goals
          cases_type* And Exists
          subst_vars
          obtain rfl := List.mem_singleton.mp h
          exact ⟨_,by assumption⟩
  case tryCancel =>
    obtain ⟨_,_,_,_,_,_,_,hu,rfl,_⟩ := h
    apply unitOf
    intro bs hb
    obtain ⟨⟨⟨_,_⟩,_⟩,_,ha⟩ := mapM_mem hu bs hb
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at ha
    obtain ⟨_,_,_,hw,_,_,_,hs,rfl⟩ := ha
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact unitFixed (geo.bytes valid hw)
    · obtain rfl := List.mem_singleton.mp hb
      exact unitFixed (geo.bytes valid hs)
  case cpReduce =>
    obtain ⟨_,_,_,_,_,_,ld,hw,_,_,_,hs,_,he,rfl,_⟩ := h
    apply issue
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨⟨_,(geo.bytes valid hs).2.2⟩, fun h => by cases h⟩
    obtain ⟨_,_,ha⟩ := mapM_mem he b hb
    obtain ⟨nd,_,hl⟩ := geo.bytes valid hw
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ha
    obtain rfl := Option.some.inj h
    exact ⟨⟨_,fun _ hx => hl _ (List.mem_of_mem_drop (List.mem_of_mem_take hx))⟩,fun _ => nd.drop.take⟩
  case redAsync _ _ _ _ _ mb _ _ =>
    obtain ⟨_,_,ls,he,_,_,_,_,lm,hlm,rfl,_⟩ := h
    apply issue
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact unitFixed (geo.bytes valid he)
    obtain ⟨l',hl',rfl⟩ := List.mem_map.mp hb
    rcases mb with _ | m
    · simp at hlm; subst hlm; simp at hl'
    · simp only [Option.mapM_some,Option.map_eq_map,Option.map_eq_some_iff] at hlm
      obtain ⟨b',hb',rfl⟩ := hlm
      simp at hl'; subst hl'
      simp only [Option.bind_eq_some_iff] at hb'
      obtain ⟨_,_,_,_,hm⟩ := hb'
      exact unitFixed (geo.bytes valid hm)
  case stAsync =>
    obtain ⟨_,_,_,_,_,_,_,he,_,_,_,hm,rfl,_⟩ := h
    apply issue
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨⟨l,_⟩,hz,rfl⟩ := List.mem_map.mp hb
      exact unitFixed ((geo.elems valid he).2 l (List.of_mem_zip hz).1)
    · obtain rfl := List.mem_singleton.mp hb
      exact unitFixed (geo.bytes valid hm)
  case cpAsync =>
    obtain ⟨_,_,_,_,_,_,ld,hd,_,_,hrd⟩ := h
    obtain ⟨nd,_,hl⟩ := geo.bytes valid hd
    have fill (m k : Nat) (b : Access Loc Nat .unit)
        (hb : b ∈ if m < k then [⟨ld.drop m,.write .weak 0⟩] else []) : DataFp b.fp ∧ Proper b := by
      split at hb
      · obtain rfl := List.mem_singleton.mp hb
        exact ⟨⟨_,fun _ hx => hl _ (List.mem_of_mem_drop hx)⟩,fun _ => nd.drop⟩
      · simp at hb
    split at hrd <;> simp only [Option.bind_some,Option.some.injEq,Prod.mk.injEq,
      Option.bind_eq_some_iff,List.nil_append,List.cons_append] at hrd
    · obtain ⟨rfl,_⟩ := hrd
      apply issue
      exact fun b hb => fill _ _ b hb
    · obtain ⟨_,hs,rfl,_⟩ := hrd
      apply issue
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨⟨_,(geo.bytes valid hs).2.2⟩,fun h => by cases h⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨⟨_,fun _ hx => hl _ (List.mem_of_mem_take hx)⟩,fun _ => nd.take⟩
      exact fill _ _ b hb
  case cpArrive =>
    obtain ⟨_,_,_,he,rfl,_⟩ := h
    constructor
    · intro x hx
      split at hx <;> simp at hx
      · rcases hx with rfl | rfl
        · trivial
        · exact fixed (geo.bytes valid he)
      · subst x; trivial
    · intro bs hb
      obtain rfl := List.mem_singleton.mp hb
      intro b hx
      obtain rfl := List.mem_singleton.mp hx
      exact unitFixed (geo.bytes valid he)
  case commit =>
    obtain ⟨_,_,_,_,_,_,_,hu,rfl,_⟩ := h
    apply unitOf
    intro bs hb
    obtain ⟨⟨⟨_,_⟩,_⟩,_,he⟩ := mapM_mem hu bs hb
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at he
    obtain ⟨_,_,_,he,rfl⟩ := he
    intro b hx
    obtain rfl := List.mem_singleton.mp hx
    exact unitFixed (geo.bytes valid he)
  case clcQuery =>
    obtain ⟨_,_,h⟩ := h
    split at h <;> simp [Option.bind_eq_some_iff] at h <;> cases_type* And Exists <;>
      subst_vars <;> exact silent
  case trap => cases h
  all_goals
    cases_type* And Exists
    subst_vars
    first | exact silent | (apply one; trivial)

/-- An independent step's own events are proper data accesses, whatever map a bulk copy reads. -/
theorem single_own (geo : Frame ℓ d)
    (valid : c < ℓ.nctas)
    {s z : TState Reg} {i : Instr Reg} {choice : Choice i} {r : StepOut Loc}
    (checked : Reader.Checked i) (hi : Exist.independent i)
    (h : Instr.step (ℓ.env d c t) s i choice = some (r,z)) : ∀ x ∈ r.own.flatten, Action x := by
  by_cases hb : ∃ dw sw dst src sz mb cm g, i = .cpBulk dw sw dst src sz mb cm g
  · obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := hb
    obtain ⟨_,_⟩ := choice
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.guard_eq_some',Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := h
    simp [Action]
  · exact (single geo valid checked hi (fun _ _ _ _ _ _ _ _ e => (hb ⟨_,_,_,_,_,_,_,_,e⟩).elim) h).actions

end Lachesis.Exist.Cluster
