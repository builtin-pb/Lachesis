import Proofs.Kit.Barriers.Access.Physical
import Proofs.Kit.Barriers.Trace.Footprints

/-! # Effects other than a phase contribution -/

namespace Lachesis.Flow.Barriers

open Exec.Protocol

section

variable {L : Type} {e : Env Nat L} {s s' : State} {r : StepOut L} {i : Instr Nat}

def NoPost (r : StepOut L) :=
  (∀ xs ∈ r.own, ∀ a ∈ xs, separate a) ∧ ∀ xs ∈ r.unit, ∀ a ∈ xs, other a

namespace NoPost

theorem meet {x : Nat} {ord ok : Bool} {mt : Meet} {rest : List (List (Ev L))} {so : Option State}
    (h : meetStep e s i x ord mt rest so ok = some (r,s'))
    (hr : ∀ xs ∈ rest, ∀ a ∈ xs, separate a) : NoPost r := by
  simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  split at h <;> obtain ⟨rfl,_⟩ := Prod.mk.inj h
  · simpa [NoPost,syncEvs,meetEv,separate,phaseTest,other,contribution] using hr
  · simp [NoPost,meetEv,separate]

theorem tc {x : Nat} {mt : Meet} {rest : Unit → Option (List (List (Ev L)))} {after : List (List (Ev L))}
    (h : tcStep e s i x mt rest after = some (r,s'))
    (hr : ∀ rs, rest () = some rs → ∀ xs ∈ rs, ∀ a ∈ xs, separate a)
    (ha : ∀ xs ∈ after, ∀ a ∈ xs, separate a) : NoPost r := by
  unfold tcStep at h
  split at h
  · obtain ⟨rs,hs,h⟩ := Option.bind_eq_some_iff.mp h
    exact meet h fun xs hx => (List.mem_append.mp hx).elim (hr rs hs xs) (ha xs)
  exact meet h ha

theorem issue {x : Nat} {mt : Meet} {op : AsyncOp} {u : List (Access L Nat .unit)} {s0 : State}
    (h : tcIssue e s i x mt op u s0 = some (r,s')) (hu : ∀ b ∈ u, other b) : NoPost r := by
  simp only [tcIssue,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
  obtain ⟨⟨a,_⟩,hm,h⟩ := h
  cases h
  have ho := (meet hm (by simp)).1
  simpa [NoPost,separate,hu] using And.intro ho hu

theorem mma {k d o a aT b j ms sc en} (ht : Took e s (.mma k d o a aT b j ms sc en) r s') :
    NoPost r := by
  obtain ⟨_,h⟩ := ht
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨_,_,_,_,_,_,_,_,us,hus,rfl,_⟩ := h
  refine ⟨by simp [separate],?_⟩
  intro u hu ac hac
  obtain ⟨⟨_,_,_⟩,_,he⟩ := Front.mapM_mem hus u hu
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at he
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := he
  rcases List.mem_append.mp hac with before | after
  · obtain ⟨⟨⟨_,_⟩,_⟩,_,rfl⟩ := List.mem_map.mp before
    trivial
  · split at after <;> simp at after
    subst ac
    trivial

theorem bulk {dw sw d a sz cm g} (ht : Took e s (.cpBulk dw sw d a sz none cm g) r s') :
    NoPost r := by
  obtain ⟨_,h⟩ := ht
  simp only [Instr.step,Option.mapM_none,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,us,hus,rfl,_⟩ := h
  refine ⟨by simp [separate],?_⟩
  intro u hu ac hac
  obtain ⟨⟨⟨_,_⟩,_,_⟩,_,he⟩ := Front.mapM_mem hus u hu
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at he
  obtain ⟨_,_,_,_,rfl⟩ := he
  rcases List.mem_append.1 hac with hac | hac
  · simp only [Option.mem_toList,Option.bind_eq_some_iff,Option.map_eq_some_iff] at hac
    obtain ⟨_,_,_,_,rfl⟩ := hac
    trivial
  obtain ⟨-,hac⟩ := List.mem_ite_nil_right.1 hac
  simp at hac
  rcases hac with rfl | rfl | ⟨-,rfl⟩ <;> trivial

theorem alloc {a n} (ht : Took e s (.alloc a n) r s') : NoPost r := by
  obtain ⟨_,h⟩ := ht
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := h
  apply tc h _ (by simp [separate,phaseTest,other])
  intro rs hrs
  split at hrs
  · cases hrs
    simp only [List.forall_mem_append,List.forall_mem_cons,List.forall_mem_map]
    simp [separate,phaseTest,other,contribution,Cond.cmp]
  · simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hrs
    obtain ⟨_,_,_,_,_,_,rfl⟩ := hrs
    split <;> simp only [List.forall_mem_append,List.forall_mem_cons,List.forall_mem_map] <;> simp [separate,phaseTest,other,contribution,Cond.cmp]

end NoPost

end

/-! ## A step the observer leaves out contributes no phase update -/

section

variable {L : Type} {e : Env Nat L} {s s' : State} {r : StepOut L} {i : Instr Nat} {u : Uses}

set_option maxHeartbeats 1000000 in
theorem NoPost.silent (ht : Took e s i r s') (hu : uses i = some u) (h : u.report = none) :
    NoPost r := by
  unfold uses at hu
  split at hu
  case' h_10 =>
    obtain ⟨p,he,hv⟩ := Option.bind_eq_some_iff.mp hu
    fun_cases port i <;> simp only [port] at he
    all_goals try split at he
    all_goals cases he
    all_goals try (cases hv; contradiction)
    all_goals try exact NoPost.alloc ht
    all_goals try exact NoPost.mma ht
    all_goals try exact NoPost.bulk ht
  case' h_4 fld => cases fld
  all_goals try (cases hu; contradiction)
  all_goals
    obtain ⟨_,ht⟩ := ht
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at ht
    try cases_type* And Exists
    try subst_vars
  all_goals first
    | refine NoPost.meet ‹_› ?_
    | refine NoPost.issue ‹_› ?_
    | refine NoPost.tc ‹_› ?_ ?_
    | unfold NoPost
  all_goals try unfold Env.peerWait
  all_goals try split
  all_goals try simp only [List.forall_mem_map]
  all_goals simp [separate,phaseTest,other,contribution,Option.bind_eq_some_iff]
  all_goals intros; subst_vars; trivial

end

/-! ## The lane observer and instruction events coincide on the live prefix -/

section

variable {L : Type} {e : Env Nat L} {inp : Inputs} {place : LocalWord → List L}
  {s s' : State} {r : StepOut L} {ps : List Pulse} {i : Instr Nat}

theorem Addressed.init (A : Addressed e inp place) {a n} (ho : reports e inp s (.mbInit a n) = some ps)
    (ht : Took e s (.mbInit a n) r s') :
    ∃ z v, Emits r place ps z v := by
  simp only [reports,uses,port,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Uses.observe,onAddress] at ho
  obtain ⟨ns,hns,h⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨x,y,hx,hy,rfl⟩ := Warp.mapM_two hns
  obtain ⟨_,ble,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨⟨⟩,hm⟩ := ht
  simp only [Instr.step,hx,hy,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hm
  obtain ⟨fp,hf,c,hc,rfl,_⟩ := hm
  have eq : c.val = y % 2^32 := by
    unfold mbCount at hc
    split at hc <;> first | cases hc; rfl | contradiction
  rw [A.bytes (.inl rfl) ((Option.guard_eq_some' _).mp ble) hf,← eq]
  exact Emits.init _ _

/-- Eliminate an instruction with a reported effect by its decoded form. -/
theorem cases_report {u : Uses} (hu : uses i = some u) (h : u.report ≠ none)
    {goal : Instr Nat → Prop}
    (cancel : ∀ a mb, goal (.tryCancel a mb true))
    (arrive : ∀ sp d a k tx, sp = .sp .shared ∨ sp = .cluster →
      goal (.arrive (.strong (.relaxed,.release) .cta) sp d a k tx))
    (init : ∀ a n, goal (.mbInit a n))
    (parity : ∀ d a q hint, goal (.waitLoop .acquire .cta d a .parity q [] d false hint))
    (sync : ∀ b n w, goal (.bar b n w))
    (commit : ∀ a, goal (.commit a none))
    (load : ∀ d a cs mb, goal (.cpBulk (.sp .shared) (.sp .global) d a (.tile [cs]) (some mb) none false)) :
    goal i := by
  unfold uses at hu
  split at hu <;> try (cases hu; contradiction)
  · apply cancel
  · apply arrive; right; rfl
  obtain ⟨p,he,hm⟩ := Option.bind_eq_some_iff.mp hu
  fun_cases port i <;> simp only [port] at he
  all_goals try split at he
  all_goals cases he
  all_goals try (cases hm; contradiction)
  all_goals first
    | apply init
    | apply parity
    | apply sync
    | apply commit
    | apply load
    | apply arrive; left; rfl

theorem Addressed.taken (A : Addressed e inp place) (ho : reports e inp s i = some ps)
    (ht : Took e s i r s') (ok : s'.fault = false) (size : Credits e inp) :
    ∃ z v, Emits r place ps z v := by
  obtain ⟨u,hu,hp⟩ := Option.bind_eq_some_iff.mp ho
  by_cases h : u.report = none
  · have q := NoPost.silent ht hu h
    simp only [Uses.observe,h,Option.some.injEq] at hp
    subst ps
    exact Emits.silent q.1 q.2
  revert ho ht size
  apply cases_report hu h (goal := fun i => reports e inp s i = some ps → Took e s i r s' →
    Credits e inp → ∃ z v, Emits r place ps z v)
  · exact fun _ _ ho ht _ => A.cancel ho ht
  · rintro _ _ _ _ _ (rfl|rfl) ho ht _ <;> simp only [reports,uses,port,Option.bind_eq_bind,
      Option.bind_some,Option.pure_def] at ho
    · exact A.arrive (.inl rfl) ho ht
    · exact A.arrive (.inr rfl) ho ht
  · exact fun _ _ ho ht _ => A.init ho ht
  · exact fun _ _ _ _ ho ht _ => A.parity ho ht
  · exact fun _ _ _ ho ht _ => A.sync ho ht ok
  · exact fun _ ho ht _ => A.commit ho ht
  · exact fun _ _ _ _ ho ht size => A.load ho size ht

variable [DecidableEq L]

theorem Addressed.step (A : Addressed e inp place)
    (hv : Valid e s r s') (ok : s'.fault = false) (ho : observe e inp s = some ps)
    (size : Credits e inp) :
    ∃ z v, Emits r place ps z v := by
  obtain ⟨hf,g,i,hi,_⟩ := Warp.stepFacts hv
  cases hg : g.eval e s with
  | none => simp [observe,hi,hg] at ho
  | some on =>
    cases on with
    | false =>
      obtain ⟨rfl,_⟩ := (skip hi hg hf).2 _ _ hv
      simp [observe,hi,hg] at ho
      subst ps
      exact Emits.silent (by simp) (by simp)
    | true =>
      obtain ⟨u,hu,h⟩ := (show ∃ u, uses i = some u ∧ u.checked inp (g,i) (s.val e) = some ps
        from by simpa [observe,hi,hg,Option.bind_eq_some_iff] using ho)
      exact A.taken (Option.bind_eq_some_iff.mpr ⟨u,hu,Option.eq_some_of_filter_eq_some h⟩)
        (took hi hg hf hv) ok size

/-- No instruction reporting a phase contribution can emit one on the
last failed step. An unsuccessful named sync has the meeting alone. -/
theorem NoPost.failed (hv : Valid e s r s') (fault : s'.fault = true)
    (supports : ∀ {g i}, (g,i) ∈ e.code → ∃ u, uses i = some u) : NoPost r := by
  obtain ⟨g,i,x,ins,hi,mask,hm,_⟩ := Warp.step_fault hv fault
  obtain ⟨live,g',i',hi',facts⟩ := Warp.stepFacts hv
  rw [hi] at hi'
  cases hi'
  have ht := took hi (facts.meet _ _ _ hm).2.1 live hv
  obtain ⟨u,hu⟩ := supports (List.mem_of_getElem? hi)
  by_cases h : u.report = none
  · exact NoPost.silent ht hu h
  revert mask ht
  apply cases_report hu h (goal := fun i => i.mask.isSome → Took e s i r s' → NoPost r)
  all_goals intros
  all_goals try contradiction
  obtain ⟨⟨mt,u,v⟩,he⟩ := ‹Took ..›
  cases ‹BarForm Nat› <;>
    simp only [Instr.step,meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.bind_some,Option.some.injEq] at he <;>
    repeat obtain ⟨_,_,he⟩ := he
  all_goals split at he <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  all_goals first
    | exact (Bool.false_ne_true (live.symm.trans fault)).elim
    | simp [NoPost,separate,meetEv]

end

end Lachesis.Flow.Barriers
