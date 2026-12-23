import Proofs.Exist.Cluster.Single
import Proofs.Kit.Realizable.LayoutRecord

/-!
# Records in a decoded launch

A paired step has the same alternatives as an unpaired one.
It accesses data within one space or uses one resource word.
-/

namespace Lachesis.Exist.Cluster

open Front Realizable Realizable.Single Realizable.ProperRecord

variable {slot : Loc} {r : StepOut Loc} {s z : TState Reg}
variable {ℓ : KLaunch} {d : KDecoded} {c t : Nat}

private theorem peer (valid : c < ℓ.nctas) (geo : Frame ℓ d)
    {flag cond w} :
    ∀ x ∈ ((ℓ.env d c t).peerWait (.alloc c) flag cond w).flatten, Own slot x := by
  intro x hx
  cases hp : d.paired
  · simp [Env.peerWait,ℓ.pair_none d hp] at hx
  obtain ⟨u,map,_⟩ := geo.peer hp valid
  cases flag <;> simp [Env.peerWait,paired_env hp,pairOf,map] at hx
  subst x
  exact point rfl (fun _ _ _ e => by cases e)

private theorem allocWords (hp : d.paired) (valid : c < ℓ.nctas) (geo : Frame ℓ d)
    {ss ls} (hs : (ℓ.env d c t).sides = some ss)
    (h : ss.mapM (·.tm (.alloc c)) = some ls) :
    ss.length = 2 ∧ ∃ u v, ls = [.alloc u,.alloc v] := by
  obtain ⟨a,b,u,v,rfl,_,ha,hb⟩ := geo.sides hp valid hs
  refine ⟨rfl,u,v,?_⟩
  simp [ha.word,hb.word] at h
  exact h.symm

private theorem matrix (geo : Frame ℓ d) (valid : c < ℓ.nctas) {k tr n i ls} {α : Type} {ys : List α}
    {f : List Loc × α → Op Empty .thread}
    (hl : (ℓ.env d c t).matrixCells k tr n i = some ls) :
    ∀ x ∈ (ls.zip ys).map (fun p => Ev.acc ⟨p.1,f p⟩), Own slot x := by
  intro x hx
  obtain ⟨⟨l,_⟩,hz,rfl⟩ := List.mem_map.mp hx
  exact .inl (fixed ((geo.matrixCells valid hl).2 l (List.of_mem_zip hz).1))

private theorem words {sh pk n a h ls} {α : Type} {ys : List α}
    {f : Loc × α → Op Nat .unit} (hl : (ℓ.env d c t).tcCells sh pk n a h = some ls) :
    Single.Work ((ls.zip ys).map (fun p => ⟨[p.1],f p⟩)) := by
  intro b hb
  obtain ⟨⟨l,_⟩,hz,rfl⟩ := List.mem_map.mp hb
  refine ⟨⟨.sp .tmem,?_⟩,fun _ => List.nodup_singleton _⟩
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  exact tcCells hl _ (List.of_mem_zip hz).1

set_option maxHeartbeats 1600000 in
private theorem dependent (geo : Frame ℓ d) (valid : c < ℓ.nctas)
    {i : Instr Reg} {choice : Choice i}
    (hi : ¬ Exist.independent i) (h : Instr.step (ℓ.env d c t) s i choice = some (r,z)) :
    Writes (Own ((ℓ.env d c t).meet s.meets)) r := by
  cases i <;> try exact (hi rfl).elim
  case' bar => cases ‹BarForm _›
  all_goals try (change _ × _ at choice; obtain ⟨_,_⟩ := choice)
  all_goals
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.guard_eq_some',Option.some.injEq,Prod.mk.injEq] at h
  case waitLoop | spin =>
    obtain ⟨_,_,_,he,rest⟩ := h
    cases_type* And Exists
    subst_vars
    apply of_own
    intro x hx
    simp at hx
    rcases hx with rfl|rfl <;> exact access (geo.bytes valid he).2.2 (fun hw => by cases hw)
  case casSpin =>
    obtain ⟨_,_,_,he,_,_,_,_,_,_,_,_,rfl,_⟩ := h
    apply of_own
    intro x hx
    simp at hx
    rcases hx with rfl|rfl <;> exact .inl (fixed (geo.bytes valid he))
  case bar.arrive | bar.sync | bar.red =>
    cases_type* And Exists
    apply met ‹_›
    intro x hx
    simp only [barEvs] at hx
    split at hx <;> simp at hx
    all_goals first
      | (rcases hx with rfl|rfl <;> exact point rfl (fun _ _ _ e => by cases e))
      | (subst x; exact point rfl (fun _ _ _ e => by cases e))
  case cluWait | cluArrive =>
    obtain ⟨_,_,h⟩ := h
    apply met h
    intro x hx
    simp at hx
    subst x
    exact point rfl (fun _ _ _ e => by cases e)
  case barWarp | shfl | vote | redux | elect | mmaSync =>
    try cases_type* And Exists
    apply met (by assumption)
    simp
  case tcWait =>
    apply met h
    intro x hx
    simp at hx
    subst x
    exact .inl trivial
  case setmaxnreg =>
    obtain ⟨l,hl,h⟩ := h
    have he : l = .wg c (t/128) := (Option.some.inj hl).symm
    subst l
    apply met h
    intro x hx
    simp at hx
    subst x
    exact point rfl (fun _ _ _ e => by cases e)

  case alloc =>
    obtain ⟨_,_,k,hk,l,hl,_,_,ld,hd,ss,hss,h⟩ := h
    have he : l = .alloc c := (Option.some.inj hl).symm
    subst l
    apply tc h
    · intro xs h
      cases hp : d.paired
      · obtain rfl := Option.some.inj ((ℓ.sides d hp c t).symm.trans hss)
        simp [ℓ.pair_none d hp,Side.own,Option.bind_eq_some_iff] at h
        obtain ⟨_,cs,hc,rfl⟩ := h
        intro x hx
        simp at hx
        rcases hx with rfl|rfl|rfl|rfl
        · exact point rfl (fun _ _ _ e => by cases e)
        · obtain ⟨nd,data⟩ := geo.span valid hc le_rfl (units_bound hk).2
          exact .inl ⟨⟨_,fun l hl => (data l hl).data⟩,fun _ => nd⟩
        · exact .inl (fixed (geo.bytes valid hd))
        · exact point rfl (fun _ _ _ e => e)
      simp only [paired_env hp] at h
      split at h
      · obtain rfl := Option.some.inj h
        intro x hx
        simp [pairOf] at hx
        rcases hx with rfl|rfl|rfl|rfl
        · exact point rfl (fun _ _ _ e => by cases e)
        · exact .inl (fixed (geo.bytes valid hd))
        · exact point rfl (fun _ _ _ e => by cases e)
        · exact point rfl (fun _ _ _ e => e)
      · simp only [Option.bind_eq_some_iff,Option.some.injEq] at h
        obtain ⟨_,_,ls,hl,cs,hc,rfl⟩ := h
        obtain ⟨len,_,_,rfl⟩ := allocWords hp valid geo hss hl
        have hc' := geo.pairSpan hp valid hss (by decide) (units_bound hk).2 hc
        intro x hx
        split at hx <;> simp [pairOf,len] at hx
        all_goals
          repeat' first | (rcases hx with rfl|hx)
          all_goals first
            | exact .inl (fixed (geo.bytes valid hd))
            | exact .inl ⟨⟨_,hc'.2⟩,fun _ => hc'.1⟩
            | exact point rfl (fun _ _ _ e => e)
            | exact point rfl (fun _ _ _ e => by cases e)
    · intro x hx
      simp at hx
      subst x
      exact point rfl (fun _ _ _ e => e)
  case dealloc =>
    obtain ⟨_,_,_,_,k,hk,l,hl,h⟩ := h
    have he : l = .alloc c := (Option.some.inj hl).symm
    subst l
    apply tc h _ (peer valid geo)
    intro xs h
    obtain ⟨_,hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    intro x hx
    simp at hx
    rcases hx with rfl|rfl
    · exact point rfl (fun _ _ _ e => by cases e)
    · obtain ⟨nd,data⟩ := geo.span valid hc le_rfl (units_bound hk).2
      exact .inl ⟨⟨_,fun l hl => (data l hl).data⟩,fun _ => nd⟩
  case relinquish =>
    obtain ⟨l,hl,h⟩ := h
    have he : l = .alloc c := (Option.some.inj hl).symm
    subst l
    apply tc h _ (peer valid geo)
    intro xs h
    obtain rfl := Option.some.inj h
    intro x hx
    simp at hx
    subst x
    exact point rfl (fun _ _ _ e => by cases e)
  case tcLd | tcSt =>
    obtain ⟨_,_,_,hl,_,_,h⟩ := h
    apply issued h
    exact words hl
  case ldmatrix | stmatrix =>
    cases_type* And Exists
    rename_i h
    split at h
    · rename_i hls
      apply met h
      rw [List.flatten_cons,List.flatten_nil,List.append_nil]
      exact matrix geo valid hls
    · apply met h; simp
  case cpFenceProxy =>
    obtain ⟨_,_,_,_,⟨r0,_⟩,hm,ls,hls,h⟩ := h
    have own := (met hm (by simp)).actions
    split at h <;> simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at h <;>
      cases_type* And Exists <;> subst_vars <;> refine ⟨fun x hx => ?_,by simp⟩ <;>
      simp only [List.flatten_cons,List.flatten_nil,List.flatten_append,List.cons_append,List.nil_append,
        List.append_nil,List.mem_cons] at hx
    · rcases hx with rfl | rfl | rfl | hx
      · exact .inl (fixed (geo.bytes valid hls))
      · exact .inl (fixed (geo.bytes valid ‹(ℓ.env d c t).bytes (.sp .global) 128 128 _ = some _›))
      · exact .inl trivial
      · exact own x hx
    · rcases hx with rfl | hx
      · exact .inl (fixed (geo.bytes valid hls))
      · exact own x hx

/-- A step's own events are proper, whatever map it reads in memory. -/
theorem record_own {text : String} (hd : decodeKernelText text = .ok d)
    (geo : Frame ℓ d) (valid : c < ℓ.nctas)
    (hv : Valid (ℓ.env d c t) s r z) : ∀ x ∈ r.own.flatten, Own ((ℓ.env d c t).meet s.meets) x := by
  unfold Valid at hv
  split at hv
  · rename_i g i line
    obtain ⟨choice,h⟩ := hv
    simp only [step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,h⟩ := h
    split at h
    · by_cases hi : Exist.independent i
      · exact fun x hx => .inl (single_own geo valid (Reader.decoded_line hd line) hi h x hx)
      · exact (dependent geo valid hi h).actions
    · obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj h)
      simp
  · exact hv.elim

/-- A step that reads no map in memory has proper events and units. -/
theorem record {text : String} (hd : decodeKernelText text = .ok d)
    (geo : Frame ℓ d) (valid : c < ℓ.nctas)
    (hv : Valid (ℓ.env d c t) s r z) (nomap : ∀ u ∈ r.unit, ∀ x ∈ u, ∀ b ok, x.op.operand? ≠ some (.map b ok)) :
    Writes (Own ((ℓ.env d c t).meet s.meets)) r := by
  unfold Valid at hv
  split at hv
  · rename_i g i line
    obtain ⟨choice,h⟩ := hv
    simp only [step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,h⟩ := h
    split at h
    · by_cases hi : Exist.independent i
      · exact ProperRecord.independent
          (single geo valid (Reader.decoded_line hd line) hi (fun _ _ _ _ _ _ _ _ _ => nomap) h)
      · exact dependent geo valid hi h
    · obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj h)
      exact ProperRecord.independent Realizable.Single.silent
  · exact hv.elim

end Lachesis.Exist.Cluster
