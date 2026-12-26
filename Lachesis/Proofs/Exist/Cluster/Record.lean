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

private theorem peer {u n flag cond w} :
    ∀ x ∈ ((ℓ.env d c t).peerWait (.alloc u n) flag cond w).flatten, Own slot x := by
  intro x hx
  obtain ⟨_,hst,hx⟩ := List.mem_flatten.mp hx
  obtain rfl := Env.mem_peerWait hst
  obtain rfl := List.mem_singleton.mp hx
  exact point rfl (fun _ _ _ _ e => by cases e)

private theorem matrix (geo : Frame ℓ d) (valid : c < ℓ.nctas) {k tr n i ls} {α : Type} {zs : List (List Loc × α)}
    {f : List Loc × α → Op Empty .thread}
    (hl : (ℓ.env d c t).matrixCells k tr n i = some ls) (hz : ∀ p ∈ zs, p.1 ∈ ls) :
    ∀ x ∈ zs.map (fun p => Ev.acc ⟨p.1,f p⟩), Own slot x := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact .inl (fixed ((geo.matrixCells valid hl).2 _ (hz p hp)))

private theorem words {sh pk n a h ls} {α : Type} {zs : List (Loc × α)}
    {f : Loc × α → Op Nat .unit} (hl : (ℓ.env d c t).tcCells sh pk n a h = some ls) (hz : ∀ p ∈ zs, p.1 ∈ ls) :
    Single.Work (zs.map (fun p => ⟨[p.1],f p⟩)) := by
  intro b hb
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
  refine ⟨⟨.sp .tmem,?_⟩,fun _ => List.nodup_singleton _⟩
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  exact tcCells hl _ (hz p hp)

set_option maxHeartbeats 1600000 in
private theorem dependent (geo : Frame ℓ d) (valid : c < ℓ.nctas)
    {i : Instr Reg} {told : Told} {pick : Pick}
    (hi : ¬ Exist.independent i) (h : Instr.step (ℓ.env d c t) s told pick i = some (r,z)) :
    Writes (Own ((ℓ.env d c t).meet (i.maskAt (ℓ.env d c t) s) s.meets)) r := by
  cases i <;> try exact (hi rfl).elim
  case' bar => cases ‹BarForm _›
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
    obtain ⟨_,_,_,he,rest⟩ := h
    cases_type* And Exists
    subst_vars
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
      | (rcases hx with rfl|rfl <;> exact point rfl (fun _ _ _ _ e => by cases e))
      | (subst x; exact point rfl (fun _ _ _ _ e => by cases e))
  case cluWait | cluArrive =>
    obtain ⟨_,_,h⟩ := h
    apply met h
    intro x hx
    simp at hx
    subst x
    exact point rfl (fun _ _ _ _ e => by cases e)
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
    exact point rfl (fun _ _ _ _ e => by cases e)

  case alloc =>
    obtain ⟨_,_,k,hk,l,hl,_,_,ld,hd,ss,hss,h⟩ := h
    obtain ⟨u,m,rfl⟩ := KLaunch.env_alloc hl
    apply tc h
    · intro xs h
      cases hp : d.paired
      · obtain rfl := Option.some.inj ((ℓ.sides d hp c t).symm.trans hss)
        simp [ℓ.pair_none d hp,Env.side,Side.own,Option.bind_eq_some_iff] at h
        obtain ⟨_,cs,hc,rfl⟩ := h
        intro x hx
        simp at hx
        rcases hx with rfl|rfl|rfl|rfl
        · exact point rfl (fun _ _ _ _ e => by cases e)
        · obtain ⟨nd,data⟩ := geo.span valid hc le_rfl (units_bound hk).2
          exact .inl ⟨⟨_,fun l hl => (data l hl).data⟩,fun _ => nd⟩
        · exact .inl (fixed (geo.bytes valid hd))
        · exact point rfl (fun _ _ _ _ e => e)
      simp only [paired_env hp] at h
      split at h
      · obtain rfl := Option.some.inj h
        intro x hx
        simp [pairOf] at hx
        rcases hx with rfl|rfl|rfl|rfl
        · exact point rfl (fun _ _ _ _ e => by cases e)
        · exact .inl (fixed (geo.bytes valid hd))
        · exact point rfl (fun _ _ _ _ e => by cases e)
        · exact point rfl (fun _ _ _ _ e => e)
      · simp only [Option.bind_eq_some_iff,Option.some.injEq] at h
        obtain ⟨_,-,cs,hc,rfl⟩ := h
        have hc' := geo.pairSpan hp valid hss (by decide) (units_bound hk).2 hc
        intro x hx
        split at hx <;> simp [pairOf] at hx
        all_goals
          repeat' first | (rcases hx with rfl|hx)
          all_goals first
            | exact .inl (fixed (geo.bytes valid hd))
            | exact .inl ⟨⟨_,hc'.2⟩,fun _ => hc'.1⟩
            | exact point rfl (fun _ _ _ _ e => e)
            | exact point rfl (fun _ _ _ _ e => by cases e)
    · intro x hx
      simp at hx
      subst x
      exact point rfl (fun _ _ _ _ e => e)
  case dealloc =>
    obtain ⟨_,_,_,_,k,hk,l,hl,h⟩ := h
    obtain ⟨u,m,rfl⟩ := KLaunch.env_alloc hl
    apply tc h _ peer
    intro xs h
    obtain ⟨_,hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    intro x hx
    simp at hx
    rcases hx with rfl|rfl
    · exact point rfl (fun _ _ _ _ e => by cases e)
    · obtain ⟨nd,data⟩ := geo.span valid hc le_rfl (units_bound hk).2
      exact .inl ⟨⟨_,fun l hl => (data l hl).data⟩,fun _ => nd⟩
  case relinquish =>
    obtain ⟨l,hl,h⟩ := h
    obtain ⟨u,m,rfl⟩ := KLaunch.env_alloc hl
    apply tc h _ peer
    intro xs h
    obtain rfl := Option.some.inj h
    intro x hx
    simp at hx
    subst x
    exact point rfl (fun _ _ _ _ e => by cases e)
  case tcLd =>
    obtain ⟨_,_,_,hl,h⟩ := h
    exact issued h (words hl fun _ h => List.fst_mem_of_mem_zipIdx h)
  case tcSt =>
    obtain ⟨_,_,_,hl,_,_,h⟩ := h
    exact issued h (words hl fun _ h => (List.of_mem_zip h).1)
  case ldmatrix | stmatrix =>
    cases_type* And Exists
    rename_i h
    split at h
    · rename_i hls
      apply met h
      rw [List.flatten_cons,List.flatten_nil,List.append_nil]
      exact matrix geo valid hls fun _ h => by first | exact List.fst_mem_of_mem_zipIdx h | exact (List.of_mem_zip h).1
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
theorem record_own (read : Read d)
    (geo : Frame ℓ d) (valid : c < ℓ.nctas)
    (hv : Valid (ℓ.env d c t) s r z) : ∀ x ∈ r.own.flatten, Own (Exist.slotAt (ℓ.env d c t) s) x := by
  unfold Valid at hv
  split at hv
  · rename_i g i line
    rcases post_of_step hv with ⟨-,_,_,h⟩ | ⟨-,rfl,-⟩
    · by_cases hi : Exist.independent i
      · exact fun x hx => .inl (single_own geo valid (read.body _ (List.mem_of_getElem? line)) hi h x hx)
      · rw [Exist.slotAt,Exist.lineMask_eq line]; exact (dependent geo valid hi h).actions
    · simp
  · exact hv.elim

/-- A step that reads no map in memory has proper events and units. -/
theorem record (read : Read d)
    (geo : Frame ℓ d) (valid : c < ℓ.nctas)
    (hv : Valid (ℓ.env d c t) s r z) (nomap : ∀ u ∈ r.unit, ∀ x ∈ u, ∀ b, x.op.operand? ≠ some (.map b)) :
    Writes (Own (Exist.slotAt (ℓ.env d c t) s)) r := by
  unfold Valid at hv
  split at hv
  · rename_i g i line
    rcases post_of_step hv with ⟨-,_,_,h⟩ | ⟨-,rfl,-⟩
    · by_cases hi : Exist.independent i
      · exact ProperRecord.independent
          (single geo valid (read.body _ (List.mem_of_getElem? line)) hi (fun _ _ _ _ _ _ _ _ _ => nomap) h)
      · rw [Exist.slotAt,Exist.lineMask_eq line]; exact dependent geo valid hi h
    · exact ProperRecord.independent Realizable.Single.silent
  · exact hv.elim

end Lachesis.Exist.Cluster
