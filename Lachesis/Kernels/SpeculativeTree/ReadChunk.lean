import Kernels.SpeculativeTree.ReadView

/-! # Global reads in walk and chunk -/

namespace Lachesis.SpeculativeTree.History
open Front Exec Chunk
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  (H : History S programs n calls) {t : S.Thread} {x : Batch}
  {i j k : Nat} {e : H.E} {v : Val} {ls : List Location} {r : Record}

theorem walk_view (ht : t.1.val%3 = 0)
    (he : H.X.ev e = .own t (t,i) k (.acc ⟨ls,.read .weak .ret v⟩))
    (hit : ∃ κ m b, (κ,Loc.heap m b) ∈ ls) : ReadView (calls (t.1.val/3)) t ls := by
  obtain ⟨_,_,_,ev,d,h⟩ := H.walk_seen ht he
  cases ev with
  | arg =>
    cases k <;> cases d <;> simp [argumentRead] at h
    rw [←h.1] at hit
    simp [paramBytes] at hit
  | input h' =>
    obtain ⟨a,mem,i,hi,v,_,hv,rfl⟩ := h'
    cases k <;> cases d <;> simp [wordRead] at h
    rw [←h.1]
    apply ReadView.input hi hv
    cases a <;> simp [CanWrite] at mem ⊢
  | _ => cases k <;> cases d <;> simp [startWait,wordWrite] at h

include H in
private theorem vector_view (ht : t.1.val%3 = 1)
    (hr : (i,r) ∈ vectorEvents (calls (t.1.val/3)) t)
    (ha : Ev.acc ⟨ls,.read .weak .ret v⟩ ∈ r.own.flatten) :
    ReadView (calls (t.1.val/3)) t ls := by
  let x := calls (t.1.val/3)
  let b := batch x t
  let c := chunk x t
  let u := t.2.2.val
  obtain ⟨hb,hc,hu⟩ := Chunk.bounds H ht
  simp only [vectorEvents] at hr
  split at hr
  case isFalse => cases hr
  rename_i active
  have last : base c u+3 < x.vocab := ((H.inputs t.1).vector_lt hc hu).2 active
  have four {a : Tensor} {f} (kind : a = .target ∨ a = .draft)
      (eq : r = fourRead (S:=S) x t a (arrayIndex x b c u) f) : ReadView x t ls := by
    rw [eq] at ha
    simp only [fourRead,readVec,List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_map] at ha
    obtain ⟨⟨fp,d⟩,hp,h⟩ := ha
    have hfp := (Access.mk.inj (Ev.acc.inj h)).1
    change fp = ls at hfp
    subst fp
    have idx := List.mk_mem_zipIdx_iff_getElem?.mp hp
    rw [List.getElem?_map] at idx
    obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp idx
    have := List.mem_range.mp (List.mem_of_getElem? hw)
    rw [arrayIndex,Nat.add_assoc]
    exact H.token_view (b:=b) (z:=base c u+w) (by omega) hb (by change _ < x.vocab; omega) kind
  rcases List.mem_append.mp hr with u|u
  · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at u
    rcases u with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,eq⟩
    · simp [metaRead] at ha; rw [ha.1]
      exact .metadata (j:=1) (by omega) hb (by decide) (.inl rfl)
    · simp [metaRead] at ha; rw [ha.1]
      exact .metadata (j:=0) (by omega) hb (by decide) (.inl rfl)
    · exact four (.inl rfl) eq
  split at u
  · cases u
  exact four (.inr rfl) (Prod.mk.inj (List.mem_singleton.mp u)).2

theorem chunk_view (ht : t.1.val%3 = 1) (full : ∀ u, H.Present u)
    (he : H.X.ev e = .own t (t,i) k (.acc ⟨ls,.read .weak .ret v⟩))
    (hit : ∃ κ m b, (κ,Loc.heap m b) ∈ ls) : ReadView (calls (t.1.val/3)) t ls := by
  let Q := view H t ht
  obtain ⟨r,j,hr,h⟩ := Q.actions (Q.complete H.transfers (.inl full) (full t)) he
  obtain ⟨st,hs,ha⟩ := Option.bind_eq_some_iff.mp h
  have ha := List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? ha⟩
  rcases Trace.mem_events.mp hr with h|⟨_,rfl⟩|h|⟨_,_,_,rfl⟩|⟨_,_,_,_,rfl⟩|
    ⟨_,_,_,_,_,_,rfl⟩|⟨_,_,_,_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
  · rcases List.mem_append.mp h with h|h
    · split at h
      · cases h
      cases List.mem_singleton.mp h
      simp [startWait] at ha
    obtain ⟨_,_,eq⟩ := List.mem_map.mp h
    cases eq
    simp [argumentRead] at ha
    rw [ha.1] at hit
    simp [paramBytes] at hit
  · simp at ha
  · exact H.vector_view ht h ha
  · unfold Trace.meetRecord at ha
    split at ha <;> simp [Dispatch.ballot,Dispatch.barrier,Dispatch.rendezvous,barEvs] at ha
  · simp [stored,writeVec] at ha
  · simp only [fetched,readVec,List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_map] at ha
    obtain ⟨⟨fp,d⟩,hp,h⟩ := ha
    cases h
    have idx := List.mk_mem_zipIdx_iff_getElem?.mp hp
    rw [AllReduce.sharedVec,List.getElem?_map] at idx
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp idx
    simp [AllReduce.sharedBytes] at hit
  · simp [output,wordWrite] at ha
  · simp at ha
  · simp at ha

end Lachesis.SpeculativeTree.History
