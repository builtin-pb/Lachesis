import Proofs.FA4.Allocator.Close

/-! # Complete cell histories

The grant reads the unheld state. Every matrix access follows it and
precedes the free. An operand read must also follow a numeric writer.
The free need only see allocated cells. A tile that does no work can
leave all cells at the grant, which holds leftover contents.
-/

namespace Lachesis.FA4.Allocator

open Lachesis.Front Lachesis.FA4.Matrix
attribute [local irreducible] rectangle

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {d : KDecoded} {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t u : Thread ℓ} {c row col k j : Nat} {a b i w : E} {p : Point} {v : Val}

theorem Span.modifies (h : Span f G c a) : G.Writes a ∧ G.Reads a ∧ G.obj a := by
  cases h with
  | grant _ he | free _ he =>
    refine ⟨he.wr rfl,he.rd rfl,?_⟩
    obtain ⟨_,_,he'⟩ := he
    simp [Exec.obj,Exec.acc?,he',Op.obj,Upd.obj]

private theorem untied (h : Touch f G t p i a) : ¬G.IsInit a := by
  obtain ⟨_,he,_⟩ := h.2
  rintro ⟨_,_,he'⟩
  rw [he] at he'
  cases he'

private theorem rect_in {t : Thread ℓ} {p k x}
    (h : Here f G t p k a ⟨rectangle c 0 128 512,x⟩)
    (hb : G.In b (.cell c row col)) (ht : Touch f G u p' i b) : G.In a (.cell c row col) := by
  obtain ⟨hr,hc,_⟩ := ht.cell hb
  simp [Exec.In,h.fp,cell_rectangle,hr,hc]

namespace Context

variable (H : Context d f G) (M : Execution d f G)
include H

theorem cell (hi : ¬G.IsInit a) (hl : G.In a (.cell c row col)) :
    Span f G c a ∨ ∃ t p i, Touch f G t p i a :=
  (H.scope.cell hi hl).imp_left fun h => locate_cell H.trace H.full H.events.upTo h hl

theorem cell_local (hi : ¬G.IsInit a) (hl : G.In a (.cell c row col)) :
    G.originCta a = G.home (.cell c row col) := by
  rw [H.home]
  rcases H.cell hi hl with hs | ⟨t,p,i,h⟩
  · cases hs with
    | grant ht he | free ht he => exact (he.origin H).trans ht.1
  have hc := h.cta hl
  obtain ⟨⟨_,_,_,_,hq⟩,_,he,_⟩ := h
  have ho : G.originCta a = G.ctaOf i := by simp [Exec.originCta,he]
  exact (ho.trans (H.events.own_cta hq)).trans hc

include M

private theorem grant_first (ht : Lead c t)
    (ha : Here f G t ⟨0,0,556⟩ 3 a ⟨rectangle c 0 128 512,.rmw .weak (.alloc k 16) none v⟩)
    (hi : ¬G.IsInit b) (hl : G.In b (.cell c row col)) (hne : a ≠ b) : G.Cause a b := by
  rcases H.cell hi hl with hs | ⟨u,p,i,h⟩
  · cases hs with
    | grant hu he =>
      cases ht.unique hu
      exact (hne (H.same_take ht (.inr (.inl rfl)) (ha.position H.events.upTo)
        (he.position H.events.upTo))).elim
    | free hu he =>
      cases ht.unique hu
      exact (ha.before H he entry_lt_drain).2
  obtain ⟨t',ht',_,hp⟩ := H.granted M h hl
  cases ht.unique ht'
  exact hp ha

private theorem free_last (ht : Lead c t)
    (ha : Here f G t (drain ℓ c 1110) 2 a ⟨rectangle c 0 128 512,.rmw .weak (.dealloc k 16) none v⟩)
    (hi : ¬G.IsInit b) (hl : G.In b (.cell c row col)) (hne : b ≠ a) : G.Cause b a := by
  rcases H.cell hi hl with hs | ⟨u,p,i,h⟩
  · cases hs with
    | grant hu he =>
      cases ht.unique hu
      exact (he.before H ha entry_lt_drain).2
    | free hu he =>
      cases ht.unique hu
      have hl' : G.In a (.cell c row col) := by rw [Exec.In,ha.fp,←he.fp]; exact hl
      exact (hne (H.same_free ht (he.position H.events.upTo) (ha.position H.events.upTo) ⟨_,hl,hl'⟩)).elim
  exact H.finished M h hl ht ha

theorem cell_order (hne : a ≠ b) (hw : G.Writes a) (hi : ¬G.IsInit a) (hi' : ¬G.IsInit b)
    (hl : G.In a (.cell c row col)) (hl' : G.In b (.cell c row col)) (hd : ¬G.SameUnit a b) :
    G.Cause a b ∨ G.Cause b a := by
  rcases H.cell hi hl with hs | ⟨_,_,_,h⟩
  · cases hs with
    | grant ht he => exact .inl (H.grant_first M ht he hi' hl' hne)
    | free ht he => exact .inr (H.free_last M ht he hi' hl' hne.symm)
  rcases H.cell hi' hl' with hs | ⟨_,_,_,h'⟩
  · cases hs with
    | grant ht he => exact .inr (H.grant_first M ht he hi hl hne.symm)
    | free ht he => exact .inl (H.free_last M ht he hi hl hne)
  exact h.order M h' hl hl' hw hne hd

theorem cell_fed : G.FedAt (.cell c row col) := by
  intro a w hr hi ho hl hw hwl
  rcases H.cell hi hl with h | ⟨t,p,i,h⟩
  · exact (Bool.false_ne_true (ho.symm.trans h.modifies.2.2)).elim
  obtain ⟨_,_,_,x,hx,hwr,hlx,hne,hb⟩ := h.cover M hl hr
  by_cases hinit : G.IsInit w
  · exact .inr (.inr ⟨x,hwr,hlx,H.admitted.wf.co_init _ _ hinit hwr ⟨_,hwl,hlx⟩
      (by rintro rfl; exact untied hx hinit),hne,hb⟩)
  rcases H.cell hinit hwl with hs | ⟨_,_,_,h'⟩
  · cases hs with
    | grant ht he =>
      have hab := H.grant_first M ht he (untied hx) hlx (he.ne_touch hx)
      exact .inr (.inr ⟨x,hwr,hlx,H.admitted.co_of_cause hw hwr ⟨_,hwl,hlx⟩ (he.ne_touch hx) hab,hne,hb⟩)
    | free ht he => exact .inr (.inl (H.finished M h hl ht he))
  exact .inl (h'.writes_num hw)

private theorem grant_reads (ht : Lead c t)
    (ha : Here f G t ⟨0,0,556⟩ 3 a ⟨rectangle c 0 128 512,.rmw .weak (.alloc k 16) none v⟩) :
    v = .unheld := by
  have hr : G.rv a = .unheld := by
    apply H.admitted.read_initial (ha.rd rfl) ha.ni (Exec.not_nc_writes (ha.wr rfl))
      ⟨.cell c 0 0,by simp [Exec.In,ha.fp,cell_rectangle]⟩ rfl
    · intro y l hi hl h
      rw [Exec.In,ha.fp,mem_rectangle] at h
      obtain ⟨_,_,_,_,rfl⟩ := h
      exact H.initial hi hl
    · intro y l _ hi hl h hne
      rw [Exec.In,ha.fp,mem_rectangle] at h
      obtain ⟨_,_,_,_,rfl⟩ := h
      exact H.grant_first M ht ha hi hl hne.symm
  obtain ⟨_,_,he⟩ := ha
  simpa [Exec.rv,Exec.acc?,he,Op.rv?] using hr

private theorem free_reads (ht : Lead c t)
    (ha : Here f G t (drain ℓ c 1110) 2 a ⟨rectangle c 0 128 512,.rmw .weak (.dealloc k 16) none v⟩) :
    ∃ n, v = .num n := by
  obtain ⟨_,x,_,_,_,hx,_⟩ := H.grant ht
    (prior_reached (H.trace.prior ht.warp).1 (ha.position H.events.upTo).reached entry_lt_drain)
  have hn := Exec.not_nc_writes (ha.wr rfl)
  have hr : ∃ n, G.rv a = .num n := by
    apply (H.admitted.wf.rv_wf a (ha.rd rfl)).number
    intro y l hrf
    obtain ⟨hw,_,hl,h⟩ := H.admitted.wf.rf_wf y l a hrf
    have hx' : G.In x l := by rw [Exec.In,hx.fp,←ha.fp]; exact h
    rw [Exec.In,ha.fp,mem_rectangle] at h
    obtain ⟨_,_,_,_,rfl⟩ := h
    by_cases hinit : G.IsInit y
    · obtain ⟨hne,hb⟩ := hx.before H ha entry_lt_drain
      exact (H.admitted.no_read_init hrf hn hinit (hx.wr rfl) hx' hx.ni hne hb).elim
    rcases H.cell hinit hl with hs | ⟨_,_,_,hy⟩
    · cases hs with
      | grant hu he =>
        obtain rfl := H.grant_reads M hu he
        obtain ⟨_,_,he⟩ := he
        simp [Exec.wv,Exec.acc?,he,Upd.eval,Val.obj]
      | free hu he =>
        cases ht.unique hu
        have hov : G.Overlap y a := ⟨_,hl,(H.admitted.wf.rf_wf _ _ _ hrf).2.2.2⟩
        cases H.same_free ht (he.position H.events.upTo) (ha.position H.events.upTo) hov
        exact (H.admitted.rf_self hrf ha.ni).elim
    obtain ⟨_,hnum⟩ := hy.writes_num hw
    rw [hnum]; rfl
  obtain ⟨_,_,he⟩ := ha
  simpa [Exec.rv,Exec.acc?,he,Op.rv?] using hr

theorem cell_owed (hw : G.Writes a) (hi : ¬G.IsInit a)
    (hl : G.In a (.cell c row col)) : (G.wv a).owed = false := by
  rcases H.cell hi hl with hs | ⟨_,_,_,h⟩
  · cases hs with
    | grant ht he =>
      obtain rfl := H.grant_reads M ht he
      obtain ⟨_,_,he⟩ := he
      simp [Exec.wv,Exec.acc?,he,Upd.eval,Val.owed]
    | free ht he =>
      obtain ⟨_,rfl⟩ := H.free_reads M ht he
      obtain ⟨_,_,he⟩ := he
      simp [Exec.wv,Exec.acc?,he,Upd.eval,Val.owed]
  obtain ⟨_,hnum⟩ := h.writes_num hw
  rw [hnum]
  rfl

theorem cell_defined (hf : G.Fed) (hi : ¬G.IsInit a)
    (hl : G.In a (.cell c row col)) : ∀ x ∈ G.acc? a, x.2.defined := by
  rcases H.cell hi hl with hs | ⟨_,_,_,h⟩
  · cases hs with
    | grant ht he =>
      obtain rfl := H.grant_reads M ht he
      obtain ⟨_,_,he⟩ := he
      simp [Exec.acc?,he,Op.defined,Upd.eval]
    | free ht he =>
      obtain ⟨_,rfl⟩ := H.free_reads M ht he
      obtain ⟨_,_,he⟩ := he
      simp [Exec.acc?,he,Op.defined,Upd.eval]
  have read {i fp o y} (he : G.ev a = .unit i ⟨fp,.read .weak (.feed o) y⟩) :
      ∀ x ∈ G.acc? a, x.2.defined := by
    obtain ⟨n,hv⟩ := hf.value H.admitted (r := a)
      (by simp [Exec.Reads,Exec.acc?,he,Op.reads])
      (by simp [Exec.obj,Exec.acc?,he,Op.obj]) (by simp [Exec.IsNc,he])
    simp [Exec.rv,Exec.acc?,he,Op.rv?] at hv
    rw [hv] at he
    cases o with
    | map b ok => exact (Touch.not_map h b ok (by simp [Exec.operand?,Exec.acc?,he,Op.operand?])).elim
    | _ => simp [Exec.acc?,he,Op.defined,Val.obj]
  obtain ⟨_,he,hin⟩ := h.2
  rcases hin with ⟨_,_,⟨_,_,_,_,rfl⟩ | ⟨_,rfl⟩⟩ | ⟨_,_,_,_,hin⟩
  · exact read he
  · simp [Exec.acc?,he,Op.defined]
  · split at hin <;> obtain ⟨_,rfl⟩ := hin
    · simp [Exec.acc?,he,Op.defined]
    · exact read he

theorem cell_reuse (hco : G.co a b)
    (hl : G.In a (.cell c row col)) (hl' : G.In b (.cell c row col))
    (ho : (G.wv a).obj) (hw : G.WriteOnly b) : ∃ x, G.co a x ∧ G.co x b := by
  obtain ⟨ha,_,hov⟩ := H.admitted.wf.co_wf _ _ hco
  have hne : a ≠ b := by rintro rfl; exact H.admitted.wf.co_irrefl _ hco
  have hi' : ¬G.IsInit b := fun hi => H.admitted.co_cycle hco
    (H.admitted.wf.co_init b a hi ha ⟨_,hl',hl⟩ hne.symm)
  rcases H.cell hi' hl' with h | ⟨u,p,i,h⟩
  · exact (hw.2 h.modifies.2.1).elim
  by_cases hi : G.IsInit a
  · obtain ⟨t,ht,hp,hb⟩ := H.granted M h hl'
    obtain ⟨_,x,_,_,_,hx,_⟩ := H.grant ht hp
    have hx' := rect_in hx hl' h
    exact ⟨x,H.admitted.wf.co_init _ _ hi (hx.wr rfl) ⟨_,hl,hx'⟩
      (by rintro rfl; exact hx.ni hi),H.admitted.co_of_cause (hx.wr rfl) hw.1 ⟨_,hx',hl'⟩
        (hx.ne_touch h) (hb hx)⟩
  rcases H.cell hi hl with hs | ⟨_,_,_,h'⟩
  · cases hs with
    | grant ht he =>
      obtain rfl := H.grant_reads M ht he
      obtain ⟨_,_,he⟩ := he
      simp [Exec.wv,Exec.acc?,he,Upd.eval,Val.obj] at ho
    | free ht he =>
      have hb := H.finished M h hl' ht he
      exact (H.admitted.co_cycle hco
        (H.admitted.co_of_cause hw.1 ha ⟨_,hl',hl⟩ hne.symm hb)).elim
  obtain ⟨_,hn⟩ := h'.writes_num ha
  simp [hn,Val.obj] at ho

end Context
end Lachesis.FA4.Allocator
