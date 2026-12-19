import Proofs.FA4.Allocator.Room
import Proofs.Kit.Allocator.History

/-! # The full grant starts at address zero

The allocator word is updated only by thread 384. Its first request
reads the initial allocator state. The range bound in `TmemState.fits`
then forces a zero base for every 16-unit grant.
-/

namespace Lachesis.FA4.Allocator

open Lachesis.Front
open Protocol (At)
attribute [local irreducible] rectangle

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {d : KDecoded} {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t u : Thread ℓ} {c k k' b : Nat} {p p' : Point} {a a' : E} {l : Loc}
  {x x' : Access Loc Empty .thread} {v : Val}

structure Context (d : KDecoded) (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) : Prop where
  trace : Trace d f
  scope : Scope f G
  block : ℓ.nthreads = 512
  events : (ℓ.prog d).Executes runs G
  admitted : G.Admitted
  labels : Protocol.Trace d f
  flow : Protocol.Flow f G

theorem Here.ni (h : Here f G t p k a x) : ¬G.IsInit a := by
  obtain ⟨_,_,he⟩ := h
  exact Exec.not_init_own he

theorem Here.plain (h : Here f G t p k a x) : G.tcgen05 a = false ∧ G.proxy a = .generic := by
  obtain ⟨_,_,he⟩ := h
  exact ⟨by simp [Exec.tcgen05,he],Exec.proxy_own he⟩

theorem Here.rd (h : Here f G t p k a x) (hr : x.op.reads) : G.Reads a := by
  obtain ⟨_,_,he⟩ := h
  simpa [Exec.Reads,Exec.acc?,he] using hr

theorem Here.wr (h : Here f G t p k a x) (hw : x.op.writes) : G.Writes a := by
  obtain ⟨_,_,he⟩ := h
  simpa [Exec.Writes,Exec.acc?,he] using hw

theorem Here.before (h : Here f G t p k a x) (H : Context d f G) (h' : Here f G t p' k' a' x')
    (hp : p < p') : a ≠ a' ∧ G.Cause a a' := by
  have ho := (h.position H.events.upTo).po H.events.upTo (h'.position H.events.upTo) hp
  have hb := (Exec.CausalPo.ordinary ho h.plain.1 h'.plain.1).base
  exact ⟨H.admitted.base_ne hb,H.admitted.base_cause hb h.plain.2 h'.plain.2⟩

namespace Context

variable (H : Context d f G)

include H

theorem full : ℓ.nthreads % 32 = 0 := by rw [H.block]

theorem initial (hi : G.IsInit a) (hl : G.In a l) : G.wv a = (ℓ.prog d).init l := by
  obtain ⟨l',v,he⟩ := hi
  obtain rfl : l = l' := by simpa [Exec.In,Exec.fp,he] using hl
  simp [Exec.wv,he,H.events.initial_value he]

theorem leader (hc : t.1.val = c) : ∃ u : Thread ℓ, Lead c u :=
  ⟨(t.1,⟨384,by rw [H.block]; decide⟩),hc,rfl⟩

theorem update (hi : ¬G.IsInit a) (hl : G.In a (.alloc c)) : Update f G c a :=
  H.trace.update H.full H.events.upTo H.scope hi hl

theorem same_take (ht : Lead c t) (hk : k = 2 ∨ k = 3 ∨ k = 4)
    (ha : At f G t ⟨0,0,556⟩ k a) (ha' : At f G t ⟨0,0,556⟩ k a') : a = a' := by
  obtain ⟨i,hi,hp⟩ := ha.reached
  have hr := List.getElem?_eq_getElem hi
  obtain ⟨_,_,s,_,mt,v,z,u,w,w',_,he⟩ := H.trace.grants hr (by rw [hp])
  have hlead := ProgressPoints.performs (d := d) H.full ht.2
  have h1 : ∃ y, (runs t)[i].own[k]? = some [y] := by
    rw [he]
    rcases hk with rfl | rfl | rfl <;> simp [syncEvs,grantStages,hlead]
  obtain ⟨y,hy⟩ := h1
  exact ha.same_event ha' H.events.upTo hr hp hy

theorem first (ht : Lead c t) (hv : Val.fits v b 16)
    (ha : Here f G t ⟨0,0,556⟩ 2 a ⟨[.alloc c],.rmw .weak (.alloc b 16) (some (.wait (.room 16))) v⟩) :
    v = .tmem TmemState.init ∧ b = 0 := by
  have hloc : ∀ l, G.In a l ↔ l = .alloc c := by simp [Exec.In,ha.fp]
  have hr : G.rv a = .tmem TmemState.init := by
    refine H.admitted.read_initial (ha.rd rfl) ha.ni (Exec.not_nc_writes (ha.wr rfl))
      ⟨_,(hloc _).mpr rfl⟩ rfl ?_ ?_
    · intro y l hi hy hl
      rw [(hloc _).mp hl] at hy
      exact H.initial hi hy
    · intro y l _ hi hy hl hne
      rw [(hloc _).mp hl] at hy
      cases H.update hi hy with
      | take ht' _ he =>
        cases ht.unique ht'
        exact (hne (H.same_take ht (.inl rfl) (he.position H.events.upTo) (ha.position H.events.upTo))).elim
      | give ht' he | free ht' _ he =>
        cases ht.unique ht'
        exact (ha.before H he entry_lt_drain).2
  obtain ⟨_,_,he⟩ := ha
  have hv' : v = .tmem TmemState.init := by simpa [Exec.rv,Exec.acc?,he,Op.rv?] using hr
  refine ⟨hv',?_⟩
  rw [hv'] at hv
  simp only [Val.fits,TmemState.fits,allocUnits,tmemCols,unitCols,Bool.and_eq_true,decide_eq_true_eq] at hv
  have := hv.1.2
  omega

/-- The three accesses issued by the performing lane of the grant. -/
theorem grant (ht : Lead c t) (hp : f.reached t ⟨0,0,556⟩) :
    ∃ a e w v,
      Here f G t ⟨0,0,556⟩ 2 a ⟨[.alloc c],.rmw .weak (.alloc 0 16) (some (.wait (.room 16))) (.tmem TmemState.init)⟩ ∧
      Here f G t ⟨0,0,556⟩ 3 e ⟨rectangle c 0 128 512,.rmw .weak (.alloc 0 16) none v⟩ ∧
      Here f G t ⟨0,0,556⟩ 4 w ⟨slot c,.write .weak 0⟩ := by
  obtain ⟨i,hi,hp⟩ := hp
  have hr := List.getElem?_eq_getElem hi
  obtain ⟨hwarp,_,s,_,mt,v,b,u,w,w',hf,he⟩ := H.trace.grants hr (by rw [hp])
  have hlead := ProgressPoints.performs (d := d) H.full ht.2
  obtain ⟨a,ha⟩ := H.events.own_of (k := 2) (j := 0) (x := .acc ⟨[.alloc c],
      .rmw .weak (.alloc b 16) (some (.wait (.room 16))) v⟩)
    hr (by rw [he,← ht.1]; simp [syncEvs,grantStages,hlead])
  obtain ⟨rfl,rfl⟩ := H.first ht (hf hlead) ⟨_,hp,ha⟩
  obtain ⟨e,he'⟩ := H.events.own_of (k := 3) (j := 0) (x := .acc ⟨rectangle c 0 128 512,
      .rmw .weak (.alloc 0 16) none u⟩)
    hr (by rw [he,← ht.1]; simp [syncEvs,grantStages,hlead])
  obtain ⟨w,hw⟩ := H.events.own_of (k := 4) (j := 0) (x := .acc ⟨slot c,.write .weak 0⟩)
    hr (by rw [he,← ht.1]; simp [syncEvs,grantStages,hlead])
  exact ⟨a,e,w,u,⟨_,hp,ha⟩,⟨_,hp,he'⟩,⟨_,hp,hw⟩⟩

end Context
end Lachesis.FA4.Allocator
