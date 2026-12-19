import Proofs.Router.Ownership
import Proofs.Router.Publish

/-!
# Safety of every execution with router traces

The shared and local reads have a causally earlier store to the same
word. The host and parameter reads have initial data and no writers.
At every ordinary byte there is at most one non-initial write. This
settles both the race check and the source obligation of the execution
checker. The two kinds of synchronization word use their own proofs.
-/

namespace Lachesis.Router

open Front

variable {ℓ : KLaunch} {d : KDecoded} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {e : E} {l : Loc} {fp : List Loc} {i j n : Nat} {v : Val}

theorem Payload.nonempty (he : (ℓ.prog d).Executes runs G)
    (ht : ∀ t, ∃ k, Trace t (wire (ℓ := ℓ) runs t.1 (t.2.val/32)) (runs t) (runs t).length k)
    (h : Payload runs G e) : G.fp e ≠ [] := by
  rcases h with ⟨_,_,_,_,hx,hi⟩ | ⟨t,_,_,_,hx,hr⟩
  · simpa [Exec.fp,hx,Ev.fp] using hi.nonempty
  · obtain ⟨_,_,_,hs⟩ := (ht t).choose_spec.store (he.upTo.own_lt hx) hr
    simpa [Exec.fp,hx,Ev.fp] using hs.nonempty

/-- Ordinary locations are grid bytes or bytes owned by the accessing CTA. -/
theorem Payload.place (he : (ℓ.prog d).Executes runs G)
    (ht : ∀ t, ∃ k, Trace t (wire (ℓ := ℓ) runs t.1 (t.2.val/32)) (runs t) (runs t).length k)
    (h : Payload runs G e) (hl : G.In e l) :
    l.ByteAt none ∨ ∃ c p, l.ByteAt (some (c,p)) ∧ G.originCta e = c := by
  rcases h with ⟨t,i,fp,v,hx,hi⟩ | ⟨t,i,fp,v,hx,hr⟩
  · have hl : l ∈ fp := by simpa [Exec.In,Exec.fp,Ev.fp,hx] using hl
    have home : G.originCta e = t.1.val := by rw [Exec.originCta,hx]; exact he.own_cta hx
    cases hi with
    | param _ h => obtain ⟨_,_,rfl⟩ := h _ hl; exact .inl rfl
    | host _ _ h => obtain ⟨_,_,rfl⟩ := h.heap hl; exact .inl rfl
    | shared => obtain ⟨_,_,rfl⟩ := sharedWord_byte hl; exact .inr ⟨_,none,rfl,home⟩
    | «local» => obtain ⟨_,rfl⟩ := localWord_byte hl; exact .inr ⟨_,some t.2,rfl,home⟩
  · have hl : l ∈ fp := by simpa [Exec.In,Exec.fp,Ev.fp,hx] using hl
    have home : G.originCta e = t.1.val := by rw [Exec.originCta,hx]; exact he.own_cta hx
    obtain ⟨_,_,_,hs⟩ := (ht t).choose_spec.store (he.upTo.own_lt hx) hr
    cases hs with
    | output _ h => obtain ⟨_,_,rfl⟩ := h.heap hl; exact .inl rfl
    | shared => obtain ⟨_,_,rfl⟩ := sharedWord_byte hl; exact .inr ⟨_,none,rfl,home⟩
    | «local» => obtain ⟨_,rfl⟩ := localWord_byte hl; exact .inr ⟨_,some t.2,rfl,home⟩

private theorem grid_store (he : (ℓ.prog d).Executes runs G)
    (ht : ∀ t, ∃ k, Trace t (wire (ℓ := ℓ) runs t.1 (t.2.val/32)) (runs t) (runs t).length k)
    (h : Payload runs G e) (hw : G.Writes e) (hl : G.In e l) (hb : l.ByteAt none) :
    ∃ x o s fp, x.input = false ∧ InBuffer ℓ x o s fp ∧ l ∈ fp := by
  obtain ⟨t,i,fp,n,hx,hr⟩ := h.store hw
  have hl : l ∈ fp := by simpa [Exec.In,Exec.fp,Ev.fp,hx] using hl
  obtain ⟨_,_,_,hs⟩ := (ht t).choose_spec.store (he.upTo.own_lt hx) hr
  cases hs with
  | output ho hp => exact ⟨_,_,_,_,ho.not_input,hp,hl⟩
  | shared => obtain ⟨_,_,rfl⟩ := sharedWord_byte hl; cases hb
  | «local» => obtain ⟨_,rfl⟩ := localWord_byte hl; cases hb

/-- A grid-wide byte written after initialization is a byte of an output
array the launch provides. -/
theorem written_output (hd : decodeKernelText text = .ok d)
    (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G)
    (ht : ∀ t, ∃ k, Trace t (wire (ℓ := ℓ) runs t.1 (t.2.val/32)) (runs t) (runs t).length k)
    (hw : G.Writes e) (hi : ¬G.IsInit e) (hl : G.In e l) (hb : l.ByteAt none) :
    ∃ x, x.input = false ∧ ptr ℓ x ≠ 0 ∧ ∃ j < bytes ℓ x, ℓ.allocLoc 1 (ptr ℓ x + j) = some l := by
  have hp := payload_at (checked_barrier hd) hr he ht hb hi (.inr hw) hl
  obtain ⟨x,o,s,fp,hx,hin,hfp⟩ := grid_store he ht hp hw hl hb
  obtain ⟨j,hj,hloc⟩ := hin.atByte l hfp
  have hbound := hin.bound
  exact ⟨x,hx,hin.present,o+j,by omega,by rw [← Nat.add_assoc]; exact hloc⟩

private theorem prior {x : E} {u : Fin ℓ.nctas × Fin ℓ.nthreads}
    (hx : G.ev x = .own u (u,j) 0 (.acc ⟨fp,.write .weak n⟩))
    (hy : G.ev e = .own t (t,i) 0 (.acc ⟨fp,.read .weak .ret v⟩))
    (hl : l ∈ fp) (hc : G.Cause x e) :
    ∃ a, G.Writes a ∧ ¬G.IsInit a ∧ G.In a l ∧ a ≠ e ∧ G.Cause a e := by
  exact ⟨x,by simp [Exec.Writes,Exec.acc?,hx,Op.writes],Exec.not_init_own hx,
    by simpa [Exec.In,Exec.fp,Ev.fp,hx] using hl,(by rintro rfl; rw [hx] at hy; cases hy),hc⟩

/-- A read byte either has an initial value and no router writer, or has
a router writer ordered before the load. -/
theorem Payload.source (hd : decodeKernelText text = .ok d) (hc : Launch ℓ d)
    (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted)
    (ht : ∀ t, ∃ k, Trace t (wire (ℓ := ℓ) runs t.1 (t.2.val/32)) (runs t) (runs t).length k)
    (h : Payload runs G e) (hread : G.Reads e) (hl : G.In e l) :
    (ℓ.init d l ≠ .leftover ∧ ∀ a, Payload runs G a → G.Writes a → G.In a l → False) ∨
    ∃ a, G.Writes a ∧ ¬G.IsInit a ∧ G.In a l ∧ a ≠ e ∧ G.Cause a e := by
  obtain ⟨t,i,fp,v,hy,hin⟩ := h.load hread
  have hl : l ∈ fp := by simpa [Exec.In,Exec.fp,Ev.fp,hy] using hl
  cases hin with
  | param _ hp =>
    obtain ⟨b,_,rfl⟩ := hp _ hl
    have hp : parameter ∈ d.params := by rw [(Decoded.of hd).2.2.2.2.1.1]; simp
    refine .inl ⟨ℓ.init_param hp b,?_⟩
    intro a h hw hl
    obtain ⟨_,_,_,_,-,hg,hg'⟩ := grid_store he ht h hw hl rfl
    obtain ⟨_,_,heq⟩ := hg.heap hg'
    cases heq
  | host hx _ hp =>
    obtain ⟨_,hj,hj'⟩ := hp.atByte _ hl
    have hb := hp.bound
    refine .inl ⟨(hc.written _ hx hp.present).init hc.admits (by omega) hj',?_⟩
    intro a h hw hla
    obtain ⟨_,_,_,_,hn,hg,hg'⟩ := grid_store he ht h hw hla (by
      obtain ⟨_,_,rfl⟩ := hp.heap hl
      rfl)
    obtain rfl := (hg.same hc hp hn hg' hl).1
    rw [hx] at hn
    cases hn
  | shared hp hw =>
    obtain ⟨x,_,_,_,-,hx,hcause⟩ := shared_source hd hc hr he ha ht hp hw hy
    exact .inr (prior hx hy hl hcause)
  | «local» _ hw =>
    obtain ⟨x,_,hx,hcause⟩ := local_source he hw hy
    exact .inr (prior hx hy hl hcause)

private theorem protect_byte (hd : decodeKernelText text = .ok d) (hc : Launch ℓ d)
    (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted)
    (ht : ∀ t, ∃ k, Trace t (wire (ℓ := ℓ) runs t.1 (t.2.val/32)) (runs t) (runs t).length k)
    (hn : ∀ e, ¬G.IsNc e) {p} (hb : l.ByteAt p) :
    G.Protected l ((ℓ.prog d).Complete runs) := by
  have payload {a : E} (hi : ¬G.IsInit a) (hm : G.IsMemOp a) (hl : G.In a l) :=
    payload_at (checked_barrier hd) hr he ht hb hi hm hl
  have initial {w : E} (hi : G.IsInit w) (hl : G.In w l) : G.wv w = ℓ.init d l := by
    obtain ⟨z,v,hz⟩ := hi
    obtain rfl : l = z := by simpa [Exec.In,Exec.fp,hz] using hl
    rw [Exec.wv,hz,he.initial_value hz]
    rfl
  have ho := KLaunch.init_byte_obj ℓ d hb
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro a b hne hw hm hi hi' hl hl' _
    have h := payload hi (.inr hw) hl
    have h' := payload hi' hm hl'
    rcases hm with hrb | hwb
    · rcases h'.source hd hc hr he ha ht hrb hl' with ⟨-,hn⟩ | ⟨x,hx,hix,hxl,-,hca⟩
      · exact (hn a h hw hl).elim
      obtain rfl := h.unique hc he ht (payload hix (.inr hx) hxl) hw hx hl hxl
      exact .inr (.inl hca)
    · exact (hne (h.unique hc he ht h' hw hwb hl hl')).elim
  · intro r w hread hi _ hl hw hwl
    by_cases hw0 : G.IsInit w
    · rcases (payload hi (.inl hread) hl).source hd hc hr he ha ht hread hl with
        ⟨hn,-⟩ | ⟨x,hx,hix,hxl,hne,hca⟩
      · left
        rw [initial hw0 hwl]
        cases hval : ℓ.init d l <;> simp [hval,Val.obj] at hn ho ⊢
      exact .inr (.inr ⟨x,hx,hxl,ha.wf.co_init _ _ hw0 hx ⟨l,hwl,hxl⟩
        (by rintro rfl; exact hix hw0),hne,hca⟩)
    exact .inl ((payload hw0 (.inr hw) hwl).num hw)
  · intro hf a hi hm hl op hop
    obtain ⟨hobj,-,hdef⟩ := (payload hi hm hl).data
    exact hdef _ hop (fun hr => hf.value ha hr hobj (hn a))
  · intro a b hco _ hobj _ _ hl _
    by_cases hi : G.IsInit a
    · rw [initial hi hl,ho] at hobj
      cases hobj
    have hw := (ha.wf.co_wf _ _ hco).1
    obtain ⟨_,hv⟩ := (payload hi (.inr hw) hl).num hw
    rw [hv] at hobj
    cases hobj
  · intro _ _ hi hm hl hs
    exact ((payload hi hm hl).data.2.1 hs).elim
  · intro _ a remote
    have hi := remote.not_init
    obtain ⟨hm,hl,hsp,hne⟩ := remote
    rcases (payload hi hm hl).place he ht hl with hg | ⟨c,p,hc',hct⟩
    · rw [he.space] at hsp
      change d.V.spaceOf l = .shared ∨ d.V.spaceOf l = .tmem at hsp
      rcases d.V.spaceOf_gridByte hg with h | h <;> simp [h] at hsp
    · obtain ⟨_,_,_,_,_,_,_,_,hhome,-⟩ := he
      apply False.elim ∘ hne
      rw [hhome,hct]
      cases l <;> simp [Loc.ByteAt] at hc'
      cases hc'
      rfl
  · intro _ _ a hw hi hl _
    obtain ⟨_,hv⟩ := (payload hi (.inr hw) hl).num hw
    rw [hv]
    rfl

/-- The per-lane traces suffice for race freedom, valid and initialized
accesses and the absence of outstanding resource or lifetime faults. -/
theorem trace_safe (hd : decodeKernelText text = .ok d) (hc : Launch ℓ d)
    (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted)
    (ht : ∀ t, ∃ k, Trace t (wire (ℓ := ℓ) runs t.1 (t.2.val/32)) (runs t) (runs t).length k) :
    ¬G.Wrong ∧ ((ℓ.prog d).Complete runs → ¬G.Faulty) := by
  have hb := checked_barrier hd
  have hn (a : E) : ¬G.IsNc a := by
    rintro ⟨_,_,_,_,_,hx⟩
    exact (classify hb hr he ht (Exec.not_init_own hx)).1 ⟨_,_,_,_,_,hx⟩
  have hm (a : E) : ¬G.mbUpdate a := by
    by_cases hi : G.IsInit a
    · obtain ⟨_,_,hev⟩ := hi
      simp [Exec.mbUpdate,Exec.upd?,Exec.acc?,hev]
    exact (classify hb hr he ht hi).2.1
  have hnc : ∀ t, ((ℓ.prog d).env t).NoCancel := by
    intro t g a mb cm h
    obtain ⟨-,-,-,-,-,-,-,-,-,-,hn⟩ := Decoded.of hd
    exact Bool.false_ne_true (List.all_eq_true.1 hn (g,.tryCancel a mb cm) h)
  have cells {e l} (hi : ¬G.IsInit e) (hm : G.IsMemOp e) (hl : G.In e l) :
      G.Protected l ((ℓ.prog d).Complete runs) := by
    rcases (classify hb hr he ht hi).2.2 hm with hp | ⟨c,w,m,h⟩ | ⟨c,h⟩
    · rcases hp.place he ht hl with hb | ⟨_,_,hb,-⟩ <;>
        exact protect_byte hd hc hr he ha ht hn hb
    · simp [Exec.In,h] at hl
      subst l
      exact Warp.protect_meet (barrier_unpaired hb) hr he ha c w m
    · simp [Exec.In,h] at hl
      subst l
      exact protect_bar hb hc.block hr he ha c
  have checked := he.checked ha (ℓ.initial_clear d) hn (he.noCancelIn hnc hr.1)
    (fun _ e hi hm hfp => by
      rcases (classify hb hr he ht hi).2.2 hm with hp | ⟨_,_,_,h⟩ | ⟨_,h⟩
      · exact (hp.nonempty he ht hfp).elim
      all_goals simp [h] at hfp) cells
  obtain ⟨hR,hF,hI,hC⟩ := checked
  have ok : ¬G.Wrong := by
    rintro (h | ⟨r,hobj,w,l,hrf,hleft⟩ | ⟨a,hmb,-⟩ | h | ⟨a,_,h,-⟩ | h)
    · exact hR h
    · obtain ⟨_,hv⟩ := hF.source ha hobj (hn r) hrf
      rw [hv] at hleft
      cases hleft
    · exact hm a hmb
    · exact hI h
    · exact hn a h
    · exact he.noRetryCancel hnc hr.1 h
  exact ⟨ok,fun hdone h => h.elim ok (fun h => h.elim (hC hdone).1 (hC hdone).2)⟩

#print axioms Payload.source
#print axioms trace_safe

end Lachesis.Router
