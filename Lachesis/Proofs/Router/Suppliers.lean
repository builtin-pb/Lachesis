import Proofs.Router.Live

/-!
# The offers read by a router collective

A warp rendezvous that returned in an admitted execution has a supplier
at every lane. For a stall this is also true in the admitted restriction,
where only events already done count. Each such supplier issued a
rendezvous arrival, so its prefix up to the supplying instruction is live.
-/

namespace Lachesis.Router

open Front

variable {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {D : E → Prop} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {i k j c w m : Nat} {o : Offer} {ins : Offers} {P : Fin 32 → Offer → Prop}

open Classical in
/-- The offers of meeting `m` in warp `w` of CTA `c`, empty when absent.
`Prog.Met` makes the choice of a record immaterial. -/
noncomputable def wire (runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc))
    (c w m : Nat) : Offers :=
  if h : ∃ ins t i k j o, ownAt runs t i k j = some (.meet (.meet c w m) o ins)
  then h.choose else fun _ => none

theorem wire_eq (hm : (ℓ.prog d).Met runs)
    (ho : ownAt runs t i k j = some (.meet (.meet c w m) o ins)) :
    ins = wire (ℓ := ℓ) runs c w m := by
  unfold wire
  split
  · rename_i h
    obtain ⟨t',i',k',j',o',ho'⟩ := h.choose_spec
    exact Warp.met_eq hm (Warp.meetIn_of_ownAt ho) (Warp.meetIn_of_ownAt ho')
  · rename_i h
    exact (h ⟨_,_,_,_,_,_,ho⟩).elim

theorem wire_own (hm : (ℓ.prog d).Met runs)
    (ho : ownAt runs t i k j = some (.meet (.meet c w m) o ins)) :
    wire (ℓ := ℓ) runs c w m (((ℓ.prog d).env t).lane) = some o := by
  rw [← wire_eq hm ho]
  exact (hm _ _ _ _ _ _ _ ho _ _).2 ⟨t,i,k,j,ins,ho,rfl⟩

/-- Even in an incomplete instance each present operand is supplied by a lane. -/
theorem suppliers (hm : (ℓ.prog d).Met runs)
    (ho : ownAt runs t i k j = some (.meet (.meet c w m) o ins))
    (hP : ∀ u i k j o ins, ownAt runs u i k j = some (.meet (.meet c w m) o ins) →
      P ((ℓ.prog d).env u).lane o) :
    ∀ q a, ins q = some a → P q a := by
  intro q a ha
  obtain ⟨u,i',k',j',ins',hu,rfl⟩ := (hm _ _ _ _ _ _ _ ho _ _).1 ha
  exact hP u i' k' j' a ins' hu

theorem suppliers_full (hw : ℓ.nthreads % 32 = 0)
    (hL : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t)) (hm : (ℓ.prog d).Met runs)
    (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted)
    (ho : ownAt runs t i k j = some (.meet (.meet c w m) o ins)) {b k' sm v}
    (hb : G.ev b = .own t (t,i) k' (.acc ⟨[.meet c w m],.read sm (.wait (.reached 32)) v⟩))
    (hP : ∀ u i k j o ins, ownAt runs u i k j = some (.meet (.meet c w m) o ins) →
      P ((ℓ.prog d).env u).lane o) :
    ∀ q, ∃ a, ins q = some a ∧ P q a := by
  intro q
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.1 (Warp.instance_full hw hL hm he.upTo (Warp.covered he) ha ho hb q)
  exact ⟨a,ha,suppliers hm ho hP q a ha⟩

/-- A rendezvous that has returned by the time of a stall has, in every
lane, a supplier that reached the rendezvous through a live prefix. -/
theorem suppliers_live (hw : ℓ.nthreads % 32 = 0)
    (hL : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t)) (hm : (ℓ.prog d).Met runs)
    (he : (ℓ.prog d).Executes runs G) (hh : G.HangAt D)
    (ho : ownAt runs t i k j = some (.meet (.meet c w m) o ins)) {b k' sm v}
    (hb : G.ev b = .own t (t,i) k' (.acc ⟨[.meet c w m],.read sm (.wait (.reached 32)) v⟩))
    (hDb : D b)
    (hP : ∀ u i k j o ins, Live G D u i →
      ownAt runs u i k j = some (.meet (.meet c w m) o ins) → P ((ℓ.prog d).env u).lane o) :
    ∀ q, ∃ a, ins q = some a ∧ P q a := by
  classical
  intro q
  obtain ⟨H,hp,ha,-⟩ := hh.2.2.2.2.2
  have hb' : H.ev ⟨b,hDb⟩ = .own t (t,i) k' (.acc ⟨[.meet c w m],.read sm (.wait (.reached 32)) v⟩) :=
    hp.own hb
  obtain ⟨_,_,_,u,hl,a,⟨l,k'',_,_,hev,j',o',ins',h'⟩,_⟩ :=
    Warp.lane_joined hw hL (he.performs (he.before hh) hp) (Warp.covered_restrict he (he.before hh) hp) ha hb' q
  have live := Live.before_arrival he hh a.2 (hp.own_iff.1 hev)
  exact ⟨o',(hm _ _ _ _ _ _ _ ho _ _).2 ⟨u,l,k'',j',ins',h',hl⟩,
    hl ▸ hP u l k'' j' o' ins' live h'⟩

/-- The router issues no cancellation. The alternative to exit in the
definition of `Prog.Hangs` is therefore impossible for every lane. -/
theorem hang_exit (hc : barrierCheck d) (he : (ℓ.prog d).Executes runs G)
    (hr : ∀ t, ∃ s, Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s)
    (done : ∀ e, G.thOf e = some t → D e)
    {s : TState Reg}
    (halt : (∀ e, G.thOf e = some t → D e) → Exited ((ℓ.prog d).env t) s ∨
      ∃ e t' q r, D e ∧ G.ev e = .own t' q 0 (.issue (.tryCancel r)) ∧
        (ℓ.prog d).answer r = some (some ((ℓ.prog d).clu ((ℓ.prog d).cta t)))) :
    Exited ((ℓ.prog d).env t) s := by
  refine he.exited ?_ hr (halt done)
  intro u g a mb cm h
  change (g,Instr.tryCancel a mb cm) ∈ d.body at h
  obtain ⟨p,hp⟩ := List.mem_iff_getElem?.1 h
  simp only [barrierCheck,Bool.and_eq_true,List.all_eq_true] at hc
  have hi := (hc.2 ((g,.tryCancel a mb cm),p) (List.mk_mem_zipIdx_iff_getElem?.2 hp)).1
  split at hi <;> cases g <;> cases hi

#print axioms wire_eq
#print axioms wire_own
#print axioms suppliers
#print axioms suppliers_full
#print axioms suppliers_live
#print axioms hang_exit

end Lachesis.Router
