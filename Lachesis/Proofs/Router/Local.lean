import Proofs.Router.Decode
import Proofs.Kit.Allocator.History
import Proofs.Kit.Kit

/-!
# Reading a saved expert ID

A local byte's name includes the CTA and thread indices. The router
starts no asynchronous units. A write overlapping the load therefore
belongs to the same thread, whose program order determines the last
write. This also applies to the admitted restriction in a hang.
-/

namespace Lachesis.Router

open Front

private theorem var_owner {V : Vars} {c t c' t' a n b : Nat} {sp : Space}
    (h : V.locate c t sp a n = some (.byte depot.name (some (c',some t')) b)) :
    sp = .local ∧ c' = c ∧ t' = t := by
  unfold Vars.locate at h
  obtain ⟨v,hv,h⟩ := List.exists_of_findSome?_eq_some h
  have he := beq_iff_eq.mp (List.mem_filter.mp hv).2
  split at h
  · cases hs : v.space <;> simp [hs] at h
    exact ⟨he.symm.trans hs,h.2.1.1.symm,h.2.1.2.symm⟩
  · contradiction

variable {ℓ : KLaunch} {d : KDecoded} {t u : Fin ℓ.nctas × Fin ℓ.nthreads}

private theorem locate_owner {a n b : Nat} {w : Win}
    (h : ((ℓ.prog d).env t).locate w a n =
      some (.byte depot.name (some (u.1,some u.2)) b)) : u = t := by
  change ℓ.locate d t.1 t.2 w a n = _ at h
  have hv : (d.vars ℓ.dyn).locateIn (ℓ.clusters d) t.1 t.2 w a n =
      some (.byte depot.name (some (u.1,some u.2)) b) → u = t := by
    intro hv
    by_cases hg : w = .generic
    · subst hg
      rw [Vars.locateIn_generic] at hv
      split_ifs at hv <;> obtain ⟨hsp,hc,ht⟩ := var_owner hv <;>
        first | contradiction | exact Prod.ext (Fin.ext hc) (Fin.ext ht)
    unfold Vars.locateIn at hv
    split at hv <;> (try split_ifs at hv) <;> first
      | exact absurd rfl hg
      | cases hv
      | (obtain ⟨hsp,hc,ht⟩ := var_owner hv
         first | contradiction | exact Prod.ext (Fin.ext hc) (Fin.ext ht))
  simp only [KLaunch.locate] at h
  split at h
  all_goals first
    | exact hv h
    | (split at h
       · cases h
         exact hv ‹_›
       · obtain ⟨_,_,_,_,he⟩ := KLaunch.allocLoc_heap h
         contradiction)

/-- The decoded entry uses ordinary loads and stores, register operations,
control flow, warp rendezvous and a CTA barrier. -/
private def direct : Instr Reg → Bool
  | .ld .. | .st .. | .alu .. | .havoc .. | .approx .. | .unpack ..
  | .bra .. | .bar .. | .shfl .. | .redux .. | .elect .. | .exit => true
  | _ => false

private theorem direct_code :
    (decodeKernelText text).toOption.any (fun d => d.body.all (direct ·.2)) = true := by
  native_decide

set_option maxRecDepth 4096 in
private theorem record_owner (hd : decodeKernelText text = .ok d)
    {r : StepOut Loc} {s z : TState Reg} (hv : Valid ((ℓ.prog d).env t) s r z) :
    r.unit = [] ∧ ∀ st ∈ r.own, ∀ e ∈ st, ∀ (u : Fin ℓ.nctas × Fin ℓ.nthreads) b,
      Loc.byte depot.name (some (u.1,some u.2)) b ∈ e.fp → u = t := by
  have hc := direct_code
  rw [hd] at hc
  change d.body.all (direct ·.2) = true at hc
  unfold Valid at hv
  split at hv
  next g i hi =>
    have hdi : direct i := List.all_eq_true.mp hc (g,i) (List.mem_of_getElem? hi)
    rcases post_of_step hv with ⟨_,c,h⟩|⟨_,rfl,_⟩
    swap
    · simp
    clear hd hc hi hv
    cases i <;> try cases hdi
    case' inl.bar.refl f => cases f
    all_goals
      simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,Prod.mk.injEq] at h
      casesm* (∃ _, _), (_ ∧ _)
      subst_vars
    all_goals try (refine ⟨rfl,?_⟩; simp [Ev.fp]; done)
    all_goals try
      refine ⟨rfl,?_⟩
      simp only [List.mem_singleton,forall_eq]
      intro e he u b hb
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
      have hel := ‹Env.elems _ _ _ _ _ = some _›
      simp only [Env.elems,Option.bind_eq_bind,Option.bind_eq_some_iff] at hel
      obtain ⟨_,_,hel⟩ := hel
      obtain ⟨_,_,ha⟩ := mapM_mem hel _ (List.of_mem_zip hp).1
      obtain ⟨_,_,hl⟩ := mapM_mem ha _ hb
      exact locate_owner hl
    all_goals
      have h := ‹meetStep _ _ _ _ _ _ _ _ _ = some (r,z)›
      simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨_,_,_,_,_,_,h⟩ := h
      split at h <;> cases h
    all_goals
      simp [syncEvs,meetEv,Ev.fp,KLaunch.prog,KLaunch.env,threadEnv,barEvs]
  next => exact hv.elim

variable {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}

private theorem owners (hd : decodeKernelText text = .ok d)
    (hL : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t))
    (t : Fin ℓ.nctas × Fin ℓ.nthreads) (i : Nat) (r : StepOut Loc) (hi : (runs t)[i]? = some r) :
    r.unit = [] ∧ ∀ st ∈ r.own, ∀ e ∈ st, ∀ (u : Fin ℓ.nctas × Fin ℓ.nthreads) b,
      Loc.byte depot.name (some (u.1,some u.2)) b ∈ e.fp → u = t := by
  obtain ⟨_,hv⟩ := hL t
  generalize (runs t) = rs at hi hv
  generalize ((ℓ.prog d).env t).start = s at hv
  induction rs generalizing s i with
  | nil => simp at hi
  | cons x rs ih =>
    obtain ⟨s',hx,hxs⟩ := hv
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero] at hi
      cases hi
      rcases hx with hx | ⟨-,rfl,-⟩
      · exact record_owner hd hx
      · simp
    | succ i => exact ih i hi _ hxs

variable {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}

/-- Any non-initial event touching one of the depot's bytes is an event of
the thread named by that byte. -/
theorem local_owner (hd : decodeKernelText text = .ok d)
    (hL : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t))
    (he : (ℓ.prog d).ExecutesUpTo runs G) {y : E} {b : Nat} (hy : ¬ G.IsInit y)
    (hl : G.In y (.byte depot.name (some (t.1,some t.2)) b)) :
    ∃ k a z, G.ev y = .own t (t,k) a z := by
  obtain ⟨name,_,_,hn,_⟩ := he
  rcases Prog.name_cases hn (fun t i r hi => (owners hd hL t i r hi).1) y with
    ⟨l,_,h⟩ | ⟨u,k,a,j,e,_,hown,h⟩
  · exact (hy ⟨_,_,h⟩).elim
  obtain ⟨r,hk,st,ha,hj⟩ := (by
    simpa only [ownAt,Option.bind_eq_some_iff] using hown :
      ∃ r, (runs u)[k]? = some r ∧ ∃ st, r.own[a]? = some st ∧ st[j]? = some e)
  rw [Exec.In,Exec.fp,h] at hl
  have ht := (owners hd hL u k r hk).2 st (List.mem_of_getElem? ha) e (List.mem_of_getElem? hj) t b hl
  subst u
  exact ⟨_,_,_,h⟩

/-- At a four-byte local read, the preceding store in this thread supplies
the word, provided that no other write to these bytes intervenes. -/
theorem local_value (hd : decodeKernelText text = .ok d)
    (hL : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t))
    (he : (ℓ.prog d).ExecutesUpTo runs G) (ha : G.Admitted)
    {i j n : Nat} {fp : List Loc} {w r : E} {v : Val}
    (hij : i < j) (hn : n < 2^32) (hlen : fp.length = 4)
    (hl : ∀ l ∈ fp, ∃ b, l = .byte depot.name (some (t.1,some t.2)) b)
    (hw : G.ev w = .own t (t,i) 0 (.acc ⟨fp,.write .weak n⟩))
    (hread : G.ev r = .own t (t,j) 0 (.acc ⟨fp,.read .weak .ret v⟩))
    (clear : ∀ k a b e, i ≤ k → k ≤ j → ownAt runs t k a b = some e →
      (∃ l ∈ fp, l ∈ e.fp) →
        (∃ fp' v', e = .acc ⟨fp',.read .weak .ret v'⟩) ∨ (k = i ∧ a = 0 ∧ b = 0)) :
    v = .num n := by
  have hspace := he.space
  have : G.rv r = G.wv w := by
    have exec := he
    obtain ⟨name,hinj,_,hnm,hro,_⟩ := exec
    refine ha.read_last (by simp [Exec.Reads,Exec.acc?,hread,Op.reads]) (Exec.not_init_own hread)
      (Exec.not_nc_acc hread) (by simp [Exec.Writes,Exec.acc?,hw,Op.writes]) (Exec.not_init_own hw)
      (by simp [Exec.fp,hw,hread,Ev.fp]) (.inr ⟨n,8,by simp [Exec.wv,hw,Exec.acc?],?_,?_⟩)
      (by rintro rfl; rw [hw] at hread; cases hread)
      (cause_of_po hro hw hread (.inl hij)) ?_
    · rw [Exec.fp,hread]
      intro l hm
      obtain ⟨b,rfl⟩ := hl l hm
      rw [hspace]
      rfl
    · simpa only [Exec.fp,hread,Ev.fp,hlen] using hn
    · intro y l hy hinit hyl hrl _ hne
      have hlin : l ∈ fp := by simpa only [Exec.In,Exec.fp,hread,Ev.fp] using hrl
      obtain ⟨b,rfl⟩ := hl l hlin
      obtain ⟨k,a,z,hz⟩ := local_owner hd hL he hinit hyl
      cases z <;> try (simp [Exec.Writes,Exec.acc?,hz] at hy)
      case acc acc =>
        obtain ⟨fp',op⟩ := acc
        by_cases hk : k < i
        · exact .inl (cause_of_po hro hz hw (.inl hk))
        by_cases hj : j < k
        · exact .inr (cause_of_po hro hread hz (.inl hj))
        obtain ⟨k',c,hk',hname,hown⟩ := Prog.own_name hnm hz
        obtain ⟨_,rfl⟩ := Prod.mk.inj hk'
        have hin : Loc.byte depot.name (some (t.1,some t.2)) b ∈ fp' := by
          simpa only [Exec.In,Exec.fp,hz,Ev.fp] using hyl
        rcases clear k a c _ (by omega) (by omega) hown ⟨_,hlin,hin⟩ with
          ⟨fp'',v',heq⟩ | ⟨rfl,rfl,rfl⟩
        · cases heq
          simp [Op.writes] at hy
        obtain ⟨i',j',hi,hnw,hwAt⟩ := Prog.own_name hnm hw
        obtain ⟨_,rfl⟩ := Prod.mk.inj hi
        rcases clear _ _ _ _ le_rfl hij.le hwAt ⟨_,hlin,hlin⟩ with ⟨_,_,h⟩ | ⟨_,_,rfl⟩
        · cases h
        exact (hne (hinj (hname.trans hnw.symm))).elim
  simpa [Exec.rv,Exec.wv,Exec.acc?,hw,hread,Op.rv?] using this

#print axioms local_owner
#print axioms local_value

end Lachesis.Router
