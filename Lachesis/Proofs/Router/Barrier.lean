import Proofs.Kit.Warp.Count
import Proofs.Kit.Realizable.Front.LayoutLookup

/-!
# A single pass through the router's CTA barrier

No branch after the barrier returns to it. The argument uses this cut in the
decoded control flow even for a stopped execution whose later parameter loads
may have arbitrary values. The CTA barrier word is thus used in phase zero
alone. Its phase, publication and completion follow from `Exec.BarWord`.
-/

namespace Lachesis.Router

open Front

variable {ℓ : KLaunch} {d : KDecoded} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {s z : TState Reg} {r : StepOut Loc}

private def site (d : KDecoded) : Nat := d.body.findIdx fun gi => gi.2 matches .bar ..

private def other : Instr Reg → Bool
  | .ld .. | .st .. | .alu .. | .havoc .. | .approx .. | .unpack .. | .bra .. | .exit
  | .shfl .. | .elect .. | .redux .. => true
  | _ => false

/-- One `bar.sync 0` site and no edge crossing back to it. -/
def barrierCheck (d : KDecoded) : Bool :=
  !d.paired && site d < d.body.length && d.body.zipIdx.all fun ((g,i),p) =>
    (if p = site d then ((g,i) matches (none, .bar (.imm 0) (.imm 0) .sync)) else other i) &&
    (p ≤ site d || (Warp.succs p g i).all (site d < ·))

private def Away (r : StepOut Loc) : Prop :=
  r.unit = [] ∧ r.isBar = false ∧ ∀ st ∈ r.own, ∀ x ∈ st, ∀ c b, Loc.bar c b ∉ x.fp

private theorem warp_away {i : Instr Reg} {x : Nat} {mt : Meet} {so : Option (TState Reg)}
    (h : meetStep ((ℓ.prog d).env t) s i x false mt [] so = some (r,z)) : Away r := by
  simp only [meetStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  split at h <;> cases h <;> simp [Away,StepOut.isBar,syncEvs,meetEv,Ev.fp,Warp.env_meet]

private theorem no_bar {sp k n a fps}
    (h : (ℓ.env d t.1 t.2).elems sp k n a = some fps) {fp : List Loc} (hf : fp ∈ fps)
    (c : Nat) (b : BarId) : Loc.bar c b ∉ fp := by
  simp only [Env.elems,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,hs⟩ := h
  obtain ⟨_,_,hi⟩ := mapM_mem hs _ hf
  intro h
  obtain ⟨_,_,hl⟩ := mapM_mem hi _ h
  exact (Realizable.Layout.locate hl).not_bar

private theorem other_away {i : Instr Reg} {ch : Choice i} (hi : other i)
    (h : Instr.step ((ℓ.prog d).env t) s i ch = some (r,z)) : Away r := by
  cases i <;> try cases hi
  all_goals
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at h
    try cases_type* Exists And
    try subst_vars
    first
      | exact warp_away ‹_›
      | simp [Away,StepOut.isBar,Ev.fp]
  all_goals first
    | (intro x
       intros
       subst x
       apply no_bar ‹_›
       exact (List.of_mem_zip ‹_›).1)
    | (intros
       exact no_bar ‹_› (List.of_mem_zip ‹_›).1 _ _)

theorem barrier_unpaired (hc : barrierCheck d) : d.paired = false :=
  by simpa using ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hc).1).1

private theorem step_shape (hc : barrierCheck d) (hv : Valid ((ℓ.prog d).env t) s r z) :
    (Away r ∧ (site d < s.pc → z.fault = false → site d < z.pc)) ∨
      (s.pc = site d ∧ site d < z.pc ∧ ∃ ins u0 w0 u w,
        r = barRec ((ℓ.prog d).env t) s.meets s.pc ins u0 w0 u w) := by
  obtain ⟨-,g,i,hi,hF⟩ := Warp.stepFacts hv
  simp only [barrierCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  obtain ⟨hi',hs⟩ := hc.2 ((g,i),s.pc) (List.mk_mem_zipIdx_iff_getElem?.2 hi)
  by_cases hpc : s.pc = site d
  · simp only [hpc,ite_true] at hi'
    split at hi'
    · rename_i heq
      rw [heq] at hi
      rcases barSync_step hi rfl hv with ⟨ins,u0,w0,u,w,-,hr,rfl⟩ | ⟨ins,-,rfl,-⟩
      · exact .inr ⟨hpc,by simp [TState.adv,hpc],_,_,_,_,_,hr⟩
      · exact .inl ⟨by simp [Away,badRec,StepOut.isBar,Ev.fp,Warp.env_meet],by omega⟩
    · cases hi'
  simp only [hpc,ite_false] at hi'
  left
  constructor
  · unfold Valid at hv
    rw [hi] at hv
    rcases post_of_step hv with ⟨-,_,h⟩ | ⟨-,rfl,-⟩
    · exact other_away hi' h
    · simp [Away,StepOut.isBar]
  · intro hp hf
    rcases Warp.nextPc_mem (hF.pc hf) with hm | hm
    · simp only [Bool.or_eq_true,decide_eq_true_eq,Nat.not_le.mpr hp,false_or] at hs
      exact of_decide_eq_true (List.all_eq_true.1 hs _ hm)
    · rw [hm]
      exact hc.1.2

private theorem once (hc : barrierCheck d) {rs : List (StepOut Loc)}
    (hr : Run ((ℓ.prog d).env t) s rs z) :
    (rs.filter StepOut.isBar).length ≤ 1 ∧ (site d < s.pc → (rs.filter StepOut.isBar).length = 0) := by
  induction rs generalizing s with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨s',hv,hr⟩ := hr
    obtain ⟨hle,hgt⟩ := ih hr
    have hz (h : s'.fault = false → site d < s'.pc) : (rs.filter StepOut.isBar).length = 0 := by
      cases rs
      · rfl
      · obtain ⟨_,hv',-⟩ := hr
        exact hgt (h (Warp.stepFacts hv').1)
    rcases step_shape hc hv with ⟨h,hp⟩ | ⟨hp,hs,_,_,_,_,_,rfl⟩
    · simpa [List.filter,h.2.1] using And.intro hle (fun h => hz (hp h))
    · rw [List.filter_cons_of_pos (by rfl),List.length_cons,hz (fun _ => hs)]
      omega

/-- No step starts a unit. -/
theorem valid_units (hc : barrierCheck d) (hv : Valid ((ℓ.prog d).env t) s r z) : r.unit = [] := by
  rcases step_shape hc hv with ⟨h,-⟩ | ⟨-,-,_,_,_,_,_,rfl⟩
  · exact h.1
  · rfl

theorem no_units (hc : barrierCheck d) (hr : (ℓ.prog d).Runs runs) :
    ∀ t (i : Nat) (r : StepOut Loc), (runs t)[i]? = some r → r.unit = [] := by
  intro t i r hi
  obtain ⟨_,hr⟩ := hr.1 t
  obtain ⟨_,_,hv⟩ := Warp.valid_at hr hi
  exact valid_units hc hv

/-- No line copies a tensor map. -/
theorem no_fenceproxy (hc : barrierCheck d) {g a b} : (g, Instr.cpFenceProxy a b) ∉ d.body := by
  intro mem
  obtain ⟨p,hp⟩ := List.mem_iff_getElem?.mp mem
  simp only [barrierCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  have h := (hc.2 ((g,.cpFenceProxy a b),p) (List.mk_mem_zipIdx_iff_getElem?.2 hp)).1
  revert h
  split <;> simp [other]

private theorem classified (hc : barrierCheck d) (hb : ℓ.block = (256,1,1)) (hr : (ℓ.prog d).Runs runs)
    {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
    {e : E} {c : Nat} {b : BarId} (hi : ¬G.IsInit e) (hl : G.In e (.bar c b)) :
    ∃ t : Fin ℓ.nctas × Fin ℓ.nthreads, t.1.val = c ∧ b = 0 ∧
      ((G.Arrives (.bar c 0) 0 256 1 t e ∧ ∃ i r, name e = .own t i 2 0 ∧
        (runs t)[i]? = some r ∧ r.isBar = true) ∨ ∃ p, G.WaitsOn (.bar c 0) p t e) := by
  rcases Prog.name_cases hn (no_units hc hr) e with ⟨_,_,he⟩ | ⟨t,i,k,j,x,hname,hx,he⟩
  · exact absurd ⟨_,_,he⟩ hi
  have hl' : Loc.bar c b ∈ x.fp := by simpa [Exec.In,Exec.fp,he] using hl
  obtain ⟨r,s,z,hrn,hv,hj⟩ := Warp.ownAt_step hr.later hx
  obtain ⟨st,hst,hj⟩ := Warp.bind_getElem_mem hj
  rcases step_shape hc hv with ⟨h,-⟩ | ⟨-,-,ins,u0,w0,u,w,rfl⟩
  · exact (h.2.2 st (List.mem_of_getElem? hst) x (List.mem_of_getElem? hj) c b hl').elim
  have hN : ℓ.nthreads = 256 := by simp [KLaunch.nthreads,hb]
  have hwt : weight ((ℓ.prog d).env t) = 1 := by
    simp [weight,Warp.peers (d := d) (by omega : ℓ.nthreads % 32 = 0) t]
  have hsize : ((ℓ.prog d).env t).ctaSize = 256 := by
    change 32 * ((ℓ.nthreads + 31) / 32) = 256
    rw [hN]
  rcases k with _ | _ | _ | _ | k <;> simp [barRec] at hst <;> subst hst <;>
    rcases j with _ | _ | j <;> simp at hj <;> subst hj <;>
    simp [Ev.fp,Warp.env_meet,Warp.env_bar] at hl'
  · obtain ⟨rfl,rfl⟩ := hl'
    rw [hwt,hsize,Warp.env_bar] at he
    exact ⟨t,rfl,rfl,.inl ⟨⟨_,_,_,he⟩,i,_,hname,hrn,rfl⟩⟩
  · obtain ⟨rfl,rfl⟩ := hl'
    exact ⟨t,rfl,rfl,.inr ⟨_,_,_,_,he⟩⟩

/-- A non-initial event on any CTA barrier word comes from the sole CTA barrier. -/
theorem barrier_access (hc : barrierCheck d) (hb : ℓ.block = (256,1,1))
    (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G)
    {e : E} {c : Nat} {k : BarId} (hi : ¬G.IsInit e) (hl : G.In e (.bar c k)) :
    ∃ t : Fin ℓ.nctas × Fin ℓ.nthreads, t.1.val = c ∧ k = 0 ∧
      (G.Arrives (.bar c 0) 0 256 1 t e ∨ ∃ p, G.WaitsOn (.bar c 0) p t e) := by
  obtain ⟨_,_,_,hn,-⟩ := he
  obtain ⟨t,ht,hk,h⟩ := classified hc hb hr hn hi hl
  exact ⟨t,ht,hk,h.imp_left And.left⟩

/-- At most one arrival per lane at the CTA barrier, all arrivals in the first phase. -/
theorem bar_word (hc : barrierCheck d) (hb : ℓ.block = (256,1,1))
    (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G) (c : Fin ℓ.nctas) :
    G.BarWord (.bar c 0) c 0 256 (fun _ => 1) (fun _ => 0) := by
  classical
  obtain ⟨name,hinj,_,hn,_,hcta,-⟩ := id he
  have hct (t : Fin ℓ.nctas × Fin ℓ.nthreads) : G.cta t = t.1 := by rw [hcta]; rfl
  refine ⟨?_,?_,⟨1,fun _ _ _ => Nat.zero_lt_one⟩,?_,fun _ _ _ h => (Nat.lt_irrefl 0 h).elim,
    fun _ _ => Nat.zero_lt_one,?_⟩
  · rintro a ⟨l,v,ha⟩ hl
    have : Loc.bar c 0 = l := by simpa [Exec.In,Exec.fp,ha] using hl
    subst this
    simp [Exec.wv,ha,he.initial_value ha,KLaunch.prog,KLaunch.init,Loc.init,Exec.acc?]
  · intro e hl hi
    obtain ⟨t,ht,_,h⟩ := barrier_access hc hb hr he hi hl
    exact ⟨t,(hct t).trans ht,h⟩
  · intro t a a' ha ha' _
    have hpos {e} (ha : G.Arrives (.bar c 0) 0 256 1 t e) :
        ∃ i r, name e = .own t i 2 0 ∧ (runs t)[i]? = some r ∧ r.isBar = true ∧ rnd (runs t) i = 0 := by
      obtain ⟨-,-,hl,hi⟩ := Exec.BarWord.arr_ev ha
      obtain ⟨t',-,-,⟨ha',i,r,hname,hri,hrb⟩ | ⟨_,hwait⟩⟩ := classified hc hb hr hn hi hl
      · obtain rfl := Exec.BarWord.arr_th ha ha'
        refine ⟨i,r,hname,hri,hrb,?_⟩
        obtain ⟨_,hrt⟩ := hr.1 t
        have hle := (once hc hrt).1
        have hlt := Phased.rnd_lt hri hrb (List.getElem?_eq_some_iff.1 hri).choose
        rw [Phased.rnd_length] at hlt
        omega
      · exact (Exec.BarWord.arr_not_wait ha hwait).elim
    obtain ⟨i,r,hna,hri,hrb,hz⟩ := hpos ha
    obtain ⟨i',r',hna',hri',hrb',hz'⟩ := hpos ha'
    obtain rfl := Phased.bar_unique hri hri' hrb hrb' (hz.trans hz'.symm)
    exact hinj (hna.trans hna'.symm)
  · have hsum : ∑ _ : Fin ℓ.nthreads, (1 : Nat) = 256 := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
      simp [KLaunch.nthreads,hb]
    refine Eq.trans ?_ hsum
    have mem t := @Finset.mem_filter _ (G.cta · = (c : Nat)) (fun _ => Classical.propDecidable _) Finset.univ t
    refine Finset.sum_nbij' (fun t => t.2) (fun q => (c,q)) (fun _ _ => Finset.mem_univ _)
      (fun _ _ => (mem _).2 ⟨Finset.mem_univ _,hct _⟩) (fun t ht => ?_) (fun _ _ => rfl)
      (fun _ _ => rfl)
    have ht := ((mem _).1 ht).2
    rw [hct] at ht
    exact Prod.ext (Fin.ext ht.symm) rfl

#print axioms bar_word
#print axioms no_units
#print axioms barrier_access

end Lachesis.Router
