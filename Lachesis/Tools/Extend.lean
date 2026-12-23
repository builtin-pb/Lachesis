import Tools.ExtendRel

/-!
# Extending an execution to every location: the judgments

An execution `G` over the few locations a run touches extends to an execution `G'` over every location (`Ext`,
`Tools/ExtendRel.lean`). This module shows that the judgments carry over from `G` to `G'`: admitted (`Ext.admitted`),
something wrong (`Ext.wrong`, with a race, `Ext.race`, and a read of leftover contents, `Ext.leftover`, by name), a
fault (`Ext.faulty`), a stall at the events done (`Ext.hangAt`), and a value returned from the coherence-last writes of
some bytes (`Ext.returns_last`). So the check (`Tools/Cert.lean`) decides `G` and states its claims over `G'`, an
execution of the program's runs.
-/

namespace Lachesis

set_option linter.unusedSectionVars false

variable {Th Cta Clu A B : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq A]
  [DecidableEq B] [Inhabited Cta] [Inhabited Clu] [Inhabited A] [Inhabited B] {hA : HostProgram Clu A} {hB : HostProgram Clu B}

namespace Exec

/-- An event whose event is another's with its references renamed has that one's footprint. -/
theorem fp_mapE {I : Ids} {E₁ E₂ : Type} {G₁ : Exec I E₁} {G₂ : Exec I E₂} {x₁ : E₁} {x₂ : E₂} {k : E₂ → E₁}
    (he : G₁.ev x₁ = (G₂.ev x₂).mapE k) : G₁.fp x₁ = G₂.fp x₂ := by
  unfold Exec.fp; rw [he]; cases G₂.ev x₂ <;> rfl

theorem prior_refl {I : Ids} {E : Type} (G : Exec I E) (a : E) : G.BaseOrBefore a a :=
  .inl ⟨a, .refl, .refl⟩

variable {E E' : Type} {G : Exec (ids Th Cta Clu A hA) E} {G' : Exec (ids Th Cta Clu B hB) E'} {g : E → E'} {f : A → B}

theorem img_of {R' : E' → E' → Prop} {R : E → E → Prop} (he : R' = Img g R) (x y : E') (hr : R' x y) :
    Img g R x y := by
  subst he; exact hr

theorem iff_g (hg : Function.Injective g) {R' : E' → E' → Prop} {R : E → E → Prop} (he : R' = Img g R) (a b : E) :
    R' (g a) (g b) ↔ R a b := by
  subst he; exact Ext.img_g hg a b

/-- A cycle of a relation that holds only between `G`'s events is a cycle of `G`'s. -/
theorem cycle_img (hg : Function.Injective g) {R : E → E → Prop} {R' : E' → E' → Prop}
    (hR : ∀ x y, R' x y → Img g R x y) {x : E'} (hc : Relation.TransGen R' x x) :
    ∃ a, x = g a ∧ Relation.TransGen R a a := by
  obtain ⟨a, b, ha, hb, hab⟩ := (transGen_img hg x x).1 (Relation.TransGen.mono hR x x hc)
  cases hg (ha.symm.trans hb)
  exact ⟨a, ha, hab⟩

/-- Every event of `G'` is `g`'s image of one of `G`'s, or of none. -/
theorem img_or (g : E → E') (x : E') : (∃ e, x = g e) ∨ ∀ e, g e ≠ x := by
  by_cases hx : ∃ e, x = g e
  · exact .inl hx
  · exact .inr fun e he => hx ⟨e, he.symm⟩

namespace Ext

variable (h : Ext G G' g f)
include h

/-! ## Events of `G'` that are `G`'s -/

theorem of_not_init {x : E'} (hx : ¬G'.IsInit x) : ∃ e, x = g e :=
  (img_or g x).resolve_right fun hx' => hx (h.other_facts hx').1

theorem of_thread {x : E'} (hx : G'.IsThread x) : ∃ e, x = g e := by
  refine (img_or g x).resolve_right fun hx' => ?_
  obtain ⟨-, -, -, -, -, -, -, hT, -⟩ := h.other_facts hx'
  exact hT hx

theorem of_in {x : E'} {a : A} (hx : G'.In x (f a)) : ∃ e, x = g e := by
  refine (img_or g x).resolve_right fun hx' => ?_
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hin⟩ := h.other_facts hx'
  exact hin _ hx a rfl

theorem other_overlap {x y : E'} (hx : ∀ e, g e ≠ x) (ho : G'.Overlap x y) : y = x := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hov, -⟩ := h.other_facts hx
  exact hov y ho

theorem mem_acc {x : E'} {a : Σ p, Op E' p} (ha : a ∈ G'.acc? x) :
    ∃ e a₀, x = g e ∧ a₀ ∈ G.acc? e ∧ a = ⟨a₀.1, a₀.2.mapR g⟩ := by
  rcases img_or g x with ⟨e, rfl⟩ | hx
  · rw [h.acc_g, Option.mem_def, Option.map_eq_some_iff] at ha
    obtain ⟨a₀, ha₀, rfl⟩ := ha
    exact ⟨e, a₀, rfl, ha₀, rfl⟩
  · rw [(h.other_facts hx).2.2.2.1] at ha
    exact absurd ha (by simp)

theorem acc_mem_g {e : E} {a : Σ p, Op E p} (ha : a ∈ G.acc? e) :
    (⟨a.1, a.2.mapR g⟩ : Σ p, Op E' p) ∈ G'.acc? (g e) :=
  Option.mem_def.2 (by rw [h.acc_g, Option.mem_def.1 ha]; rfl)

theorem rf_r (r : E) (w' : E') (l' : B) : G'.rf w' l' (g r) ↔ ∃ w l, w' = g w ∧ l' = f l ∧ G.rf w l r := by
  rw [h.rf]
  constructor
  · rintro ⟨w, l, r₀, hw, hl, hr, hrf⟩
    cases h.g_inj hr
    exact ⟨w, l, hw, hl, hrf⟩
  · rintro ⟨w, l, hw, hl, hrf⟩
    exact ⟨w, l, r, hw, hl, rfl, hrf⟩

theorem prior_g (a b : E) : G'.BaseOrBefore (g a) (g b) ↔ G.BaseOrBefore a b := by
  rw [h.prior_iff, img_g h.g_inj]
  refine ⟨fun hp => hp.elim (fun he => ?_) id, .inr⟩
  cases h.g_inj he
  exact G.prior_refl a

theorem waitsAt_g {D : E → Prop} {D' : E' → Prop} (hD : ∀ e, D' (g e) ↔ D e) (b : E) :
    G'.WaitsAt D' (g b) ↔ G.WaitsAt D b := by
  unfold WaitsAt
  rw [hD, h.blocks_g]
  refine and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun ha a hp => (hD a).1 (ha (g a) ((iff_g h.g_inj h.po_iff a b).2 hp)), fun ha a' hp => ?_⟩
  obtain ⟨a, b₀, rfl, hb, hp⟩ := img_of h.po_iff a' (g b) hp
  cases h.g_inj hb
  exact (hD a).2 (ha a hp)

/-! ## Values returned -/

/-- A value returned from sources that are `G`'s, carried by `g` and `f`. -/
theorem returns_iff {src : E → A → Prop} {src' : E' → B → Prop}
    (hs : ∀ w' l', src' w' l' ↔ ∃ w l, w' = g w ∧ l' = f l ∧ src w l) (fp : List A) (v : Val) :
    G'.Returns src' (fp.map f) v ↔ G.Returns src fp v := by
  have hsg : ∀ w l, src' (g w) (f l) ↔ src w l := fun w l => by
    rw [hs]
    constructor
    · rintro ⟨w₀, l₀, hw, hl, hsrc⟩
      cases h.g_inj hw; cases h.f_inj hl; exact hsrc
    · exact fun hsrc => ⟨w, l, rfl, rfl, hsrc⟩
  have hidx : ∀ (xs : List A) (i : Nat) (l : A), (xs.map f)[i]? = some (f l) ↔ xs[i]? = some l := by
    intro xs i l
    simp [List.getElem?_map, h.f_inj.eq_iff]
  have hwidth : ((fp.map f).map fun l => (G'.space l).bits) = (fp.map fun l => (G.space l).bits) := by
    induction fp with
    | nil => rfl
    | cons a t ih => simp only [List.map_cons]; rw [h.space a, ih]
  unfold Returns
  rw [hwidth]
  refine or_congr (and_congr_right fun _ => ?_) (and_congr_right fun _ => ?_)
  · constructor
    · rintro ⟨w', l', hs', hv⟩
      obtain ⟨w, l, rfl, rfl, hsrc⟩ := (hs w' l').1 hs'
      exact ⟨w, l, hsrc, by rwa [h.wv_g] at hv⟩
    · rintro ⟨w, l, hsrc, hv⟩
      exact ⟨g w, f l, (hsg w l).2 hsrc, by rwa [h.wv_g]⟩
  constructor
  · intro parts w l hw
    have := parts (g w) (f l) ((hsg w l).2 hw)
    simpa only [h.wv_g, h.fp_g, h.space, hidx] using this
  · intro parts w' l' hw
    obtain ⟨w, l, rfl, rfl, hsrc⟩ := (hs w' l').1 hw
    simpa only [h.wv_g, h.fp_g, h.space, hidx] using parts w l hsrc

/-- A write coherence-last at a location `P'` names, `G`'s at one `P` names. -/
theorem last_iff {P : A → Prop} {P' : B → Prop} (hP : ∀ l', P' l' ↔ ∃ l, l' = f l ∧ P l) (w' : E') (l' : B) :
    (P' l' ∧ G'.Writes w' ∧ G'.In w' l' ∧ ∀ w'', G'.Writes w'' → G'.In w'' l' → ¬G'.co w' w'') ↔
    ∃ w l, w' = g w ∧ l' = f l ∧ P l ∧ G.Writes w ∧ G.In w l ∧ ∀ w'', G.Writes w'' → G.In w'' l → ¬G.co w w'' := by
  constructor
  · rintro ⟨hp, hw, hi, hl⟩
    obtain ⟨l, rfl, hpl⟩ := (hP l').1 hp
    obtain ⟨w, rfl⟩ := h.of_in hi
    refine ⟨w, l, rfl, rfl, hpl, (h.writes_g w).1 hw, (h.in_g w l).1 hi, fun w'' hw'' hi'' hc => ?_⟩
    exact hl (g w'') ((h.writes_g w'').2 hw'') ((h.in_g w'' l).2 hi'') ((h.co_g w w'').2 hc)
  · rintro ⟨w, l, rfl, rfl, hp, hw, hi, hl⟩
    refine ⟨(hP _).2 ⟨l, rfl, hp⟩, (h.writes_g w).2 hw, (h.in_g w l).2 hi, fun w'' hw'' hi'' hc => ?_⟩
    obtain ⟨w₂, rfl⟩ := h.of_in hi''
    exact hl w₂ ((h.writes_g w₂).1 hw'') ((h.in_g w₂ l).1 hi'') ((h.co_g w w₂).1 hc)

/-! ## Admitted, axiom by axiom -/

theorem wf (hw : G.WF) : G'.WF where
  rf_wf w' l' r' hr := by
    obtain ⟨w, l, r, rfl, rfl, rfl, hr₀⟩ := (h.rf w' l' r').1 hr
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hw.rf_wf w l r hr₀
    exact ⟨(h.writes_g w).2 h₁, (h.reads_g r).2 h₂, (h.in_g w l).2 h₃, (h.in_g r l).2 h₄⟩
  rf_total r' l' hr hin := by
    rcases img_or g r' with ⟨r, rfl⟩ | hx
    · obtain ⟨l, rfl, hl⟩ := (h.in_g_iff r l').1 hin
      obtain ⟨w, hw'⟩ := hw.rf_total r l ((h.reads_g r).1 hr) hl
      exact ⟨g w, (h.rf_g w r l).2 hw'⟩
    · exact absurd hr (h.other_facts hx).2.2.1
  rf_unique w₁ w₂ l' r' h₁ h₂ := by
    obtain ⟨a, l, r, rfl, rfl, rfl, ha⟩ := (h.rf _ _ _).1 h₁
    obtain ⟨b, l₂, r₂, rfl, hl, hr, hb⟩ := (h.rf _ _ _).1 h₂
    cases h.f_inj hl; cases h.g_inj hr
    rw [hw.rf_unique a b l r ha hb]
  rv_wf r' hr := by
    obtain ⟨r, rfl⟩ := (img_or g r').resolve_right fun hx => (h.other_facts hx).2.2.1 hr
    rw [h.fp_g, h.rv_g]
    exact (h.returns_iff (h.rf_r r) _ _).2
      (hw.rv_wf r ((h.reads_g r).1 hr))
  co_wf a' b' hc := by
    obtain ⟨a, b, rfl, rfl, hc₀⟩ := (h.co a' b').1 hc
    obtain ⟨h₁, h₂, h₃⟩ := hw.co_wf a b hc₀
    exact ⟨(h.writes_g a).2 h₁, (h.writes_g b).2 h₂, (h.overlap_g a b).2 h₃⟩
  co_irrefl a' hc := by
    obtain ⟨a, b, rfl, hab, hc₀⟩ := (h.co a' a').1 hc
    cases h.g_inj hab
    exact hw.co_irrefl a hc₀
  co_trans a' b' c' h₁ h₂ ho := by
    obtain ⟨a, b, rfl, rfl, h₁'⟩ := (h.co a' b').1 h₁
    obtain ⟨b₂, c, hb, rfl, h₂'⟩ := (h.co (g b) c').1 h₂
    cases h.g_inj hb
    exact (h.co_g a c).2 (hw.co_trans a b c h₁' h₂' ((h.overlap_g a c).1 ho))
  co_total a' b' ha hb ho hne := by
    rcases img_or g a' with ⟨a, rfl⟩ | hx
    · rcases img_or g b' with ⟨b, rfl⟩ | hy
      · rw [h.co_g, h.co_g]
        exact hw.co_total a b ((h.writes_g a).1 ha) ((h.writes_g b).1 hb) ((h.overlap_g a b).1 ho)
          (fun e => hne (congrArg g e))
      · obtain ⟨l, h₁, h₂⟩ := ho
        exact absurd (h.other_overlap hy ⟨l, h₂, h₁⟩) hne
    · exact absurd (h.other_overlap hx ho).symm hne
  co_init a' b' hi hb ho hne := by
    rcases img_or g a' with ⟨a, rfl⟩ | hx
    · rcases img_or g b' with ⟨b, rfl⟩ | hy
      · rw [h.co_g]
        exact hw.co_init a b ((h.isInit_g a).1 hi) ((h.writes_g b).1 hb)
          ((h.overlap_g a b).1 ho) (fun e => hne (congrArg g e))
      · obtain ⟨l, h₁, h₂⟩ := ho
        exact absurd (h.other_overlap hy ⟨l, h₂, h₁⟩) hne
    · exact absurd (h.other_overlap hx ho).symm hne
  sc_wf a' b' hs := by
    obtain ⟨a, b, rfl, rfl, hs₀⟩ := (h.sc a' b').1 hs
    obtain ⟨h₁, h₂⟩ := hw.sc_wf a b hs₀
    exact ⟨(h.scFence_g a).2 h₁, (h.scFence_g b).2 h₂⟩
  sc_total a' b' ha hb hm hne := by
    obtain ⟨a, b, rfl, rfl, hm₀⟩ := img_of h.morallyStrong_iff a' b' hm
    rw [h.sc_g, h.sc_g]
    exact hw.sc_total a b ((h.scFence_g a).1 ha) ((h.scFence_g b).1 hb) hm₀ (fun e => hne (congrArg g e))

theorem noThinAir (hn : G.NoThinAir) : G'.NoThinAir := fun x hc => by
  rw [h.before_iff] at hc
  obtain ⟨a, b, rfl, hb, hc⟩ := hc
  exact hn a (h.g_inj hb ▸ hc)

theorem waitsSatisfied (hx : G.WaitsSatisfied) : G'.WaitsSatisfied := by
  intro r' a ha hb
  obtain ⟨r, a₀, rfl, ha₀, rfl⟩ := h.mem_acc ha
  simp only [Op.blocks_mapR, Op.answers_mapR] at hb ⊢
  exact hx r a₀ ha₀ hb

theorem gridsEnded (hx : G.GridsEnded) : G'.GridsEnded := by
  intro w' t t' hw ht hp
  obtain ⟨w, rfl⟩ := h.isStart_end hw
  exact (h.ended_g (fun _ => Iff.rfl) t).2 (hx w t t' ((h.isStart_g ..).1 hw) ((h.thOf_g w).symm.trans ht) ((h.prereq_g ..).1 hp))

theorem cohCause (hc : G.CohCause) : G'.CohCause := by
  intro a' b' ha hb hcom hcause
  obtain ⟨a, b, rfl, rfl, hcom₀⟩ := img_of h.com_iff a' b' hcom
  exact hc a b (fun h' => ha ((h.isNc_g a).2 h')) (fun h' => hb ((h.isNc_g b).2 h')) hcom₀
    ((iff_g h.g_inj h.cause_iff b a).1 hcause)

theorem baseAcyclic (ho : G.BaseAcyclic) : G'.BaseAcyclic := by
  intro x hc
  have hs : ∀ u v, (∀ z, G'.Carries z u v) → Img g (fun u v => ∀ z, G.Carries z u v) u v := fun u v hs => by
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := h.carries_ends (hs u)
    exact ⟨a, b, rfl, rfl, fun z => (img_g h.g_inj a b).1 (h.carries_iff z ▸ hs (g z))⟩
  obtain ⟨a, -, hc₀⟩ := cycle_img h.g_inj hs hc
  exact ho a hc₀

theorem rmwAfterSource (ha : G.RmwAfterSource) : G'.RmwAfterSource := by
  intro w' l' r' hr hw
  obtain ⟨w, l, r, rfl, rfl, rfl, hr₀⟩ := (h.rf w' l' r').1 hr
  exact (h.co_g w r).2 (ha w l r hr₀ ((h.writes_g r).1 hw))

theorem scPerLoc (hs : G.ScPerLoc) : G'.ScPerLoc := by
  intro S' hms x hc
  let S := {x | g x ∈ S'}
  let f : S → S' := fun x => ⟨g x, x.property⟩
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (h.g_inj (congrArg Subtype.val he))
  obtain ⟨e, -, hce⟩ := cycle_img (R := fun u v : S => G.po u v ∨ G.Com u v)
    (R' := fun u v : S' => G'.po u v ∨ G'.Com u v) hf (fun u v huv => by
      obtain ⟨a, b, ha, hb, -⟩ := img_of h.atomicWith_iff u v (hms u v)
      refine ⟨⟨a, show g a ∈ S' from ha ▸ u.property⟩, ⟨b, show g b ∈ S' from hb ▸ v.property⟩,
        Subtype.ext ha, Subtype.ext hb, ?_⟩
      rw [ha, hb, iff_g h.g_inj h.po_iff, iff_g h.g_inj h.com_iff] at huv
      exact huv) hc
  exact hs S (fun u v => (iff_g h.g_inj h.atomicWith_iff u v).1 (hms (f u) (f v))) e hce

theorem admitted (hA : G.Admitted) : G'.Admitted :=
  ⟨h.wf hA.wf, h.noThinAir hA.noThinAir, h.waitsSatisfied hA.waitsSatisfied, h.gridsEnded hA.gridsEnded, h.cohCause hA.cohCause, h.baseAcyclic hA.baseAcyclic,
    h.rmwAfterSource hA.rmwAfterSource, h.scPerLoc hA.scPerLoc⟩

/-! ## Faults, one by one -/

theorem sameWrite_of_g {a b : E} (hs : G'.SameWrite (g a) (g b)) : G.SameWrite a b := by
  obtain ⟨⟨wa, ra⟩, ⟨wb, rb⟩, hfp, hv, hn⟩ := hs
  rw [h.fp_g, h.fp_g] at hfp; rw [h.wv_g, h.wv_g] at hv; rw [h.wv_g] at hn
  exact ⟨⟨(h.writes_g a).1 wa, fun r => ra ((h.reads_g a).2 r)⟩, ⟨(h.writes_g b).1 wb, fun r => rb ((h.reads_g b).2 r)⟩,
    List.map_injective_iff.2 h.f_inj hfp, hv, hn⟩

theorem race (hR : G.Race) : G'.Race := by
  obtain ⟨l, a, b, ha, hb, hia, hib, hla, hlb, hsu, hat, hc₁, hc₂, hsw⟩ := hR
  exact ⟨f l, g a, g b, (h.writes_g a).2 ha, (h.mem_g b).2 hb,
    fun e => hia ((h.isInit_g a).1 e), fun e => hib ((h.isInit_g b).1 e), (h.in_g a l).2 hla, (h.in_g b l).2 hlb,
    fun e => hsu ((h.sameUnit_g a b).1 e),
    fun e => hat ((iff_g h.g_inj h.atomicWith_iff a b).1 e), fun e => hc₁ ((iff_g h.g_inj h.cause_iff a b).1 e),
    fun e => hc₂ ((iff_g h.g_inj h.cause_iff b a).1 e), fun e => hsw (h.sameWrite_of_g e)⟩

theorem leftover {i : E} (hL : G.ReadsLeftover i) : G'.ReadsLeftover (g i) := by
  obtain ⟨ho, w, l, hrf, hv⟩ := hL
  exact ⟨by rw [h.obj_g]; exact ho, g w, f l,
    (h.rf_g w i l).2 hrf, by rw [h.wv_g]; exact hv⟩

theorem window (hW : G.UnwaitedPhase) : G'.UnwaitedPhase := by
  obtain ⟨a, hu, hp, hn⟩ := hW
  refine ⟨g a, (h.mbUpdate_g a).2 hu, by rw [h.rv_g]; exact hp, ?_⟩
  rintro ⟨w', ⟨x, hx, hq, han⟩, hsf, hph, hpr, hno⟩
  obtain ⟨w, x₀, rfl, hx₀, rfl⟩ := h.mem_acc hx
  refine hn ⟨w, ⟨x₀, hx₀, by simpa [Op.query_mapR] using hq, by simpa [Op.answers_mapR] using han⟩,
    (h.sameFp_g w a).1 hsf, by rwa [h.rv_g, h.rv_g] at hph,
    (h.prior_g w a).1 hpr, fun ⟨s, l, f₀, hrf, hpw, h₁, h₂⟩ => hno ⟨g s, f l, g f₀, (h.rf_g s w l).2 hrf,
      (h.reads_g f₀).not.2 hpw, (h.co_g s f₀).2 h₁, (h.co_g f₀ a).2 h₂⟩⟩

theorem invalid (hI : G.Invalid) : G'.Invalid := by
  rcases hI with ⟨e, a, ha, hd⟩ | ⟨w, w', hc, hn, ho, hp⟩ | ⟨e, l, hs, hin, hsp⟩
  · exact .inl ⟨g e, ⟨a.1, a.2.mapR g⟩, h.acc_mem_g ha, by simpa [Op.defined_mapR] using hd⟩
  · refine .inr (.inl ⟨g w, g w', (h.co_g w w').2 hc, fun x hx hx' => ?_, by rwa [h.wv_g],
      (h.reads_g w').not.2 hp⟩)
    obtain ⟨a, b, ha, rfl, hab⟩ := (h.co _ _).1 hx
    cases h.g_inj ha
    exact hn b hab ((h.co_g b w').1 hx')
  · exact .inr (.inr ⟨g e, f l, by rwa [h.strong_g], (h.in_g e l).2 hin, by rwa [h.space]⟩)

theorem ncWritten (hn : G.NcWritten) : G'.NcWritten := by
  obtain ⟨i, w, hi, hw, hin, ho⟩ := hn
  exact ⟨g i, g w, (h.isNc_g i).2 hi, (h.writes_g w).2 hw, fun e => hin ((h.isInit_g w).1 e),
    (h.overlap_g w i).2 ho⟩

theorem retryCancel (hR : G.RetryCancel) : G'.RetryCancel := by
  obtain ⟨i₁, w, l, rd, i₂, hu, hp, hrf, hth, hc, hpr, t₁, q₁, k₁, r₁, t₂, q₂, k₂, r₂, h₁, ha, h₂, hne⟩ := hR
  refine ⟨g i₁, g w, f l, g rd, g i₂, ?_, (h.reads_g w).not.2 hp, (h.rf_g w rd l).2 hrf, (h.isThread_g rd).2 hth,
    by rw [h.ctaOf_g, h.ctaOf_g, hc], fun hp' => hpr ((h.prior_g i₂ rd).1 hp'), t₁, q₁, k₁, r₁, t₂, q₂, k₂, r₂,
    by rw [h.ev, h₁]; rfl, by rw [h.answer]; exact ha, by rw [h.ev, h₂]; rfl, hne⟩
  rw [h.unitOf_g, hu]; rfl

theorem wrong (hW : G.Wrong) : G'.Wrong := by
  rcases hW with hR | ⟨i, hL⟩ | hW | hI | hN | hC
  · exact .inl (h.race hR)
  · exact .inr (.inl ⟨g i, h.leftover hL⟩)
  · exact .inr (.inr (.inl (h.window hW)))
  · exact .inr (.inr (.inr (.inl (h.invalid hI))))
  · exact .inr (.inr (.inr (.inr (.inl (h.ncWritten hN)))))
  · exact .inr (.inr (.inr (.inr (.inr (h.retryCancel hC)))))

theorem lifetime (hL : G.OutsideLifetime) : G'.OutsideLifetime := by
  obtain ⟨y, l, hr, hw⟩ := hL
  refine ⟨g y, f l, ?_, ?_⟩
  · rcases hr with ⟨hm, hin, hsp, ho⟩ | ⟨hin, i, r, hu, ha⟩
    · exact .inl ⟨(h.mem_g y).2 hm, (h.in_g y l).2 hin,
        by rw [h.space]; exact hsp, by rw [h.origin_g, h.home]; exact ho⟩
    · exact .inr ⟨(h.in_g y l).2 hin, g i, r, by rw [h.unitOf_g, hu]; rfl, by rw [h.iss_g]; exact ha⟩
  rintro ⟨⟨o', ho', hc, hp⟩, e', he', hce, hpe⟩
  rw [h.home] at hc hce
  obtain ⟨o, rfl⟩ := h.of_thread ho'
  obtain ⟨e, rfl⟩ := h.of_thread (by obtain ⟨t, r, k, he⟩ := he'; exact ⟨t, r, k, _, he⟩)
  exact hw ⟨⟨o, (h.isThread_g o).1 ho', by rwa [h.ctaOf_g] at hc, (h.prior_g o y).1 hp⟩, e,
    (h.isExit_g e).1 he', by rwa [h.ctaOf_g] at hce, (h.prior_g y e).1 hpe⟩

theorem leak (hK : G.Leak) : G'.Leak := by
  obtain ⟨w, hv, hl⟩ := hK
  refine ⟨g w, by rw [h.wv_g]; exact hv, fun w' hc => ?_⟩
  obtain ⟨a, b, ha, rfl, hab⟩ := (h.co _ _).1 hc
  cases h.g_inj ha
  exact hl b hab

theorem faulty (hF : G.Faulty) : G'.Faulty := by
  rcases hF with hW | hL | hK
  · exact .inl (h.wrong hW)
  · exact .inr (.inl (h.lifetime hL))
  · exact .inr (.inr (h.leak hK))

/-- A value returned from the coherence-last writes of bytes `ls`, as a final condition reads it
(`Audit.finalHolds`). -/
theorem returns_last (ls : List A) (v : Val) :
    G'.Returns (fun w l => l ∈ ls.map f ∧ G'.Writes w ∧ G'.In w l ∧ ∀ w', G'.Writes w' → G'.In w' l → ¬G'.co w w')
      (ls.map f) v ↔
    G.Returns (fun w l => l ∈ ls ∧ G.Writes w ∧ G.In w l ∧ ∀ w', G.Writes w' → G.In w' l → ¬G.co w w') ls v :=
  h.returns_iff (h.last_iff fun l' => by
    rw [List.mem_map]
    exact ⟨fun ⟨l, hl, he⟩ => ⟨l, he.symm, hl⟩, fun ⟨l, he, hl⟩ => ⟨l, hl, he.symm⟩⟩) ls v

/-- Adding initial values neither changes nor adds grant members. -/
theorem grant_g (e : E) : G'.grant? (g e) = G.grant? e := by
  unfold Exec.grant?
  rw [h.ev]
  cases G.ev e with
  | own t r k y =>
    cases y with
    | acc a =>
      obtain ⟨_,op⟩ := a
      cases op with
      | rmw s u a v =>
        cases u <;> try rfl
        cases a <;> try rfl
        rename_i use
        cases use <;> try rfl
        rename_i cond
        cases cond <;> rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

theorem grant_image {e : E'} (hg : (G'.grant? e).isSome) : ∃ a, e = g a := by
  rcases img_or g e with in_g | outside
  · exact in_g
  obtain ⟨l, v, he, -⟩ := h.other e outside
  simp [Exec.grant?, he] at hg

theorem holds_g {D : E → Prop} {D' : E' → Prop} {R : Clu → Prop} (hD : ∀ e, D' (g e) ↔ D e) (hr : G.Holds D R) :
    G'.Holds D' R := by
  refine ⟨fun e' he hd => ?_, fun t t' hp hR => ?_⟩
  · obtain ⟨e, rfl⟩ : ∃ e, e' = g e := h.g_of fun l v h => by obtain ⟨_, _, _, _, he⟩ := he; rw [h] at he; cases he
    rw [h.cluOf_g]
    exact hr.1 e ((h.isThread_g e).1 he) ((hD e).1 hd)
  · exact (h.ended_g hD t).2 (hr.2 t t' ((h.prereq_g ..).1 hp) (by rwa [← h.clu, ← h.cta]))

theorem keptBack_g {D : E → Prop} {D' : E' → Prop} {R : Clu → Prop} (hD : ∀ e, D' (g e) ↔ D e) (e : E) :
    G'.KeptBack D' R (g e) ↔ G.KeptBack D R e := by
  simp only [Exec.KeptBack, h.thOf_g, h.clu, h.cta, h.launch_g, h.host.device, h.prereq_g, h.ended_g hD]

/-- A stall at the events done `D` is one at `D'`, `D`'s image with every added initial value. -/
theorem hangAt {D : E → Prop} {D' : E' → Prop} {R : Clu → Prop} (hD : ∀ e, D' (g e) ↔ D e)
    (hx : ∀ x, (∀ e, g e ≠ x) → D' x) (hH : G.HangAt D R) : G'.HangAt D' R := by
  classical
  obtain ⟨h₁, ⟨hr, h₂⟩, h₃, ⟨e₅, h₅t, h₅d⟩, htogether, H, hP, hA, hw⟩ := hH
  -- `H`'s events sent into `D'`, and `H` extended by the added initial values.
  obtain ⟨g', hg'v⟩ : ∃ g' : {e // D e} → {e' // D' e'}, ∀ y, (g' y).1 = g y.1 :=
    ⟨fun y => ⟨g y.1, (hD y.1).2 y.2⟩, fun _ => rfl⟩
  obtain ⟨ev', hev'⟩ : ∃ ev' : {e' // D' e'} → Event (ids Th Cta Clu B hB) {e' // D' e'},
      ∀ x, ev' x = (G'.ev x.1).mapE fun e => if hd : D' e then ⟨e, hd⟩ else x := ⟨_, fun _ => rfl⟩
  have hevg : ∀ y, ev' (g' y) = (H.ev y).mapL g' f := fun y => by
    rw [hev', hg'v, h.ev, ← hP.1 y, Event.mapL_mapE, Event.mapE_mapL]
    congr 1
    funext z
    rw [Function.comp_apply, Function.comp_apply, dite_eq_left ((hD z.1).2 z.2)]
    exact Subtype.ext (hg'v z).symm
  have hevv : ∀ x, (ev' x).mapE Subtype.val = G'.ev x.1 := fun x => by
    rcases img_or g x.1 with ⟨e, he⟩ | hx1
    · have hDe : D e := (hD e).1 (by rw [← he]; exact x.2)
      obtain rfl : x = g' ⟨e, hDe⟩ := Subtype.ext (he.trans (hg'v ⟨e, hDe⟩).symm)
      rw [hevg, Event.mapE_mapL, hg'v, h.ev, ← hP.1, Event.mapL_mapE]
      congr 1
      funext z
      exact hg'v z
    · obtain ⟨l, v, hev, -, -⟩ := h.other x.1 hx1
      rw [hev', hev]
      rfl
  obtain ⟨H', hHev, hHro, hHrf, hHco, hHsc, hHcta, hHclu, hHsp, hHho, hHan⟩ :
      ∃ H' : Exec (ids Th Cta Clu B hB) {e' // D' e'}, H'.ev = ev' ∧ H'.ro = H.ro ∧
        (∀ w' l' r', H'.rf w' l' r' ↔ ∃ w l r, w' = g' w ∧ l' = f l ∧ r' = g' r ∧ H.rf w l r) ∧
        (∀ a' b', H'.co a' b' ↔ ∃ a b, a' = g' a ∧ b' = g' b ∧ H.co a b) ∧
        (∀ a' b', H'.sc a' b' ↔ ∃ a b, a' = g' a ∧ b' = g' b ∧ H.sc a b) ∧
        H'.cta = H.cta ∧ H'.clu = H.clu ∧ H'.space = G'.space ∧ H'.home = G'.home ∧ H'.answer = G'.answer :=
    ⟨⟨ev', H.ro, fun w' l' r' => ∃ w l r, w' = g' w ∧ l' = f l ∧ r' = g' r ∧ H.rf w l r,
      fun a' b' => ∃ a b, a' = g' a ∧ b' = g' b ∧ H.co a b, fun a' b' => ∃ a b, a' = g' a ∧ b' = g' b ∧ H.sc a b,
      H.cta, H.clu, G'.space, G'.home, G'.answer⟩, rfl, rfl, fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl,
      fun _ _ => Iff.rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hE : Ext H H' g' f := by
    refine ⟨fun a b hab => Subtype.ext (h.g_inj (by rw [← hg'v, ← hg'v, hab])), h.f_inj,
      fun y => by rw [hHev]; exact hevg y, fun x hxx => ?_, hHrf, hHco, hHsc, hHro, hHcta, hHclu,
      fun a => by rw [hHsp, h.space, hP.2.2.2.2.1], fun a => by rw [hHho, h.home, hP.2.2.2.2.2.1],
      by rw [hHan, h.answer, hP.2.2.2.2.2.2], h.host⟩
    have hx1 : ∀ e, g e ≠ x.1 := fun e he => by
      have hDe : D e := (hD e).1 (by rw [he]; exact x.2)
      exact hxx ⟨e, hDe⟩ (Subtype.ext ((hg'v _).trans he))
    obtain ⟨l, v, hev, hl, hu⟩ := h.other x.1 hx1
    refine ⟨l, v, by rw [hHev, hev', hev]; rfl, hl, fun y hy => Subtype.ext (hu y.1 ?_)⟩
    have hfp : G'.fp y.1 = H'.fp y := fp_mapE (by rw [hHev]; exact (hevv y).symm)
    unfold Exec.In at hy ⊢
    rw [hfp]; exact hy
  have hP' : G'.RestrictsTo D' H' :=
    ⟨fun x => by rw [hHev]; exact hevv x, hHro.trans (hP.2.1.trans h.ro.symm),
      hHcta.trans (hP.2.2.1.trans h.cta.symm), hHclu.trans (hP.2.2.2.1.trans h.clu.symm), hHsp, hHho, hHan⟩
  refine ⟨fun e' hi => ?_, ⟨h.holds_g hD hr, fun e' ht => ?_⟩, fun u' e' hd hu => ?_,
    ⟨g e₅, (h.isThread_g e₅).2 h₅t, fun hd => h₅d ((hD e₅).1 hd)⟩, ?_, H', hP', hE.admitted hA, fun b' hb' hR => ?_⟩
  · rcases img_or g e' with ⟨e, rfl⟩ | hx'
    · exact (hD e).2 (h₁ e ((h.isInit_g e).1 hi))
    · exact hx _ hx'
  · obtain ⟨e, rfl⟩ := h.of_thread ht
    rw [hD, h₂ e ((h.isThread_g e).1 ht), h.cluOf_g, h.keptBack_g hD]
    refine or_congr_left (and_congr_right fun _ => ⟨?_, ?_⟩)
    · rintro ⟨b, hb, hbe⟩
      exact ⟨g b, (h.waitsAt_g hD b).2 hb, hbe.imp (congrArg g) (iff_g h.g_inj h.po_iff b e).2⟩
    · rintro ⟨b', hb', hbe⟩
      obtain ⟨b, rfl⟩ := h.of_thread hb'.thread
      exact ⟨b, (h.waitsAt_g hD b).1 hb', hbe.imp (h.g_inj ·) (iff_g h.g_inj h.po_iff b e).1⟩
  · rcases img_or g u' with ⟨u, rfl⟩ | hx'
    · rw [h.unitOf_g] at hu
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hu
      exact (hD u).2 (h₃ u e ((hD e).1 hd) he)
    · exact hx _ hx'
  · intro a' e' hd he heq
    obtain ⟨e, rfl⟩ := h.grant_image he
    obtain ⟨a, rfl⟩ := h.grant_image (show (G'.grant? a').isSome by
      simpa using (show ((G'.grant? a').map Prod.fst).isSome by rw [heq]; simpa using he))
    rw [h.grant_g] at he
    rw [h.grant_g, h.grant_g] at heq
    exact (hD a).2 (htogether a e ((hD e).1 hd) he heq)
  · obtain ⟨b, rfl⟩ := h.of_thread hb'.thread
    have test := hw b ((h.waitsAt_g hD b).1 hb') (h.cluOf_g b ▸ hR)
    unfold Blocked at test ⊢
    rw [h.grant_g]
    cases hg : G.grant? b <;> rw [hg] at test
    · obtain ⟨ne, v, hv, hans⟩ := test
      refine ⟨by simpa [h.fp_g] using ne, v, ?_, ?_⟩
      · simp only [h.fp_g]
        exact (hE.returns_iff (hE.last_iff (h.in_g_iff b)) _ _).2 hv
      · rw [h.acc_g]
        cases hc : G.acc? b with
        | none => rw [hc] at hans; cases hans
        | some a => rw [hc] at hans; simpa [Op.withVal_mapR, Op.answers_mapR] using hans
    · rename_i key
      obtain ⟨xs, members, values, no⟩ := test
      refine ⟨xs.map (fun y => (g y.1, y.2)), ?_, ?_, ?_⟩
      · intro e
        rw [List.map_map]
        constructor
        · intro hmem
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmem
          change (G'.grant? (g x.1)).map Prod.fst = some key.1
          rw [h.grant_g]
          exact (members _).mp (List.mem_map.mpr ⟨x,hx,rfl⟩)
        · intro he
          obtain ⟨a,rfl⟩ := h.grant_image (by simpa using congrArg Option.isSome he : (G'.grant? e).isSome)
          rw [h.grant_g] at he
          obtain ⟨x,hx,hxa⟩ := List.mem_map.mp ((members a).mpr he)
          exact List.mem_map.mpr ⟨x,hx,congrArg g hxa⟩
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        obtain ⟨⟨w,l,last⟩,ret⟩ := values y hy
        simp only [h.fp_g]
        exact ⟨⟨g' w,f l,(hE.last_iff (h.in_g_iff y.1) _ _).2 ⟨w,l,rfl,rfl,last⟩⟩,
          (hE.returns_iff (hE.last_iff (h.in_g_iff y.1)) _ _).2 ret⟩
      · rw [List.map_map]
        exact no

end Ext

end Exec

end Lachesis
