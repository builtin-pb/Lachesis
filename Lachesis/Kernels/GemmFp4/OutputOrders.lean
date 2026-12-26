import Kernels.GemmFp4.StageBar
/-! # Proxy fences order stores and copies of staging buffers in both directions -/
namespace Lachesis.GemmFp4.Stage
open Front Static Warp Exec Stall
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {e f g w : E}
  {u i n m : Nat} {t : Thread ℓ} {c i' V V' c' o : Nat} {name : E → Name (Thread ℓ) Loc}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)
  (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))
  (inj : Function.Injective name)

  {p p' : Spot} {j k q q' : Nat} {r r' : StepOut Loc}
  {s t' : Thread ℓ} {x y z : E} {l : Loc} {ls ld : List Loc}
  (cover : ∀ v, ((ℓ.prog text.program).evAt runs v).isSome → ∃ e, name e = v)

theorem ord (po : X.po x y) (a : X.tcgen05 x = false) (b : X.tcgen05 y = false) : X.BasePath x y := (Exec.CausalPo.ordinary po a b).base

/-! ## A store and a copy -/

include hx in
theorem Taken.proxies (K : Taken X runs name t V m g x y ls ld) : X.proxy x = .async ∧ X.obj x = false ∧ X.issueOf x = some g ∧ X.asyncOp g = some .bulkGroup ∧
    (X.operand? x).isSome ∧ X.tcgen05 g = false ∧ ∀ l, X.In x l → ∃ j < 8192, l = octet t.1 (stagedAt (V % 4) + j) := by
  obtain ⟨z,ev⟩ := K.read
  have op : X.asyncOp g = some .bulkGroup := by rw [Exec.asyncOp,K.issue]
  refine ⟨Exec.proxy_async ev rfl op rfl (fun l hl => ?_) (by simp [Op.operand?]),by rw [Exec.obj,Exec.acc?,ev]; rfl,by rw [Exec.issueOf,ev],op,
    by simp [Exec.operand?,Exec.acc?,ev,Op.operand?],by rw [Exec.tcgen05,K.issue]; rfl,fun l hl => K.stage l (by rwa [Exec.In,Exec.fp,ev] at hl)⟩
  obtain ⟨j,_,rfl⟩ := K.stage l hl
  rw [(octet_home hx _ _).1]; decide

theorem Kept.place (K : Kept X runs name s V c i m x) : ∃ q r, q ∈ rows ∧ rows[c]? = some q ∧ c < 4 ∧ Did runs s (strips V q) m r := by
  obtain ⟨q,r,hq,D⟩ := K.did
  exact ⟨q,r,List.mem_of_getElem? hq,hq,(List.getElem?_eq_some_iff.mp hq).1,D⟩

theorem Kept.facts (K : Kept X runs name s V c i m x) : X.Writes x ∧ ¬X.IsInit x ∧ X.operand? x = none ∧ ¬X.Reads x ∧ X.proxy x = .generic ∧ X.tcgen05 x = false ∧ X.wv x ≠ .leftover ∧
    ∀ l, X.In x l ↔ ∃ j < 4, l = octet s.1 (rowAt V s.2.val c + 4*i + j) := by
  obtain ⟨n,ev⟩ := K.ev
  refine ⟨by rw [Exec.Writes,Exec.acc?,ev]; rfl,by simp [Exec.IsInit,ev],by rw [Exec.operand?,Exec.acc?,ev];rfl,by simp [Exec.Reads,Exec.acc?,ev,Op.reads,Op.mapR],by rw [Exec.proxy,ev],
    by rw [Exec.tcgen05,ev],by simp [Exec.wv,Exec.acc?,ev,Op.mapR],fun l => ?_⟩
  rw [Exec.In,Exec.fp,ev]; exact mem_bytes

theorem rows_before {q : Nat} (h : q ∈ rows) : q < 818 := by revert q; decide

include hx
/-- The CTA's proxy fence is one of the copies' reads of its strips. -/
theorem Taken.fence (K : Taken X runs name t V m g x y ls ld) {s : Thread ℓ} (cta : s.1.val = t.1.val) {f : E}
    (hf : X.ev f = .own s (s,k) 0 (.fence (.proxy (.sp .shared)))) : X.ProxyFence f f x := by
  obtain ⟨px,_,_,_,_,_,at_⟩ := K.proxies hx
  obtain ⟨_,ev⟩ := K.read
  have own : X.ctaOf f = s.1.val := hx.own_cta hf
  refine ⟨List.mem_cons_of_mem _ (List.mem_singleton.mpr ?_),?_⟩
  · rw [own,Exec.originCta,ev]; exact cta.trans (hx.own_cta K.issue).symm
  rw [hf]
  refine ⟨rfl,px,fun l hl => ?_⟩
  obtain ⟨j,_,rfl⟩ := at_ l hl
  exact ⟨(octet_home hx _ _).1,fun _ => (octet_home hx _ _).2.trans (cta.symm.trans own.symm)⟩

include a h hr ad named cover
/-- **A stored strip reaches its copies, and those of later strips.** -/
theorem Kept.taken (K : Kept X runs name s V c i n x) (C : Taken X runs name t V' m g y z ls ld) (cta : s.1.val = t.1.val) (le : V ≤ V') : X.Cause x y := by
  obtain ⟨q,r,hq,_,_,D⟩ := K.place
  obtain ⟨r',D'⟩ := C.did
  have low : kind t < 4 := by have := C.first; omega
  have hV : V < 8 * turns ℓ (pair t) := by have := C.inside; omega
  obtain ⟨m₁,r₁,m₂,ar,w,ea,ew,D₁,lt₂,ha,hw,ta,tw,path⟩ := D'.crossed a h hr hx ad hV low K.low cta (.inl rfl) (by omega)
  obtain ⟨m₃,r₃,D₃⟩ := D₁.strip a h hr hx ad (V := V) (p := 818) K.inside K.low (by decide) (fun no => absurd no (by decide)) (.inr ⟨rfl,by decide⟩)
  obtain ⟨f,_,hf⟩ := D₃.fence named cover (o := .proxy (.sp .shared)) fun _ => rfl
  obtain ⟨_,ev⟩ := K.ev
  obtain ⟨_,_,_,_,px,tx,_,at_⟩ := K.facts
  obtain ⟨py,oy,iy,_,_,tg,_⟩ := C.proxies hx
  have tf : X.tcgen05 f = false := by rw [Exec.tcgen05,hf]
  have crosses := ord (D.after hx D₃ (strips_lt (.inr ⟨rfl,rows_before hq⟩)) ev hf) tx tf
  have tail : X.BasePath f g := (ord (D₃.after hx D₁ (strips_lt (.inr ⟨rfl,by decide⟩)) hf ha) tf ta).trans
    (path.trans (ord (hx.upTo.order hw C.issue (.inl lt₂)) tw tg))
  have ne : X.proxy x ≠ X.proxy y := by rw [px,py]; decide
  exact .inl (.cross (fun e => ne (e ▸ rfl)) crosses.reach (.inl px) (.inr (C.fence hx cta hf)) (tail.trans (Exec.IssueEdge.base ⟨oy,iy⟩)))

/-- **A copy has read its strip before the stage is stored again.** -/
theorem Taken.kept (C : Taken X runs name t V m g x y ls ld) (K : Kept X runs name s V' c i n z) (cta : t.1.val = s.1.val) (lt : V + 4 ≤ V') : X.Cause x z := by
  obtain ⟨q,r,hq,_,_,D⟩ := K.place
  obtain ⟨r',D'⟩ := C.did
  have low : kind t < 4 := by have := C.first; omega
  have hV : V + 3 < 8 * turns ℓ (pair s) := by have := K.inside; omega
  have hV' : V + 3 < 8 * turns ℓ (pair t) := by rw [pair_of cta]; exact hV
  obtain ⟨m₁,r₁,m₂,ar,w,ea,ew,D₁,lt₂,ha,hw,ta,tw,path⟩ := D.crossed a h hr hx ad hV K.low low cta (.inr rfl) (.inl (by omega))
  obtain ⟨m₃,r₃,D₃⟩ := D₁.strip a h hr hx ad (V := V+3) (p := 833) hV' low (by decide) (fun _ => C.first) (.inr ⟨rfl,by decide⟩)
  obtain ⟨m₄,r₄,D₄⟩ := D₁.strip a h hr hx ad (V := V+3) (p := 832) hV' low (by decide) (fun _ => C.first) (.inr ⟨rfl,by decide⟩)
  obtain ⟨f,_,hf⟩ := D₃.fence named cover (o := .proxy (.sp .shared)) fun _ => rfl
  obtain ⟨b,hb⟩ := D₄.wait832 named cover
  have commit (j : Nat) (hj : j < 4) : ∃ k r e, Did runs t (strips (V+j) 831) k r ∧ X.ev e = .own t (t,k) 0 (.commitGroup true) := by
    obtain ⟨k,r,D⟩ := D₁.strip a h hr hx ad (V := V+j) (p := 831) (by omega) low (by decide) (fun _ => C.first) (by omega)
    obtain ⟨e,he⟩ := D.commit831 named cover
    exact ⟨k,r,e,D,he⟩
  obtain ⟨_,_,e0,E0,h0⟩ := commit 0 (by decide)
  obtain ⟨_,_,e1,E1,h1⟩ := commit 1 (by decide)
  obtain ⟨_,_,e2,E2,h2⟩ := commit 2 (by decide)
  obtain ⟨_,_,e3,E3,h3⟩ := commit 3 (by decide)
  have groups : X.CommitsBetween true g b 4 := ⟨e0,D'.after hx E0 (strips_lt (.inr ⟨rfl,by decide⟩)) C.issue h0,⟨_,_,_,h0⟩,
    e1,E0.after hx E1 (strips_lt (.inl (by omega))) h0 h1,⟨_,_,_,h1⟩,e2,E1.after hx E2 (strips_lt (.inl (by omega))) h1 h2,⟨_,_,_,h2⟩,
    e3,E2.after hx E3 (strips_lt (.inl (by omega))) h2 h3,⟨_,_,_,h3⟩,E3.after hx D₄ (strips_lt (.inr ⟨rfl,by decide⟩)) h3 hb⟩
  obtain ⟨px,ox,ix,op,opd,_,inside⟩ := C.proxies hx
  have done : X.CompletedBy x b := ⟨ox,.inr ⟨g,.bulkGroup,⟨ix,op⟩,by rw [Exec.TrackedByArm,hb]; exact ⟨.inl rfl,groups,opd⟩⟩⟩
  obtain ⟨_,ev⟩ := K.ev
  obtain ⟨_,_,_,_,pz,tz,_,_⟩ := K.facts
  have tf : X.tcgen05 f = false := by rw [Exec.tcgen05,hf]
  have tb : X.tcgen05 b = false := by rw [Exec.tcgen05,hb]
  have first := ord (D₄.after hx D₃ (strips_lt (.inr ⟨rfl,by decide⟩)) hb hf) tb tf
  have tail : X.BasePath f z := (ord (D₃.after hx D₁ (strips_lt (.inr ⟨rfl,by decide⟩)) hf ha) tf ta).trans
    (path.trans (ord (hx.upTo.order hw ev (.inl lt₂)) tw tz))
  have ne : X.proxy x ≠ X.proxy z := by rw [px,pz]; decide
  exact .inl (.cross (fun e => ne (e ▸ rfl)) (done.reach.path first) (.inr (.inl (C.fence hx rfl hf))) (.inl pz) tail)


end Lachesis.GemmFp4.Stage
#print axioms Lachesis.GemmFp4.Stage.Taken.kept
