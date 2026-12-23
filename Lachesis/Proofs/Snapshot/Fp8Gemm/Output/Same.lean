import Proofs.Snapshot.Fp8Gemm.Output.Origin
import Proofs.Snapshot.Fp8Gemm.Output.Staging
import Proofs.Snapshot.Fp8Gemm.Output.Ship

/-! # The lanes that ship a strip read one number

The epilogue's first 32 lanes each issue the same copy of a strip. A byte of the strip is stored before all of these
copies or after all of them, by the uses of barrier 1. So they take it from one store: of two stores that both come before
both copies, each copy would read the later. -/
namespace Lachesis.Gemm.Output
open Front Project Flow Named Traffic

section
variable {I : Ids} [I.One] {E : Type} {X : Exec I E}

/-- Two reads of one footprint that take each byte from the same write of a number return the same number. -/
theorem same_number (ad : X.Admitted) {x y : E} (rx : X.Reads x) (ry : X.Reads y) (fp : X.fp x = X.fp y)
    (wide : ∀ l ∈ X.fp x, (X.space l).bits = 8) (one : ∀ z z' l, X.rf z l x → X.rf z' l y → z = z')
    (data : ∀ z l, X.rf z l x → ∃ m, X.wv z = .num m) : ∃ m, X.rv x = .num m ∧ X.rv y = .num m := by
  have both {i : Nat} {l : I.Loc} (at_ : (X.fp x)[i]? = some l) : ∃ z, X.rf z l x ∧ X.rf z l y := by
    have mem := List.mem_of_getElem? at_
    obtain ⟨z,hz⟩ := ad.wf.rf_total x l rx mem
    obtain ⟨z',hz'⟩ := ad.wf.rf_total y l ry (show l ∈ X.fp y from fp ▸ mem)
    exact ⟨z,hz,one _ _ _ hz hz' ▸ hz'⟩
  have number {r : E} (reads : X.Reads r) (d : ∀ z l, X.rf z l r → ∃ m, X.wv z = .num m) (eq : X.fp r = X.fp x) :
      ∃ n, X.rv r = .num n ∧ n < 2^(8*(X.fp x).length) ∧ ∀ z l, X.rf z l r → (X.wv z).obj = false ∧ ∀ i j v, (X.fp x)[i]? = some l →
        (X.fp z)[j]? = some l → (X.wv z).part 8 j = some v → (X.rv r).part 8 i = some v := by
    rcases ad.wf.rv_wf r reads with ⟨obj,z,l,rf,val⟩|⟨⟨n,hn,lt⟩,parts⟩
    · obtain ⟨m,hm⟩ := d z l rf
      rw [val,hm] at obj; cases obj
    rw [eq] at lt parts
    refine ⟨n,hn,?_,fun z l rf => ⟨(parts z l rf).1,fun i j v hi hj hv => ?_⟩⟩
    · rwa [List.map_congr_left wide,List.map_const',List.sum_replicate_nat,Nat.mul_comm] at lt
    have := (parts z l rf).2 i j v hi hj
    rw [wide l (List.mem_of_getElem? hi)] at this
    exact this hv
  obtain ⟨n,hn,lt,parts⟩ := number rx data rfl
  obtain ⟨n',hn',lt',parts'⟩ := number ry (fun z l rf => by
    obtain ⟨z',rf'⟩ := ad.wf.rf_total x l rx (show l ∈ X.fp x from fp ▸ (ad.wf.rf_wf _ _ _ rf).2.2.2)
    exact one _ _ _ rf' rf ▸ data z' l rf') fp.symm
  refine ⟨n,hn,hn'.trans (congrArg _ (num_eq_of_parts lt' lt fun i hi => ?_))⟩
  have at_ := List.getElem?_eq_getElem hi
  obtain ⟨z,rf,rf'⟩ := both at_
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp (ad.wf.rf_wf _ _ _ rf).2.2.1
  obtain ⟨m,hm⟩ := data z _ rf
  have a := (parts z _ rf).2 i j _ at_ hj (by rw [hm]; rfl)
  have b := (parts' z _ rf').2 i j _ at_ hj (by rw [hm]; rfl)
  rw [hn] at a
  rw [hn'] at b
  exact Option.some.inj (b.trans a.symm)

end

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {v : View h runs G}
  {t t' : Thread ℓ} {i i' j s : Nat} {x y z z' : E} (w : Whole v)
include w

/-- What a copy reads was stored before it, by the uses of barrier 1. -/
theorem Whole.fed (hx : Shipping v x t i s) (lo : strip s ≤ j) (hi : j < strip s + 8192) (rf : G.rf z (octet t.1 j) x) :
    ∃ t₁ i₁ cl off n, cl < 4 ∧ t₁.1 = t.1 ∧ Stored v z t₁ i₁ (storePC s + cl) off n ∧ used runs t₁ i₁ < used runs t i := by
  have small := hx.small
  have range : 512 ≤ j ∧ j < 33792 := by unfold strip at lo hi; omega
  obtain ⟨wz,_,az,_⟩ := v.admitted.wf.rf_wf _ _ _ rf
  have nz : ¬G.IsInit z := by
    rintro ⟨l,val,ez⟩
    refine w.staged_fed range.1 range.2 rf ?_
    simp only [Exec.In,Exec.fp,ez,List.mem_singleton] at az
    subst l
    rw [Exec.wv,ez]
    exact v.index.part.events.initial_value ez
  obtain ⟨t₁,i₁,q,off,n,same,l,r,sz⟩ := stored v wz nz az range.1 range.2
  have same : t₁.1 = t.1 := Fin.ext same
  obtain ⟨cl,hc,rfl⟩ : ∃ cl < 4, q = storePC s + cl := by
    rcases store_of sz.site l r with ⟨_,g,_⟩|⟨s',hs,cl,hc,eq,g,g',_⟩ <;> unfold strip at *
    · omega
    obtain rfl : s' = s := by omega
    exact ⟨cl,hc,eq⟩
  refine ⟨t₁,i₁,cl,off,n,hc,same,sz,?_⟩
  have facts := sites_of (vec ℓ) s small cl hc
  by_contra! ge
  rcases ge.eq_or_lt with eq|gt
  · have := (w.same_stage sz.live hx.live eq.symm (by rw [sz.pc,facts.2.1]; exact (stages (vec ℓ) _ facts.1).1) (by
      rw [hx.pc,facts.2.2.2.1]; cases vec ℓ <;> simp [uses] <;> omega)).2
    rw [sz.pc,hx.pc,facts.2.1,facts.2.2.1,facts.2.2.2.1] at this
    omega
  obtain ⟨_,_,_,ex,_⟩ := hx.ev
  exact v.admitted.not_cause_rf rf (by rintro ⟨_,_,_,_,_,no⟩; rw [ex] at no; cases no)
    (w.after_copy hx sz same.symm hx.epilogue (w.stores sz) hc rfl gt)

/-- **Copies of one strip after as many uses of barrier 1 read each byte from one store.** -/
theorem Whole.one_source (hx : Shipping v x t i s) (hy : Shipping v y t' i' s) (cta : t.1 = t'.1) (turn : used runs t i = used runs t' i')
    {l : Loc} (rf : G.rf z l x) (rf' : G.rf z' l y) : z = z' ∧ ∃ m, G.wv z = .num m := by
  obtain ⟨f,ls,val,ex,_,inside⟩ := hx.ev
  obtain ⟨f',ls',val',ey,_⟩ := hy.ev
  have mem : l ∈ ls := by have := (v.admitted.wf.rf_wf _ _ _ rf).2.2.2; simpa only [Exec.In,Exec.fp,ex] using this
  obtain ⟨j,rfl,lo,hi⟩ := inside l mem
  obtain ⟨t₁,i₁,cl,off,n,hc,one,sz,lt⟩ := w.fed hx lo hi rf
  obtain ⟨t₂,i₂,cl',off',n',hc',two,sz',lt'⟩ := w.fed hy lo hi (cta ▸ rf')
  have octets {z : E} {t₁ : Thread ℓ} {i₁ q off n : Nat} (sz : Stored v z t₁ i₁ q off n) : ∀ l, G.In z l → ∃ m, l = octet t₁.1 m := by
    intro l hl
    obtain ⟨_,_,ez⟩ := sz.ev
    obtain ⟨o,cell⟩ := w.element sz.live (sz.pc ▸ sz.site)
    obtain ⟨m,_,rfl⟩ := cell ez
    simp only [Exec.In,Exec.fp,ez,Ev.fp] at hl
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hl
    exact ⟨_,rfl⟩
  have write {z : E} {t₁ : Thread ℓ} {i₁ q off n : Nat} (sz : Stored v z t₁ i₁ q off n) : G.Writes z ∧ z ≠ x ∧ z ≠ y ∧ ∃ m, G.wv z = .num m := by
    obtain ⟨_,_,ez⟩ := sz.ev
    exact ⟨by simp [Exec.Writes,Exec.acc?,ez,Op.mapR,Op.writes],(by rintro rfl; rw [ez] at ex; cases ex),
      (by rintro rfl; rw [ez] at ey; cases ey),_,by simp [Exec.wv,Exec.acc?,ez,Op.mapR]; rfl⟩
  obtain ⟨wz,nx,ny,num⟩ := write sz
  obtain ⟨wz',nx',ny',-⟩ := write sz'
  refine ⟨?_,num⟩
  by_contra ne
  have az := (v.admitted.wf.rf_wf _ _ _ rf).2.2.1
  have az' := (v.admitted.wf.rf_wf _ _ _ rf').2.2.1
  exact v.admitted.co_cycle
    (v.admitted.co_of_cause_rf rf' (by rintro ⟨_,_,_,_,_,no⟩; rw [ey] at no; cases no) wz az ne ny
      (w.before_copy sz hy (one.trans cta) (w.stores sz) hy.epilogue hc rfl (octets sz) (turn ▸ lt)))
    (v.admitted.co_of_cause_rf rf (by rintro ⟨_,_,_,_,_,no⟩; rw [ex] at no; cases no) wz' az' (Ne.symm ne) nx'
      (w.before_copy sz' hx (two.trans cta.symm) (w.stores sz') hx.epilogue hc' rfl (octets sz') (turn ▸ lt')))

section
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000
omit w in
theorem copy_lines : (List.range 4).all (fun s =>
    match program.body[shipPC s]? with | some (none,.cpBulk (.sp .global) _ _ _ _ _ _ _) => true | _ => false) = true := by by_reduction
end

/-- **A strip's copy at its line**: the map's pairs, the read and the write. -/
theorem Whole.shipment (hs : s < 4) (live : i < (runs t).length) (pc : ((v.run t).st i).pc = shipPC s) :
    ∃ (rd wr f : E) (ps : List (Option Nat × Nat)) (ls ld : List Loc), v.name wr = .unit t i 0 1 ∧ Shipping v rd t i s ∧ G.fp rd = ls ∧
      G.ev wr = .unit f ⟨ld,.copy rd⟩ ∧
      (output c (M ℓ) (N ℓ)).bytes ([.reg (column s),.reg 1040,.reg 235].map fun x' => toInt 32 (((v.run t).st i).num (ℓ.env program t.1 t.2) x'))
        (base (ℓ.clusters.rank t.1) (strip s)) = some ps ∧
      (ps.filterMap fun p => p.1.map fun _ => p.2).mapM ((ℓ.env program t.1 t.2).locate (.sp .shared) 1) = some ls ∧
      (ps.filterMap (·.1)).mapM ((ℓ.env program t.1 t.2).locate (.sp .global) 1) = some ld := by
  have form := List.all_eq_true.mp copy_lines s (List.mem_range.mpr hs)
  split at form <;> try contradiction
  rename_i site
  rw [← pc] at site
  obtain ⟨s',hs',hp,ps,ls,ld,val,out,bytes,hls,hld⟩ := ship h (v.run t) (v.start t) live.le site (w.record live site)
  obtain rfl : s = s' := by
    have := pc.symm.trans hp
    clear * - this hs hs'
    interval_cases s <;> interval_cases s' <;> first | rfl | (simp [shipPC] at this)
  have record : (runs t)[i]? = some (storeRec ls ld val) := by rw [List.getElem?_eq_getElem live,out]
  obtain ⟨rd,nr⟩ := w.total (.unit t i 0 0) (by simp [Prog.evAt,record,storeRec])
  obtain ⟨wr,nw⟩ := w.total (.unit t i 0 1) (by simp [Prog.evAt,record,storeRec])
  obtain ⟨f₁,x₁,e₁,n₁,eq₁⟩ := Prog.unit_ev v.index.atName nr record rfl
  obtain ⟨f₂,x₂,e₂,n₂,eq₂⟩ := Prog.unit_ev v.index.atName nw record rfl
  obtain rfl := Access.mapR_read eq₁
  obtain ⟨rd',rfl,same⟩ := Access.mapR_copy eq₂
  obtain rfl : rd' = rd := v.index.inj (same.trans nr.symm)
  obtain ⟨f',nf,hf'⟩ := w.event (t := t) (i := i) (k := 0) (m := 0) (ev := .issue .bulkGroup) (by rw [ownAt,record]; rfl)
  obtain rfl : f₁ = f' := v.index.inj (n₁.trans nf.symm)
  exact ⟨rd',wr,f₂,ps,ls,ld,nw,⟨hs,pc,live,f₁,ls,val,e₁,hf',fun l mem => taken (t := t.2) h hs bytes hls mem⟩,by rw [Exec.fp,e₁],e₂,bytes,hls,hld⟩

omit w in
/-- The lanes of a CTA find shared and global memory alike. -/
theorem one_memory (cta : t.1 = t'.1) {sp : Space} (hs : sp = .shared ∨ sp = .global) :
    (ℓ.env program t'.1 t'.2).locate (.sp sp) = (ℓ.env program t.1 t.2).locate (.sp sp) := by
  funext al n
  rw [cta]
  rcases hs with rfl|rfl <;> simp only [KLaunch.env,Front.threadEnv,KLaunch.locate,Vars.locateIn]
  · rw [Vars.locate_shared_tid _ _ t'.2 t.2]
  rw [Vars.locate_nonshared _ (by decide) (by decide) _ t'.2 t'.1 t.2]

end Lachesis.Gemm.Output
