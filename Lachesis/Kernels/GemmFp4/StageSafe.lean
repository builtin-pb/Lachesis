import Kernels.GemmFp4.OutputOrders
import Kernels.GemmFp4.Refilled

/-! # Every staging byte comes from its own strip -/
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

/-! ## The stores of a byte -/

/-- A row's byte: which lane stores it and by which word of which line. -/
theorem cell_eq {V V' a a' c c' i i' j j' : Nat} (hc : c < 4) (hc' : c' < 4) (hi : i < 4) (hi' : i' < 4) (hj : j < 4) (hj' : j' < 4) (ha : a < 128) (ha' : a' < 128)
    (e : rowAt V a c + 4*i + j = rowAt V' a' c' + 4*i' + j') : V % 4 = V' % 4 ∧ a = a' ∧ c = c' ∧ i = i' := by
  have d := chunk (tid := a) hc
  have d' := chunk (tid := a') hc'
  unfold rowAt stagedAt at e
  have : V % 4 = V' % 4 ∧ a = a' ∧ c ^^^ (a / 2 % 4) = c' ^^^ (a' / 2 % 4) ∧ i = i' := by omega
  obtain ⟨h1,rfl,h3,h4⟩ := this
  exact ⟨h1,rfl,by rw [← Nat.xor_xor_cancel_right c (a/2%4),h3,Nat.xor_xor_cancel_right],h4⟩

/-- Two stores of one byte are one lane's, at the same line and word. -/
theorem Kept.lane (h : Contract ℓ text.program) (K : Kept X runs name s V c i m x) (K' : Kept X runs name t V' c' i' n y) (inX : X.In x (octet u o)) (inY : X.In y (octet u o)) :
    s = t ∧ c = c' ∧ i = i' ∧ V % 4 = V' % 4 := by
  obtain ⟨_,_,_,_,_,_,_,ax⟩ := K.facts
  obtain ⟨_,_,_,_,_,_,_,ay⟩ := K'.facts
  obtain ⟨j,hj,e⟩ := (ax _).mp inX
  obtain ⟨j',hj',e'⟩ := (ay _).mp inY
  obtain ⟨a,b⟩ := octet_inj.mp e
  obtain ⟨a',b'⟩ := octet_inj.mp e'
  obtain ⟨_,_,_,_,hc,_⟩ := K.place
  obtain ⟨_,_,_,_,hc',_⟩ := K'.place
  obtain ⟨h1,h2,h3,h4⟩ := cell_eq hc hc' K.word K'.word hj hj' (low_warp h K.low) (low_warp h K'.low) (b.symm.trans b')
  exact ⟨Prod.ext (Fin.ext (a.symm.trans a')) (Fin.ext h2),h3,h4,h1⟩

include inj in
/-- Stores of one byte in one strip are one event. -/
theorem Kept.one (h : Contract ℓ text.program) (K : Kept X runs name s V c i m x) (K' : Kept X runs name t V c' i' n y) (inX : X.In x (octet u o)) (inY : X.In y (octet u o)) : x = y := by
  obtain ⟨rfl,rfl,rfl,_⟩ := K.lane h K' inX inY
  obtain ⟨_,_,_,hq,_,D⟩ := K.place
  obtain ⟨_,_,_,hq',_,D'⟩ := K'.place
  obtain rfl := Option.some.inj (hq.symm.trans hq')
  obtain ⟨rfl,_⟩ := D.same D'
  exact inj (K.name.trans K'.name.symm)

include hx ad in
/-- Stores of one byte in different strips come in their order. -/
theorem Kept.after (h : Contract ℓ text.program) (K : Kept X runs name s V c i m x) (K' : Kept X runs name t V' c' i' n y) (inX : X.In x (octet u o)) (inY : X.In y (octet u o)) (lt : V < V') : X.Cause x y := by
  obtain ⟨rfl,_,_,_⟩ := K.lane h K' inX inY
  obtain ⟨_,_,_,_,_,D⟩ := K.place
  obtain ⟨_,_,_,_,_,D'⟩ := K'.place
  obtain ⟨_,ex⟩ := K.ev
  obtain ⟨_,ey⟩ := K'.ev
  obtain ⟨_,_,_,_,px,tx,_,_⟩ := K.facts
  obtain ⟨_,_,_,_,py,ty,_,_⟩ := K'.facts
  exact ad.base_cause (ord (D.after hx D' (strips_lt (.inl lt)) ex ey) tx ty) px py

/-! ## What a copy reads -/

include a h hr hx ad named cover in
/-- **Each byte that a copy ships was stored in its strip.** -/
theorem Taken.stored (C : Taken X runs name t V m g x y ls ld) (at_ : X.In x (octet u o)) :
    ∃ s c i n z, Kept X runs name s V c i n z ∧ X.In z (octet u o) ∧ s.1.val = t.1.val := by
  obtain ⟨_,_,_,_,_,_,inside⟩ := C.proxies hx
  obtain ⟨j,hj,e⟩ := inside _ at_
  obtain ⟨rfl,rfl⟩ := octet_inj.mp e
  have low : kind t < 4 := by have := C.first; omega
  have tid : j / 64 < ℓ.nthreads := by have := h.threads; omega
  let s : Thread ℓ := (t.1,⟨j/64,tid⟩)
  have ks : kind s < 4 := by unfold kind; change (if j/64/32 = 4 ∨ j/64/32 = 5 then j/64/32 else if j/64/32 = 0 then 0 else 1) < 4; split_ifs <;> omega
  let c := (j % 64 / 16) ^^^ (j / 64 / 2 % 4)
  have hc : c < 4 := chunk (by omega)
  have back : c ^^^ (j / 64 / 2 % 4) = j % 64 / 16 := Nat.xor_xor_cancel_right _ _
  obtain ⟨r,D⟩ := C.did
  obtain ⟨m₁,r₁,_,_,_,_,_,D₁,_⟩ := D.crossed (s := s) a h hr hx ad C.inside low ks rfl (.inl rfl) (.inr ⟨rfl,by decide⟩)
  obtain ⟨q,hq⟩ : ∃ q, rows[c]? = some q := ⟨_,List.getElem?_eq_getElem hc⟩
  have mem := List.mem_of_getElem? hq
  have hV : V < 8 * turns ℓ (pair s) := C.inside
  obtain ⟨n,r₂,D₂⟩ := D₁.strip a h hr hx ad (V := V) (p := q) hV ks (List.mem_append_left _ mem)
    (fun no => absurd no ((by decide : ∀ q ∈ rows, q ∉ shipping) q mem)) (.inr ⟨rfl,(rows_before mem).trans (by decide)⟩)
  obtain ⟨f,rfl⟩ := D₂.stored h hq
  have word : j % 16 / 4 < 4 := by omega
  obtain ⟨z,nm,ev⟩ := D₂.own named cover (k := 0) (j := j % 16 / 4) (x := .acc ⟨bytes s.1 (rowAt V s.2.val c + 4*(j%16/4)) 4,.write .weak (f (j%16/4))⟩)
    (by simp [List.getElem?_range word])
  have K : Kept X runs name s V c (j%16/4) n z := ⟨hV,ks,word,⟨_,_,hq,D₂⟩,nm,_,ev⟩
  refine ⟨s,c,_,n,z,K,?_,rfl⟩
  obtain ⟨_,_,_,_,_,_,_,az⟩ := K.facts
  refine (az _).mpr ⟨j%4,Nat.mod_lt _ (by decide),octet_inj.mpr ⟨rfl,?_⟩⟩
  change _ = stagedAt (V%4) + 64 * (j/64) + 16 * (c ^^^ (j / 64 / 2 % 4)) + 4*(j%16/4) + j%4
  rw [back]; omega

/-! ## The stages are settled -/

/-- The byte that a store reaches, and one that a copy reads, lie in the stage of their strip, in the CTA of their thread. -/
theorem Kept.at_ (h : Contract ℓ text.program) (K : Kept X runs name s V c i m x) (inX : X.In x (octet u o)) : s.1.val = u ∧ stagedAt (V % 4) ≤ o ∧ o < stagedAt (V % 4) + 8192 := by
  obtain ⟨_,_,_,_,_,_,_,inside⟩ := K.facts
  obtain ⟨j,hj,e⟩ := (inside _).mp inX
  obtain ⟨_,_,_,_,hc,_⟩ := K.place
  have := rowAt_in (V := V) hc (low_warp h K.low); have := octet_inj.mp e; have := K.word; omega

include hx
theorem Taken.at_ (C : Taken X runs name t V m g x y ls ld) (inX : X.In x (octet u o)) : t.1.val = u ∧ stagedAt (V % 4) ≤ o ∧ o < stagedAt (V % 4) + 8192 := by
  obtain ⟨_,_,_,_,_,_,inside⟩ := C.proxies hx
  obtain ⟨j,hj,e⟩ := inside _ inX
  have := octet_inj.mp e; omega

include a h hr ad named inj cover
/-- **A staging byte is refilled every four strips**: the strips number its stores and the copies that read it. -/
theorem stage_refilled (lo : 1024 ≤ o) (hi : o < 33792) : X.Refilled (octet u o) (fun V x => X.In x (octet u o) ∧ ∃ s c i m, Kept X runs name s V c i m x)
    (fun V x => X.In x (octet u o) ∧ ∃ t m g y ls ld, Taken X runs name t V m g x y ls ld) := by
  have four {V V' : Nat} (a : stagedAt (V % 4) ≤ o ∧ o < stagedAt (V % 4) + 8192) (b : stagedAt (V' % 4) ≤ o ∧ o < stagedAt (V' % 4) + 8192) (lt : V < V') : V + 4 ≤ V' := by
    unfold stagedAt at a b; omega
  exact {
    cover := fun at_ mem ni => (staged a h hr hx ad named inj cover lo hi at_ mem ni).imp (fun ⟨t,V,K⟩ => ⟨V,at_,t,K⟩) fun ⟨t,V,C⟩ => ⟨V,at_,t,C⟩
    write := fun ⟨at_,_,_,_,_,K⟩ => have ⟨wr,ni,op,_⟩ := K.facts; ⟨at_,ni,wr,op⟩
    read := fun ⟨_,_,_,_,_,_,_,C⟩ => by
      obtain ⟨_,ev⟩ := C.read
      rw [Exec.Writes,Exec.acc?,ev]; simp [Op.writes]
    one := fun ⟨ax,_,_,_,_,K⟩ ⟨ay,_,_,_,_,K'⟩ ne => (ne (K.one inj h K' ax ay)).elim
    again := fun lt ⟨ax,_,_,_,_,K⟩ ⟨ay,_,_,_,_,K'⟩ _ => K.after hx ad h K' ax ay lt
    used := fun le ⟨ax,_,_,_,_,K⟩ ⟨ay,_,_,_,_,_,_,C⟩ => K.taken a h hr hx ad named cover C ((K.at_ h ax).1.trans (C.at_ hx ay).1.symm) le
    freed := fun lt ⟨ax,_,_,_,_,_,_,C⟩ ⟨ay,_,_,_,_,K⟩ => C.kept a h hr hx ad named cover K ((C.at_ hx ax).1.trans (K.at_ h ay).1.symm) (four (C.at_ hx ax).2 (K.at_ h ay).2 lt)
    filled := fun ⟨ax,_,_,_,_,_,_,C⟩ => have ⟨s,c,i,n,z,K,az,_⟩ := C.stored a h hr hx ad named cover ax; ⟨z,az,s,c,i,n,K⟩ }

/-- **A copy reads what its own strip stored.** -/
theorem Taken.source (C : Taken X runs name t V m g x y ls ld) (rf : X.rf w (octet u o) x) :
    ∃ s c i n, Kept X runs name s V c i n w ∧ s.1.val = t.1.val := by
  have at_ := (ad.wf.rf_wf _ _ _ rf).2.2.2
  have here := C.at_ hx at_
  obtain ⟨aw,s,c,i,n,K⟩ := (stage_refilled a h hr hx ad named inj cover (by unfold stagedAt at here; omega) (by unfold stagedAt at here; omega)).source ad rf ⟨at_,_,_,_,_,_,_,C⟩
  exact ⟨s,c,i,n,K,(K.at_ h aw).1.trans here.1.symm⟩

end Lachesis.GemmFp4.Stage
#print axioms Lachesis.GemmFp4.Stage.Taken.source
