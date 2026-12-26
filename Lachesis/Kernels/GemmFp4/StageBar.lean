import Kernels.GemmFp4.OutputEvents
/-! # Returning from the epilogue's CTA barriers -/
namespace Lachesis.GemmFp4.Stage
open Front Static Warp Exec Stall
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {e f g w : E}
  {u i n m : Nat} {t : Thread ℓ} {c V V' c' o : Nat} {name : E → Name (Thread ℓ) Loc}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)
  (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))
  (inj : Function.Injective name) (done : Finishes ℓ runs)

  {p p' : Spot} {j k q q' : Nat} {r r' : StepOut Loc}
  {s t' : Thread ℓ} {x y z : E} {l : Loc} {ls ld : List Loc}
  (cover : ∀ v, ((ℓ.prog text.program).evAt runs v).isSome → ∃ e, name e = v)


theorem pair_of (cta : s.1.val = t.1.val) : pair s = pair t := by unfold pair; rw [cta]

include a h hr hx ad
theorem _root_.Lachesis.GemmFp4.Did.strip {p : Nat} (D : Did runs t (strips V' q) m r)
    (hV : V < 8 * turns ℓ (pair t)) (low : kind t < 4) (line : p ∈ outLines) (first : p ∈ shipping → kind t = 0)
    (lt : V < V' ∨ V = V' ∧ p < q) : ∃ m' r', Did runs t (strips V p) m' r' := by
  obtain ⟨m',r',_,D'⟩ := D.prior a h hr hx ad ((made_out (p := strips V p) line).mpr ⟨V,hV,rfl,low,first⟩) (strips_lt lt)
  exact ⟨m',r',D'⟩

theorem _root_.Lachesis.GemmFp4.Did.passed {one : Bool} (b : Did runs s (visit one s n) k r)
    (sits : Sits one s) (lt : n < uses one s) (cta : t.1.val = s.1.val) (sits' : Sits one t) :
    ∃ m r' a w x y, Did runs t (visit one t n) m r' ∧ X.ev a = .own t (t,m) 2 (.acc x) ∧
      X.ev w = .own s (s,k) 3 (.acc y) ∧ X.tcgen05 a = false ∧ X.tcgen05 w = false ∧ X.BasePath a w := by
  have full := Window.full hx
  have rules := full.bar_rules h a hr ad (fun _ => le_rfl) s.1 fun one => by
    obtain ⟨z,hz⟩ := hx.initial (.bar s.1 (barId one))
    exact ⟨z,_,hz⟩
  have vis : Visit one s n k := ⟨sits,lt,b.slot⟩
  obtain ⟨x,w,y,z,xev,hw⟩ := full.visited h a hr ad le_rfl vis (List.getElem?_eq_some_iff.mp b.row).1
  have ask : (bars X s.1).wait one (n+1) w := ⟨_,_,_,_,_,_,rfl,rfl,vis,xev,hw⟩
  have pos : t.2.val < ((bars X s.1).mode one).slots := by
    cases one
    · change t.2.val < 160
      change kind t ≠ 5 at sits'
      have := h.threads; have := t.2.isLt
      unfold kind at sits'; split_ifs at sits' <;> omega
    exact low_warp h sits'
  obtain ⟨ar,⟨t',m,v,ct,tid,v',ha⟩,_,obs⟩ :=
    ((rules.good ad w).wait ask).reached n (Nat.lt_succ_self _) _ pos
  have eq : t' = t := Prod.ext (Fin.ext (ct.trans cta.symm)) (Fin.ext tid)
  subst t'
  obtain ⟨nm,_,_,named,_⟩ := id hx
  obtain ⟨m',j,eq,ne,hit⟩ := Prog.own_name named ha
  cases eq
  obtain ⟨r',row,_⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨c,slot,op,spot⟩ := v'.slot
  have at_ := full.called a h hr ad (List.getElem?_eq_some_iff.mp row).1.le row slot op
  rw [spot] at at_
  have did : Did runs t (visit one t n) m r' := ⟨row,v'.slot,at_⟩
  have here : X.ctaOf ar = X.ctaOf w := by
    rw [hx.own_cta ha,hx.own_cta hw];exact cta
  have moral : X.MorallyStrong ar w := MorallyStrong.of_cta ha hw here rfl rfl
  have sync : X.Sync ar w := by
    refine Sync.of_obs (obs moral) (by rw [Exec.rel,Exec.acc?,ha]; rfl) (heads_own hw (by simp [Op.readOp]) (by simp [Op.query]))
      (by rw [Exec.acq,Exec.acc?,hw]; rfl) moral ?_
    rintro rfl
    cases ha.symm.trans hw
  exact ⟨m,r',ar,w,_,_,did,ha,hw,by rw [Exec.tcgen05,ha],by rw [Exec.tcgen05,hw],sync.base (not_restrictedFence_acc ha) (not_restrictedFence_acc hw)⟩

theorem _root_.Lachesis.GemmFp4.Did.crossed (D : Did runs t (strips V' q) m r) (hV : V < 8 * turns ℓ (pair t)) (low : kind t < 4) (low' : kind s < 4) (cta : s.1.val = t.1.val)
    {b : Nat} (hb : b = 819 ∨ b = 834) (lt : V < V' ∨ V = V' ∧ b < q) : ∃ m₁ r₁ m₂ a w ea ew, Did runs s (strips V b) m₁ r₁ ∧ m₂ < m ∧ X.ev a = .own s (s,m₁) 2 (.acc ea) ∧
      X.ev w = .own t (t,m₂) 3 (.acc ew) ∧ X.tcgen05 a = false ∧ X.tcgen05 w = false ∧ X.BasePath a w := by
  have near := pair_of cta
  obtain ⟨n,hn,at_,at'⟩ : ∃ n, n < uses true t ∧ visit true t n = strips V b ∧ visit true s n = strips V b := by
    have a := visit_strip hV
    have b := visit_strip (t := s) (V := V) (by rw [near]; exact hV)
    rcases hb with rfl | rfl
    · exact ⟨2*V,by unfold uses; rw [ite_eq_left rfl]; omega,a.1,b.1⟩
    · exact ⟨2*V+1,by unfold uses; rw [ite_eq_left rfl]; omega,a.2,b.2⟩
  obtain ⟨m₂,r₂,lt₂,D₂⟩ := D.prior a h hr hx ad ((visit_iff (visit_line true t n)).mpr ⟨true,low,n,hn,rfl⟩) (at_ ▸ strips_lt lt)
  obtain ⟨m₁,r₁,a,w,ea,ew,D₁,ha,hw,ta,tw,path⟩ := D₂.passed a h hr hx ad low hn cta low'
  exact ⟨m₁,r₁,m₂,a,w,ea,ew,at' ▸ D₁,lt₂,ha,hw,ta,tw,path⟩



omit a h hr ad in
theorem _root_.Lachesis.GemmFp4.Did.after {k j : Nat} {b b' : Ev Loc}
    (d : Did runs t p m r) (d' : Did runs t p' n r') (lt : p < p')
    (ev : X.ev x = .own t (t,m) k b) (ev' : X.ev y = .own t (t,n) j b') : X.po x y :=
  hx.upTo.order ev ev' (.inl (d.lt d' lt))

omit a h hr hx ad
include named cover

theorem _root_.Lachesis.GemmFp4.Did.fence (D : Did runs t p m r) {o : Fence} (call : ∀ x, callAt t p x = .fence o) :
    ∃ e, name e = .own t m 0 0 ∧ X.ev e = .own t (t,m) 0 (.fence o) := by
  obtain ⟨s,z,_,_,step⟩ := D.took
  rw [call] at step
  simp only [Instr.step,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  exact D.own named cover (by rw [← step.1]; rfl)

theorem _root_.Lachesis.GemmFp4.Did.commit831 (D : Did runs t (strips V 831) m r) :
    ∃ x, X.ev x = .own t (t,m) 0 (.commitGroup true) := by
  obtain ⟨s,z,_,_,step⟩ := D.took
  rw [show callAt t (strips V 831) (data s) = .groupCommit true by rfl] at step
  simp only [Instr.step,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  exact (D.own named cover (k := 0) (j := 0) (x := .commitGroup true) (by rw [← step.1]; rfl)).imp fun _ => And.right

theorem _root_.Lachesis.GemmFp4.Did.wait832 (D : Did runs t (strips V 832) m r) :
    ∃ x, X.ev x = .own t (t,m) 0 (.asyncWait (.groupRead 3)) := by
  obtain ⟨s,z,_,_,step⟩ := D.took
  rw [show callAt t (strips V 832) (data s) = .asyncWait (.groupRead 3) by rfl] at step
  simp only [Instr.step,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  exact (D.own named cover (k := 0) (j := 0) (x := .asyncWait (.groupRead 3)) (by rw [← step.1]; rfl)).imp fun _ => And.right

end Lachesis.GemmFp4.Stage
