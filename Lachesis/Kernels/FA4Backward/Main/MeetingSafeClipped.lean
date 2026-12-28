import Kernels.FA4Backward.Main.MeetingSafeClippedShape
import Kernels.FA4Backward.Pre.SafeCore
import Proofs.Kit.Matrix.Data

/-! # Validity when the footprint is empty

A copy from and to empty lists names an actual read in the restricted
graph. Returns forces that read to be numeric as no source byte can
exist. Thus the write cannot leave an obligation even before proving
the read values of the rest of the kernel. -/

namespace Lachesis.Backward.Main
open Front Setup Script Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1250000

variable {S : Launches} {D : Setup S} {H : History S}
    {t : S.Thread} {e o : H.E} {i k j : Nat}

namespace Clipped

private theorem renamed {E T : Type} {name : E → T} {f : Nat → T}
    {op : Op E .unit} {raw : Op Nat .unit} {xs}
    (eq : op.mapR name = raw.mapR f) (h : Payload xs raw) :
    (∃ tag v, op = .read .weak (.feed tag) v) ∨ (∃ n, op = .write .weak n) ∨
    ∃ s j v, op = .copy s ∧ name s = f j ∧ xs[j]? = some ⟨[],.read .weak (.feed .src) v⟩ := by
  rcases h with ⟨tag,v,rfl⟩|⟨n,rfl⟩|⟨j,v,rfl,entry⟩
  · cases op <;> simp only [Op.mapR] at eq <;> cases eq
    exact .inl ⟨_,_,rfl⟩
  · cases op <;> simp only [Op.mapR] at eq <;> cases eq
    exact .inr (.inl ⟨_,rfl⟩)
  cases op <;> simp only [Op.mapR] at eq <;> try cases eq
  exact .inr (.inr ⟨_,j,v,rfl,Op.copy.inj eq,entry⟩)

private theorem number {r w : H.E} {v}
    (ev : H.X.ev r = .unit w ⟨[],.read .weak (.feed .src) v⟩) :
    ∃ n, H.X.rv r = .num n := by
  have rd : H.X.Reads r := by simp [Exec.Reads,acc?,ev,Op.reads]
  refine (H.ok.wf.rv_wf r rd).number ?_
  intro a l rf
  have inR := (H.ok.wf.rf_wf _ _ _ rf).2.2.2
  simp [In,fp_unit ev] at inR

private theorem own {q y} (h : Active D t) (ok : H.Sound)
    (ev : H.X.ev e = .own t q k y) (hm : H.X.IsMemOp e) (empty : H.X.fp e = []) :
    H.X.Data e ∧ (H.X.Writes e → (H.X.wv e).owed = false) := by
  obtain ⟨a,rfl⟩ : ∃ a, y = .acc a := by
    cases y <;> simp [IsMemOp,Exec.Reads,Writes,acc?,ev] at hm ⊢
  obtain ⟨i,j,rfl,hj⟩ := H.own ev
  obtain ⟨r,hr,hy⟩ := Option.bind_eq_some_iff.mp hj
  obtain ⟨st,hs,ha⟩ := Option.bind_eq_some_iff.mp hy
  have desc := record h ok hr ⟨e,_,_,ev⟩
  have nil : a.fp = [] := by simpa [fp_own ev,Ev.fp] using empty
  have direct := desc.own _ (List.mem_of_getElem? hs) a (List.mem_of_getElem? ha) nil
  obtain ⟨fp,op⟩ := a
  rcases direct _ rfl with ⟨v,vh⟩|⟨n,nh⟩
  · dsimp only at vh
    subst op
    exact ⟨.read ev,by simp [Writes,acc?,ev,Op.writes,Op.mapR]⟩
  dsimp only at nh
  subst op
  exact ⟨.write ev,fun _ => by simp [wv,acc?,ev,Op.mapR,Val.owed]⟩

private theorem unit {b} (h : Active D t) (ok : H.Sound)
    (ev : H.X.ev e = .unit o b) (who : H.X.thOf e = some t)
    (empty : H.X.fp e = []) :
    H.X.Data e ∧ (H.X.Writes e → (H.X.wv e).owed = false) := by
  obtain ⟨name,_,_,valid,_⟩ := H.graph
  obtain ⟨t',i,u,j,r,z,_,hr,hb,iss,eq⟩ := Prog.unit_name valid ev
  have v := valid o
  rw [iss,Prog.evAt] at v
  obtain ⟨y,hy,_⟩ := Option.map_eq_some_iff.mp v
  have ho := Prog.ev_own valid iss hy
  simp only [thOf,ev,ho,Option.some.injEq] at who
  subst t'
  obtain ⟨xs,hx,hj⟩ := Option.bind_eq_some_iff.mp hb
  have desc := record h ok hr ⟨o,_,_,ho⟩
  obtain ⟨ls,op⟩ := b
  obtain ⟨rfl,opEq⟩ := Lachesis.Access.mk.inj eq
  have nil : z.fp = [] := by simpa [fp_unit ev] using empty
  have raw := desc.unit xs (List.mem_of_getElem? hx) z (List.mem_of_getElem? hj) nil
  rcases renamed opEq raw with ⟨_,_,rfl⟩|⟨_,rfl⟩|⟨s,l,w,rfl,ns,atL⟩
  · exact ⟨.unit_read ev,by simp [Writes,acc?,ev,Op.writes]⟩
  · exact ⟨.unit_write ev,fun _ => by simp [wv,acc?,ev,Val.owed]⟩
  have read : ∃ d, H.X.ev s = .unit d ⟨[],.read .weak (.feed .src) w⟩ := by
    have at_ : (r.unit[u]?).bind (·[l]?) = some
        (⟨[],.read .weak (.feed .src) w⟩ : Lachesis.Access Place Nat .unit) := by
      rw [hx,Option.bind_some,atL]
    obtain ⟨d,⟨fp,op'⟩,ev',_,ef⟩ := Prog.unit_ev valid ns hr at_
    obtain ⟨rfl,readEq⟩ := Lachesis.Access.mk.inj ef
    cases op' <;> simp only [Op.mapR] at readEq <;> cases readEq
    exact ⟨d,ev'⟩
  obtain ⟨d,read⟩ := read
  obtain ⟨n,num⟩ := number read
  exact ⟨.copy ev,fun _ => by simp [wv,acc?,ev,num,Val.owed]⟩

end Clipped

theorem clipped (D : Setup S) (ok : H.Sound) {e : H.E}
    (ni : ¬H.X.IsInit e) (hm : H.X.IsMemOp e)
    (main : (H.X.ctaOf e).1 = 1) (empty : H.X.fp e = []) :
    H.X.Data e ∧ (H.X.Writes e → (H.X.wv e).owed = false) := by
  obtain ⟨t,who,eq⟩ := H.issuer ni
  have h : Active D t := ⟨eq.symm.trans main⟩
  cases ev : H.X.ev e with
  | init => exact (ni ⟨_,_,ev⟩).elim
  | own u =>
    simp only [thOf,ev,Option.some.injEq] at who
    subst u
    exact Clipped.own h ok ev hm empty
  | unit => exact Clipped.unit h ok ev who empty

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.clipped
