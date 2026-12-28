import Kernels.FA4Backward.GlobalInit
import Kernels.FA4Backward.GlobalRace
import Proofs.Kit.ByLocation

/-! # Sources for the safety check at each byte

The general checker needs a witness against each non-numeric candidate,
including writes a reader did not select. A pending main reduction need
not be ordered with its competitors. Even in this case an uninitialized
byte is behind the clearing store. -/

namespace Lachesis.Backward.History
open Front Setup Exec
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {H : History S} {l : Place} {r w : H.E}

theorem init_at (init : H.X.IsInit w) (hit : H.X.In w l) : H.X.wv w = S.prog.init l := by
  obtain ⟨z,v,ev⟩ := init
  simp only [In,fp,ev,List.mem_singleton] at hit
  subst z
  rw [wv,ev,H.graph.initial_value ev]

private theorem number {v : Val} (plain : v.obj = false) (num : v ≠ .leftover) :
    ∃ n, v = .num n := by
  cases v <;> simp_all [Val.obj]

private theorem initialized_before (D : Setup S) (ok : H.Sound)
    (rd : H.X.Reads r) (hr : H.X.In r l) (sp : H.X.space l = .global)
    (bad : S.prog.init l = .leftover) :
    ∃ a, H.X.Writes a ∧ H.X.In a l ∧ ¬H.X.IsInit a ∧ a ≠ r ∧ H.X.Cause a r := by
  obtain ⟨s,rf⟩ := H.ok.wf.rf_total r l rd hr
  obtain ⟨wr,_,hit,_⟩ := H.ok.wf.rf_wf _ _ _ rf
  have ni : ¬ H.X.IsInit s := fun init =>
    History.global_initialized D ok rf sp ((init_at init hit).trans bad)
  have nr := rd.not_init
  have start := History.started D ok nr hr sp
  rcases lt_or_ge (H.X.ctaOf s).1 (H.X.ctaOf r).1 with lt|ge
  · exact ⟨s,wr,hit,ni,by rintro rfl; omega,start.after D ni lt⟩
  rcases ge.eq_or_lt with eq|lt
  case inr =>
    exact (H.ok.not_cause_rf rf ((History.started D ok ni hit sp).after D nr lt)).elim
  have eq := eq.symm
  by_cases m : (H.X.ctaOf s).1 = 1
  · obtain ⟨d,b,size,z,loc,rfl⟩ := (Main.writer D ok m ni hit sp wr).physical wr hit
    by_cases q : d = .q
    · subst d
      obtain ⟨a,h,prior,ne⟩ := Pre.cleared_prior D ok start (by omega) size loc
      exact ⟨a,h.1,h.2.2.1,h.2.1,ne,prior⟩
    cases bad.symm.trans (D.inv.zero_byte D.ls D.adm q size loc)
  by_cases p : (H.X.ctaOf s).1 = 0
  · obtain ⟨_,_,_,_,_,_,access,⟨hx,_,ev⟩|⟨_,_,ev⟩⟩ :=
      Pre.global_event D ok (eq.symm.trans p) nr hr sp
    · obtain ⟨_,size,z,loc,rfl⟩ := access.location ev hr
      exact (Bool.false_ne_true ((Written.origin D ok size loc wr ni hit).fresh.symm.trans hx)).elim
    simp [Reads,acc?,ev,Op.reads] at rd
  obtain ⟨g,hg⟩ := H.post_job D ni p m
  obtain ⟨_,_,_,_,_,_,access,⟨hx,_,ev⟩|⟨_,_,ev⟩⟩ :=
    Post.global_event D g ok (eq.symm.trans hg) nr hr sp
  · subst_vars
    obtain ⟨_,size,z,loc,rfl⟩ := access.location ev hr
    rcases Written.origin D ok size loc wr ni hit with ⟨_,hp⟩|⟨_,_,hm,_⟩|⟨_,out,_⟩
    · exact (p hp).elim
    · exact (m hm).elim
    cases out
  simp [Reads,acc?,ev,Op.reads] at rd

theorem heap_fed (D : Setup S) (ok : H.Sound) (sp : H.X.space l = .global) :
    H.X.FedAt l := by
  intro r w rd nr _ hr wr hw
  by_cases init : H.X.IsInit w
  case neg => exact .inl (History.heap_numeric D ok wr init hw sp)
  by_cases bad : S.prog.init l = .leftover
  · obtain ⟨s,writes,hit,ni,ne,cause⟩ := initialized_before D ok rd hr sp bad
    exact .inr (.inr ⟨s,writes,hit,
      H.ok.wf.co_init _ _ init writes ⟨l,hw,hit⟩ (by rintro rfl; contradiction),ne,cause⟩)
  exact .inl (number (History.heap_init_plain D ok nr hr sp init hw)
    (fun h => bad ((init_at init hw).symm.trans h)))

open private SimpleAccess.arg from Kernels.FA4Backward.Pre.SafeValidity in
theorem param_fed (D : Setup S) (sp : H.X.space l = .param)
    (ready : S.prog.init l ≠ .leftover) : H.X.FedAt l := by
  intro r w rd _ _ hr wr hw
  obtain ⟨a,rf⟩ := H.ok.wf.rf_total _ _ rd hr
  have hwv := init_at (H.parameter_writer D sp wr hw) hw
  have hav := init_at (H.parameter D sp rf) (H.ok.wf.rf_wf _ _ _ rf).2.2.1
  rw [hwv,← hav]
  exact .inl (number (SimpleAccess.arg D sp rf) (by rw [hav]; exact ready))

theorem other_fed (D : Setup S) (ok : H.Sound)
    (sp : H.X.space l ≠ .global) (tag : l.1 ≠ some 1) : H.X.FedAt l := by
  intro r w rd nr ord hr wr hw
  have kt := History.private_tag nr hr sp
  have m : (H.X.ctaOf r).1 ≠ 1 := by intro h; exact tag (by rw [kt,h])
  have aux (ha : Auxiliary H r l) :
      (∃ n, H.X.wv w = .num n) ∨ H.X.Cause r w ∨
        ∃ x, H.X.Writes x ∧ H.X.In x l ∧ H.X.co w x ∧ x ≠ r ∧ H.X.Cause x r := by
    rcases ha with ⟨param,_,ready⟩|⟨_,obj⟩
    · exact param_fed D param ready rd nr ord hr wr hw
    exact (Bool.false_ne_true (ord.symm.trans (obj (.inl rd)).1)).elim
  obtain ⟨t,who,ct⟩ := H.issuer nr
  by_cases p : (H.X.ctaOf r).1 = 0
  · have h : Pre.Active D t := ⟨ct.symm.trans p⟩
    exact (h.events ok who hr).elim aux fun heap => (sp (heap.space hr)).elim
  obtain ⟨g,hg⟩ := H.post_job D nr p m
  have h : Post.Active D g t := ⟨ct.symm.trans hg⟩
  rcases h.events ok who hr with a|sh|heap
  · exact aux a
  swap
  · exact (sp (heap.space hr)).elim
  by_cases init : H.X.IsInit w
  · obtain ⟨s,rf⟩ := H.ok.wf.rf_total _ _ rd hr
    obtain ⟨_,_,_,cause,_,_,_,_,ev⟩ := sh.source h ok rf
    obtain ⟨write,_,hit,_⟩ := H.ok.wf.rf_wf _ _ _ rf
    have ne : w ≠ s := by rintro rfl; exact not_init_own ev init
    have diff : s ≠ r := by rintro rfl; exact H.ok.rf_self rf nr
    exact .inr (.inr ⟨s,write,hit,H.ok.wf.co_init _ _ init write ⟨l,hw,hit⟩ ne,diff,cause⟩)
  have k := History.private_tag init hw sp
  have main : (H.X.ctaOf w).1 ≠ 1 := by intro h; exact tag (by rw [k,h])
  exact .inl ((History.simple D ok init main).numeric wr l hw (.inr sh.space))

end Lachesis.Backward.History
#print axioms Lachesis.Backward.History.heap_fed
#print axioms Lachesis.Backward.History.other_fed
