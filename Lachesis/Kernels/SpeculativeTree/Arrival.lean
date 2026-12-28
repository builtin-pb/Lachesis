import Kernels.SpeculativeTree.Bar
import Proofs.Kit.Launches

/-! # Barrier records in any issued prefix

Barrier zero has no register inputs and therefore cannot take the
unset-register failure path. A failed agreement of its incoming
offers has no CTA stage. A returning warp reaches the CTA arrival
and wait in stages two and three. No unit issues in this text.
-/

namespace Lachesis.SpeculativeTree.History
open Front Exec
variable {S : Launches} {count : Nat} {calls : Nat → Batch} (H : History S programs count calls) {t : S.Thread} {i : Nat} {r : Record}

open private warp from Kernels.MoeDispatch.Bar.Shape in
include H in
private theorem valid_bar {s z} (hv : Valid (S.prog.env t) s r z) :
    Dispatch.Bar.Away r ∨ (∃ pc m y, r = Dispatch.Bar.arrival (S.prog.env t) pc m y) ∧
      ∀ a : TState Reg, a.pc = s.pc → ∃ w b, Valid (S.prog.env t) a w b := by
  unfold Valid at hv
  split at hv
  next g i hl =>
    rcases post_of_step hv with ⟨_,y,p,h⟩|⟨_,rfl,_⟩
    · rcases Meet.line H hl with hbar|other|other
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hbar
        rw [Dispatch.Bar.step (S.prog.env t)] at h
        split at h
        · cases h
          refine .inr ⟨⟨_,_,_,rfl⟩,?_⟩
          intro a heq
          unfold Valid
          rw [heq,hl]
          have h := Dispatch.Bar.step (S.prog.env t) a Told.all Pick.all
          split at h <;> exact ⟨_,_,Told.all,Pick.all,h⟩
        · cases h
          exact .inl (by simp [Dispatch.Bar.Away,Dispatch.Bar.failed,Ev.fp,meet])
      · exact .inl (Dispatch.Bar.away other h)
      · cases i <;> cases other
        simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
        obtain ⟨_,_,h⟩ := h
        exact .inl (warp h)
    · exact .inl (by simp [Dispatch.Bar.Away])
  next => contradiction

theorem bar_shape (hr : (H.runs t)[i]? = some r) :
    Dispatch.Bar.Away r ∨ ∃ pc m y, r = Dispatch.Bar.arrival (S.prog.env t) pc m y := by
  obtain ⟨_,hz⟩ := H.issued.1 t
  obtain ⟨s,z,_,h,_⟩ := issues_at hz hr
  rcases h with h|h
  · exact (H.valid_bar h).imp_right And.left
  cases h with
  | error => exact .inl (by simp [Dispatch.Bar.Away,StepOut.fail,Ev.fp])
  | unset _ stuck _ hv _ =>
    rcases H.valid_bar hv with h|⟨_,can⟩
    · exact .inl h.failed
    obtain ⟨w,a,h⟩ := can s rfl
    exact (stuck w a h).elim

theorem noUnits (u : S.Thread) (i : Nat) (r : Record)
    (hr : (H.runs u)[i]? = some r) : r.unit = [] := by
  rcases H.bar_shape hr with h|⟨_,_,_,rfl⟩
  · exact h.1
  · rfl

theorem bar_events (t : S.Thread) {e : H.E} (hl : H.X.In e ((S.prog.env t).bar 0))
    (hi : ¬H.X.IsInit e) :
    ∃ u i, (S.prog.env u).bar 0 = (S.prog.env t).bar 0 ∧ H.barAt u i ∧
      ((∃ v, H.X.ev e = .own u (u,i) 2 (.acc ⟨[(S.prog.env t).bar 0],
        .rmw (.strong (.relaxed,.release) .cta) (.bar (0,none) 0 (S.prog.env t).ctaSize (weight (S.prog.env u))) none v⟩)) ∨
       ∃ p v, H.X.ev e = .own u (u,i) 3 (.acc ⟨[(S.prog.env t).bar 0],
         .read (.strong .acquire .cta) (.wait (.past p)) v⟩)) := by
  obtain ⟨_,_,_,hn,_⟩ := H.graph
  cases he : H.X.ev e with
  | init => exact (hi ⟨_,_,he⟩).elim
  | unit a b =>
    obtain ⟨u,i,d,j,r,x,_,hr,hx,_⟩ := Prog.unit_name hn he
    rw [H.noUnits u i r hr] at hx
    simp at hx
  | own u q k x =>
    obtain ⟨i,j,rfl,hx⟩ := H.own he
    obtain ⟨v,hr,hk⟩ := Option.bind_eq_some_iff.mp hx
    rw [In,fp_own he] at hl
    have inRaw : (S.prog.env t).bar 0 ∈ x.fp := by
      rw [bar] at hl ⊢
      have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).Lone
          (some t.1.val,.bar t.2.1.val 0) := inferInstance
      exact lone.mem.mp hl
    rcases H.bar_shape hr with away|⟨pc,m,y,rfl⟩
    · obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hk
      rw [bar] at inRaw
      exact (away.2 st (List.mem_of_getElem? hs) x (List.mem_of_getElem? hj) _ _ inRaw).elim
    have arr : H.barAt u i := ⟨pc,m,y,hr⟩
    rcases k with _|_|_|_|k <;> rcases j with _|_|j <;>
      simp [Dispatch.Bar.arrival,syncEvs,meetEv,barEvs] at hk
    all_goals subst x
    all_goals try (simp [Ev.fp,bar,meet] at inRaw; done)
    all_goals
      have eq : (S.prog.env u).bar 0 = (S.prog.env t).bar 0 :=
        (List.mem_singleton.mp inRaw).symm
      refine ⟨_,_,eq,arr,?_⟩
      try rw [bar_size t eq]
      rw [eq]
      first | exact .inl ⟨_,rfl⟩ | exact .inr ⟨_,_,rfl⟩

end Lachesis.SpeculativeTree.History
#print axioms Lachesis.SpeculativeTree.History.bar_events
