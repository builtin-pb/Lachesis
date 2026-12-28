import Kernels.FA4SplitContext.PrepareBarIndex
import Kernels.FA4SplitContext.PrepareCounted

/-! # Isolation of the two CTA stages at barrier zero

On a refusal the warp meeting has no CTA stage. An unset register
cannot explain a failed barrier with its three immediate operands. -/

namespace Lachesis.FA4SplitContext
open Front Exec
variable {S : Launches} {call : Call} {A B C : Launched} (H : History call S A B C)
  {t : S.Thread} {i : Nat} {r : Dispatch.Record}

namespace Prepare
variable (ht : t.1.val = 0)
include H ht
private theorem valid_bar {s z} (hv : Valid (S.prog.env t) s r z) :
    Dispatch.Bar.Away r ∨ (∃ pc m y, r = Dispatch.Bar.arrival (S.prog.env t) pc m y) ∧
      ∀ a : TState Reg, a.pc = s.pc → ∃ w b, Valid (S.prog.env t) a w b := by
  unfold Valid at hv
  split at hv
  next g i hl =>
    rcases post_of_step hv with ⟨_,y,p,h⟩|⟨_,rfl,_⟩
    · rcases line_kind H ht hl with hbar|other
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
          exact .inl (by simp [Dispatch.Bar.Away,Dispatch.Bar.failed,Ev.fp,History.meet])
      · exact .inl (Dispatch.Bar.away other h)
    · exact .inl (by simp [Dispatch.Bar.Away])
  next => contradiction

theorem bar_shape (hr : (H.runs t)[i]? = some r) :
    Dispatch.Bar.Away r ∨ ∃ pc m y, r = Dispatch.Bar.arrival (S.prog.env t) pc m y := by
  obtain ⟨_,hz⟩ := H.issued.1 t
  obtain ⟨s,z,_,h,_⟩ := issues_at hz hr
  rcases h with h|h
  · exact (valid_bar H ht h).imp_right And.left
  cases h with
  | error => exact .inl (by simp [Dispatch.Bar.Away,StepOut.fail,Ev.fp])
  | unset _ stuck _ hv _ =>
    rcases valid_bar H ht hv with h|⟨_,can⟩
    · exact .inl h.failed
    obtain ⟨w,a,h⟩ := can s rfl
    exact (stuck w a h).elim


omit ht in
theorem barriers : H.Barriers (firstIndex H) where
  shape {_ _ _} hu hr {_ _ _} _ := by
    rcases bar_shape H hu hr with h | h
    · exact .inl ⟨rfl,h.2⟩
    · exact .inr h
  units he hl := by
    obtain ⟨u,i,r,eq,hr,hu⟩ := H.unit_owner he hl
    exact hu (record H (Option.some.inj eq).symm hr).1

end Prepare
namespace History

theorem bar_events (t : S.Thread) {κ : Fin S.launches.length}
    (G : H.Barriers κ) (ht : t.1.val = κ.val) {e : H.E} (hl : H.X.In e ((S.prog.env t).bar 0))
    (hi : ¬H.X.IsInit e) :
    ∃ u i, (S.prog.env u).bar 0 = (S.prog.env t).bar 0 ∧ H.barAt u i ∧
      ((∃ v, H.X.ev e = .own u (u,i) 2 (.acc ⟨[(S.prog.env t).bar 0],
        .rmw (.strong (.relaxed,.release) .cta) (.bar (0,none) 0 (S.prog.env t).ctaSize (Lachesis.weight (S.prog.env u))) none v⟩)) ∨
       ∃ p v, H.X.ev e = .own u (u,i) 3 (.acc ⟨[(S.prog.env t).bar 0],
         .read (.strong .acquire .cta) (.wait (.past p)) v⟩)) := by
  obtain ⟨_,_,_,hn,_⟩ := H.graph
  cases he : H.X.ev e with
  | init => exact (hi ⟨_,_,he⟩).elim
  | unit a b =>
    rw [bar,ht] at hl
    exact (G.units he hl).elim
  | own u q k x =>
    obtain ⟨i,j,rfl,hx⟩ := H.own he
    obtain ⟨v,hr,hk⟩ := Option.bind_eq_some_iff.mp hx
    rw [In,fp_own he] at hl
    have inRaw : (S.prog.env t).bar 0 ∈ x.fp := by
      rw [bar] at hl ⊢
      have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).Lone
          (some t.1.val,.bar t.2.1.val 0) := inferInstance
      exact lone.mem.mp hl
    have hu : u.1.val = κ.val := by
      rw [bar] at inRaw
      exact (Option.some.inj (H.raw_owner hx inRaw)).symm.trans ht
    rcases G.shape hu hr he with away|⟨pc,m,y,rfl⟩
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

end History
end Lachesis.FA4SplitContext
