import Kernels.DeepSeekRouter.Sync.RoundShape

/-! # The cluster counter in arbitrary issued histories

Only a successful cluster instruction advances the counter. At a
successful arrival the counter is even, and an occupied stage names
its half. This suffices to rule out duplicate arrivals without any
assumption on how far the execution has progressed. -/

namespace Lachesis.Router.ClusterWord
open Front

variable {gate : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {s z : TState Reg} {r : Record}

def Phase (t : S.Thread) (s : TState Reg) (r : Record) (z : TState Reg) : Prop :=
  z.clu = s.clu + 1 ∧ ∃ m pc v,
    (s.clu%2 = 0 ∧ r = Cluster.arrive (S:=S) t m pc (s.clu/2) v) ∨
    (s.clu%2 = 1 ∧ r = Cluster.wait (S:=S) t m pc (s.clu/2) v)

private def Can (t : S.Thread) (s : TState Reg) : Prop :=
  ∀ a : TState Reg, a.pc = s.pc → a.clu = s.clu → ∃ w b, Valid (S.prog.env t) a w b

private theorem can {i : Instr Reg} (hl : (S.prog.env t).code[s.pc]? = some (none,i))
    (kind : i = .cluArrive .release ∧ s.clu%2 = 0 ∨ i = .cluWait ∧ s.clu%2 = 1) :
    Can (S:=S) t s := by
  intro a hpc hc
  have run : ∃ w b, Instr.step (S.prog.env t) a (Dispatch.offer a 0) Pick.all i = some (w,b) := by
    rcases kind with ⟨rfl,h⟩|⟨rfl,h⟩ <;>
      simp only [Instr.step,hc,h,guard,↓reduceIte,Option.bind_eq_bind,Option.pure_def,Option.bind_some] <;>
      rw [meetStep_some (by rfl) (names_full (by rfl)) (by rw [Dispatch.meet_offer]; rfl)] <;>
      exact ⟨_,_,rfl⟩
  obtain ⟨w,b,hw⟩ := run
  refine ⟨w,b,?_⟩
  rw [Valid,hpc,hl]
  exact ⟨_,_,hw⟩

variable (H : History gate S A B)
include H

private theorem valid (hv : Valid (S.prog.env t) s r z) :
    (Quiet r ∧ z.clu = s.clu) ∨ Phase (S:=S) t s r z ∧ Can (S:=S) t s := by
  unfold Valid at hv
  split at hv
  next g i hl =>
    rcases post_of_step hv with ⟨_,y,p,h⟩|⟨_,rfl,rfl⟩
    · rcases line H hl with hb|ha|hw|hi
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hb
        rw [Dispatch.Bar.step] at h
        split at h <;> cases h <;> left <;>
          exact ⟨by simp [Quiet,Dispatch.Bar.arrival,Dispatch.Bar.failed,syncEvs,meetEv,
            barEvs,Ev.fp,History.meet,History.bar],rfl⟩
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj ha
        simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some'] at h
        obtain ⟨_,even,h⟩ := h
        rcases meetStep_cases h with ⟨_,eq,rfl⟩|⟨_,rfl,rfl⟩
        · rw [maskAt_full (by rfl),Dispatch.sync rfl rfl] at eq
          exact .inr ⟨⟨rfl,_,_,_,.inl ⟨even,eq⟩⟩,can hl (.inl ⟨rfl,even⟩)⟩
        exact .inl ⟨by simp [Quiet,meetEv,Ev.fp,History.meet],rfl⟩
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hw
        simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some'] at h
        obtain ⟨_,odd,h⟩ := h
        rcases meetStep_cases h with ⟨_,eq,rfl⟩|⟨_,rfl,rfl⟩
        · rw [maskAt_full (by rfl),Dispatch.sync rfl rfl] at eq
          exact .inr ⟨⟨rfl,_,_,_,.inr ⟨odd,eq⟩⟩,can hl (.inr ⟨rfl,odd⟩)⟩
        exact .inl ⟨by simp [Quiet,meetEv,Ev.fp,History.meet],rfl⟩
      · exact .inl (ordinary hi h)
    exact .inl ⟨by simp [Quiet],rfl⟩
  next => contradiction

theorem next (hv : Next (S.prog.env t) s r z) :
    (Quiet r ∧ z.clu = s.clu) ∨ Phase (S:=S) t s r z := by
  rcases hv with hv|hf
  · exact (valid H hv).imp_right And.left
  cases hf with
  | error => exact .inl ⟨by simp [Quiet,StepOut.fail,Ev.fp],rfl⟩
  | unset _ stuck _ hv _ =>
    rcases valid H hv with ⟨hq,hc⟩|⟨_,can'⟩
    · exact .inl ⟨hq.failed,hc⟩
    obtain ⟨w,b,h⟩ := can' s rfl rfl
    exact (stuck w b h).elim

end Lachesis.Router.ClusterWord
