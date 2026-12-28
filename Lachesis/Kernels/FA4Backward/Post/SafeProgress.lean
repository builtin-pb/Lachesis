import Kernels.FA4Backward.Post.SafeWait

/-! # Converter progress

Eliminate pending meetings by ordinal. At each ordinal first discharge
the warp waits, using arrivals even from threads still waiting on the
CTA counter. Every remaining pending thread at that ordinal has already
arrived at the CTA barrier. Earlier grids have exited. -/

namespace Lachesis.Backward.Post
open Front Setup Script Exec
set_option maxRecDepth 8192
set_option maxHeartbeats 950000

variable {S : Launches} {D : Setup S} {x : Grad} {σ : Stall S}
    {t : S.Thread} {m : Nat}

private theorem slot_count (D : Setup S) (x : Grad) (t : S.Thread) :
    ((program D x t).map (plan D x t).meetings).sum = lastSlot x := by
  have branches (js : List Nat) :
      ((js.flatMap (branch D x t)).map (plan D x t).meetings).sum = 0 := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,ih]
      unfold branch
      split_ifs <;> rfl
  unfold program outputs
  simp only [List.map_cons,List.map_append,List.sum_cons,List.sum_append,branches]
  cases x <;> simp [barriers,plan,script,Function.comp_def,lastSlot]

private theorem done (h : Active D x t) (yes : σ.Done t) :
    σ.Finished t ∧ ∀ m < lastSlot x, Passed σ.H x t m := by
  have final : Act.exit ∈ program D x t := by simp [program,outputs]
  obtain ⟨fin,past⟩ := Stall.completed D (control D x σ.sound) h.launch (simulate h) yes
    (by intro a; cases a <;> first | exact Nat.zero_le _ | exact le_rfl) ⟨.exit,final,fun _ _ h => h⟩
  rw [slot_count] at past
  exact ⟨fin,fun m lt => h.passed (past m lt)⟩

private theorem pending_wait (h : Active D x t) (earlier : σ.Earlier (launchId x))
    (miss : ¬σ.Done t) :
    ∃ m < lastSlot x, Waiting σ x t m ∧ ∀ n < m, Passed σ.H x t n := by
  obtain ⟨b,wait,blocked⟩ := σ.unfinished D earlier h.launch miss
  obtain ⟨i,k,j,y,r,ev,hr,hy,a,_,m,shape,past⟩ :=
    Stall.at_wait D (control D x σ.sound) h.launch (simulate h) wait (by intro a; cases a <;> first | exact Nat.zero_le _ | exact le_rfl)
  change Shape D x t a m r at shape
  rcases shape.split (Script.member hy) with d|⟨rfl,met⟩
  · exact (d.unblocked ev wait).elim
  refine ⟨m,?_,?_,fun n lt => h.passed (past n lt)⟩
  · unfold meeting at met
    split at met
    · unfold lastSlot; split <;> omega
    rcases met.1 with rfl|⟨rfl,rfl⟩
    · cases x <;> decide
    decide
  unfold meeting at met
  split at met
  · obtain ⟨_,rfl⟩ := met
    exact .inl (Stall.shuffle_wait wait blocked ev hr hy)
  obtain ⟨slot,u,rfl⟩ := met
  exact bar_wait h wait blocked slot ev hr hy

private theorem no_wait (D : Setup S) (x : Grad) (σ : Stall S)
    (earlier : σ.Earlier (launchId x)) (m : Nat) :
    ∀ t : S.Thread, Active D x t → m < lastSlot x → Waiting σ x t m → False := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro t h lt wait
    have atLeast (u : S.Thread) (hu : Active D x u) :
        Passed σ.H x u m ∨ Waiting σ x u m := by
      by_cases yes : σ.Done u
      · exact .inl ((done hu yes).2 m lt)
      obtain ⟨j,small,pending,past⟩ := pending_wait hu earlier yes
      rcases lt_trichotomy j m with low|rfl|high
      · exact (ih _ low _ hu small pending).elim
      · exact .inr pending
      exact .inl (past _ high)
    have warp_done (u : S.Thread) (hu : Active D x u) (pending : σ.WarpWait u m) : False := by
      obtain ⟨_,b,i,v,blocked,ev⟩ := pending
      have hw : (job u).ℓ.nthreads % 32 = 0 := by rw [KLaunch.nthreads,hu.post_block]; rfl
      apply σ.meet_answer hw (hu.counted σ.sound m) blocked ev
      intro w launch _ _
      have hv : Active D x w := ⟨by rw [launch,hu.launch]⟩
      rcases atLeast w hv with past | (warp | cta)
      · exact past.1
      · exact warp.1
      exact cta.1
    obtain ⟨_,cta⟩ := Or.resolve_left wait (warp_done t h)
    have nz : m ≠ 0 := by rcases cta.1 with rfl|⟨_,rfl⟩ <;> decide
    apply cta.answer h
    intro u launch _
    have hu : Active D x u := ⟨launch.trans h.launch⟩
    rcases atLeast u hu with past | (warp | posted)
    · exact past.2 nz
    · exact (warp_done u hu warp).elim
    exact posted.2.2.1

theorem progress (D : Setup S) (x : Grad) (σ : Stall S) (earlier : σ.Earlier (launchId x))
    (t : S.Thread) (ht : t.1.val = launchId x) :
    σ.Done t ∧ σ.Finished t := by
  have h : Active D x t := ⟨ht⟩
  by_cases yes : σ.Done t
  · exact ⟨yes,(done h yes).1⟩
  obtain ⟨m,lt,wait,_⟩ := pending_wait h earlier yes
  exact (no_wait D x σ earlier m t h lt wait).elim

end Lachesis.Backward.Post
#print axioms Lachesis.Backward.Post.progress
