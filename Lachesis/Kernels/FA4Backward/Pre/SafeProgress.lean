import Kernels.FA4Backward.Pre.SafeWait

/-! # Every preprocessing lane exits

Rule out the least pending shuffle. A peer lane has either reached
this shuffle, passed it on its way to a later one, or exited. In each
case it has arrived at this counter in the admitted graph. -/

namespace Lachesis.Backward.Pre
open Front Exec Setup Script
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {t : S.Thread} {m : Nat}
    {σ : Stall S} {b : σ.E}

private theorem slot_lt (mem : Act.shuffle m ∈ program D t) : m < 32 := by
  unfold program body dotActions at mem
  split_ifs at mem <;> simp [actions] at mem <;> exact mem

private theorem joined (reached : σ.H.Crossed t (script D t) m) : σ.H.Arrived t m := by
  obtain ⟨i,r,a,hr,cov,one,h,pass⟩ := reached
  cases a <;> try cases one
  obtain ⟨rfl,x,u,rfl⟩ := h
  exact History.arrived_shuffle hr cov pass

private theorem done (h : Active D t) (yes : σ.Done t) :
    σ.Finished t ∧ ∀ m < 32, σ.H.Arrived t m := by
  have total : ((program D t).map (script D t).meetings).sum = 32 := by
    have loads : ((actions Act.input).map (script D t).meetings).sum = 0 := by rfl
    unfold program body dotActions
    split_ifs <;> simp only [List.map_cons,List.map_append,List.sum_cons,List.sum_append,loads] <;>
      simp [script,Function.comp_def]
  have final : Act.exit ∈ program D t := by
    unfold program body
    split_ifs <;> simp
  obtain ⟨fin,past⟩ := Stall.completed D (uniform D σ.sound) h.launch (simulate h) yes
    (by intro a; cases a <;> first | exact Nat.zero_le _ | exact le_rfl) ⟨.exit,final,fun _ _ h => h⟩
  rw [total] at past
  exact ⟨fin,fun m lt => joined (past m lt)⟩

private theorem pending (h : Active D t) (miss : ¬σ.Done t) :
    ∃ m < 32, σ.WarpWait t m ∧ ∀ n < m, σ.H.Arrived t n := by
  obtain ⟨b,wait,blocked⟩ := σ.unfinished D (k:=0) (by intro u hu; exact (Nat.not_lt_zero _ hu).elim) h.launch miss
  obtain ⟨i,k,j,y,r,ev,hr,hy,a,mem,m,shape,past⟩ :=
    Stall.at_wait D (uniform D σ.sound) h.launch (simulate h) wait (by intro a; cases a <;> first | exact Nat.zero_le _ | exact le_rfl)
  change Shape D t a m r at shape
  rcases shape.split (Script.member hy) with d|⟨rfl,x,u,rfl⟩
  · exact (d.unblocked ev wait).elim
  exact ⟨m,slot_lt mem,Stall.shuffle_wait wait blocked ev hr hy,fun n lt => joined (past n lt)⟩

private theorem no_wait (D : Setup S) (σ : Stall S) (m : Nat) :
    ∀ t : S.Thread, Active D t → m < 32 → σ.WarpWait t m → False := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rintro t h lt ⟨_,b,i,v,blocked,ev⟩
    have hw : (job t).ℓ.nthreads % 32 = 0 := by
      rw [D.pre t h.launch,KLaunch.nthreads,D.inv.pre.shape.2.1]; rfl
    have count := Slots.counted D (align ((uniform D σ.sound).all D h.launch m))
    apply σ.meet_answer hw count blocked ev
    intro u launch _ _
    have hu : Active D u := ⟨by rw [launch,h.launch]⟩
    by_cases yes : σ.Done u
    · exact (done hu yes).2 m lt
    obtain ⟨j,small,hw,past⟩ := pending hu yes
    rcases lt_trichotomy j m with low|rfl|high
    · exact (ih _ low _ hu small hw).elim
    · exact hw.1
    exact past _ high

theorem progress (D : Setup S) (σ : Stall S) (t : S.Thread) (ht : t.1.val = 0) :
    σ.Done t ∧ σ.Finished t := by
  have h : Active D t := ⟨ht⟩
  by_cases yes : σ.Done t
  · exact ⟨yes,(done h yes).1⟩
  obtain ⟨m,lt,wait,_⟩ := pending h yes
  exact (no_wait D σ m t h lt wait).elim

end Lachesis.Backward.Pre
#print axioms Lachesis.Backward.Pre.progress
