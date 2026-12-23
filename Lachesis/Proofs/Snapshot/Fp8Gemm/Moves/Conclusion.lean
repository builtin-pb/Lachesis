import Proofs.Snapshot.Fp8Gemm.Moves.Grant

/-! # No launch hangs

A hang leaves one cluster in which some lane waits. Every warp of the cluster reaches its first visit, goes through
every visit and ends, so no lane waits. The free of the accumulators names the address the allocation stored, which is 0
because the hung execution keeps every event of every allocation and every load of the address. -/
namespace Lachesis.Gemm.Moves
open Front Project Flow Scheduler Reader Iterations Inputs CLC

variable {ℓ : KLaunch} {a b c : Nat} {h : Host ℓ program a b c} {C : Stall (ℓ.prog program)} {v : View h C.runs C.H}
  {u : Fin ℓ.nctas} (f : Halt v u) {t : Thread ℓ} {k st j : Nat} {ev : Ev Loc}
include f

/-- A thread some lane of whose cluster waits belongs to a stalled cluster; the events of any other are all kept. -/
theorem halted (t : Thread ℓ) : Nonempty (Halt v t.1) ∨ ∀ {k st j ev}, ownAt C.runs t k st j = some ev → ∃ e, v.name e = .own t k st j := by
  classical
  by_cases some : ∃ x i, C.Waiting (place h t.1 x) i
  · obtain ⟨x,i,wait⟩ := some
    obtain ⟨stop,cursor,stuck⟩ := C.choose (place h t.1) (a := x) (fun y => (local_to h t.1 y).trans (local_to h t.1 x).symm) wait
    obtain ⟨stream,R⟩ := CLC.responses v t.1 C.run.2.2
    exact .inl ⟨⟨f.aligned,f.actual,stream,R,stop,cursor,stuck⟩⟩
  refine .inr fun {k st j ev} at_ => ?_
  obtain ⟨x,eq⟩ := place_covers h (u := t.1) (t := t) rfl
  have done := C.stuck.done_if_no_wait (t := t) fun _ b who => by
    obtain ⟨i,wait⟩ := C.waiting b who
    exact some ⟨x,i,by rw [eq]; exact wait⟩
  obtain ⟨b,hb⟩ := C.total (.own t k st j) (by simp [Prog.evAt,at_])
  have evb := Prog.ev_own C.index.atName hb at_
  exact ⟨⟨b,done b (by rw [Exec.thOf,evb])⟩,by rw [f.aligned]; exact hb⟩

/-- **A stall keeps every event before a thread's first visit** at the allocation and at the loads of its address. -/
theorem opening_kept (pc : ((v.run t).st k).pc = 813 ∨ ((v.run t).st k).pc = 818 ∨ ((v.run t).st k).pc = 1087)
    (at_ : ownAt C.runs t k st j = some ev) : ∃ e, v.name e = .own t k st j := by
  rcases halted f t with ⟨⟨f'⟩⟩|all
  swap; · exact all at_
  obtain ⟨out,row,part⟩ := Option.bind_eq_some_iff.mp at_
  have live := (List.getElem?_eq_some_iff.mp row).1
  obtain ⟨x,eq⟩ := place_covers h (u := t.1) (t := t) rfl
  obtain ⟨_,sel⟩ := (v.log t).chose
  obtain ⟨_,low,high⟩ := sel.range (by omega) (by omega) row (by rintro rfl; simp at part)
  have begun := begin_passes f' (grants f')
  have role : ∃ d, View.assigned t d ∧ ((v.run t).st k).pc < (Reader.sites d).header ∧
      Interval.check ⟨0,(Reader.sites d).header-1,[]⟩ program.body := by
    unfold View.assigned
    revert low high
    cases job (ℓ.clusters.rank t.1) (t.2.val/32) with
    | idle => intro low high; simp only [Job.beginAt,Job.finish] at low high; omega
    | schedule => intro low high; simp only [Job.beginAt,Job.finish] at low high; omega
    | work d =>
      intro low high
      refine ⟨d,rfl,?_⟩
      cases d <;> simp only [Job.beginAt,Job.finish,Reader.sites] at low high ⊢
      · omega
      · exact ⟨by omega,Defined.Mma.header⟩
      exact ⟨by omega,Defined.Output.header⟩
  obtain ⟨d,role,under,once⟩ := role
  rw [← eq] at role
  have reach := begun.reach role
  rw [eq] at reach role
  have before : k < v.head t 0 := by
    by_contra! late
    have top := (v.header t role (Nat.zero_le _) (late.trans live.le)).1
    change _ = (Reader.sites d).header at top
    have := (v.run t).past_head once (by omega) late live.le
    omega
  have := f'.event (x := x) (i := k) (k := st) (m := j) (before.trans_le reach) (by rw [eq]; exact row) part
  rwa [eq] at this

/-- The view of a stall keeps every event of each allocation: no allocation is what blocks. -/
theorem whole : Grant.Whole v := fun _ _ pc _ _ _ at_ => opening_kept f (.inl pc) at_

theorem zero : Zero v u := by
  intro r l k live lo hi
  refine (Grant.handles v (whole f) (Grant.Opened.of_valid v fun t i r row => ?_)
    (fun t j pc ev at_ => opening_kept f (.inr pc) at_) live).1 lo hi
  exact real f _ row

omit f in
/-- **No launch hangs.** -/
theorem moves {ℓ : KLaunch} {a b c : Nat} (h : Host ℓ program a b c) : ¬(ℓ.prog program).Hangs := by
  intro hang
  obtain ⟨C,v,u,win,⟨f⟩,acc,_⟩ := Accum.stopped h hang
  have s := visits_pass f acc (begin_passes f (grants f)) le_rfl
  obtain ⟨x,wait⟩ := f.stuck
  rcases reader_cases (f.busy wait) with ⟨l,rfl⟩|⟨r,l,rfl⟩|⟨r,l,rfl⟩|⟨r,y,rfl⟩
  · exact f.finish (fun j le => s.retired j (Nat.lt_succ_of_le le)) l wait
  · exact loader_ends f acc.toWorkers s r l wait
  · exact mma_ends f acc s (permits f s) (frees f acc s (zero f)) r l wait
  exact output_ends f s y wait

end Lachesis.Gemm.Moves
