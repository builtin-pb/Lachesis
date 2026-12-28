import Kernels.FA4SplitContext.CorrFinalGate

/-! # No more products of one half follow its last commit
The final release for half zero is earlier than some products of
half one. The column of the accumulator distinguishes the halves. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Overlay
open Front Flow Prepare Tile Exec
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {s t : S.Thread} {x k j b u i l m pc off : Nat}
  {e : Env Reg Location} {r : Record} {y : Entry Location} {z : State}
  {ι : Nat → Nat}

private def Finished (u : Nat) (y : Entry Location) :=
  ∀ ⦃m r⦄, y.shape m r → r.unit ≠ [] →
    Ev.issue (.mma (128+128*u) (128,128) false) ∉ r.own.flatten

@[simp] private theorem done_sum {acc} :
    Finished 0 (Matrix.sum pc x 1 k j acc) := by
  rintro _ _ ⟨_,_,_,_,rfl⟩ _
  simp [Mma.issue,Matrix.op]

@[simp] private theorem done_signal :
    Finished u (Matrix.signal pc x off) := by
  rintro _ _ ⟨_,rfl⟩ _
  simp

@[simp] private theorem done_swap {op} : Finished u (exchange e pc op) := by
  rintro _ _ ⟨_,_,_,_,rfl|⟨rfl,_⟩|⟨rfl,_⟩⟩ h <;> exact (h rfl).elim

@[simp] private theorem done_fence {op} : Finished u (fenceAt pc op) := by
  rintro _ _ rfl h; exact (h rfl).elim

@[simp] private theorem done_test {ls odd} : Finished u (observe pc ls odd) := by
  rintro _ _ ⟨_,_,rfl⟩ h; exact (h rfl).elim

@[simp] private theorem done_twins {ls rs} : Finished u (twins pc ls rs i j) := by
  rintro _ _ ⟨_,_,rfl⟩ h; exact (h rfl).elim

@[simp] private theorem done_arrive {ls} : Finished u (release pc ls i) := by
  rintro _ _ ⟨_,rfl⟩ h; exact (h rfl).elim

@[simp] private theorem done_group {fn} : Finished u (Matrix.collective e pc i fn) := by
  rintro _ _ ⟨_,_,_,_,_,_,_,rfl|⟨rfl,_⟩⟩ h <;> exact (h rfl).elim

@[simp] private theorem done_named {id wait} : Finished u (Prepare.named e pc id i wait) := by
  rintro _ _ ⟨_,_,_,_,rfl|⟨rfl,_⟩⟩ h <;> exact (h rfl).elim

@[simp] private theorem done_exit : Finished u Tile.leave := by
  rintro _ _ rfl h; exact (h rfl).elim

private def ending (e : Env Reg Location) (x k j b : Nat) :=
  Matrix.lastPair e e.lane x k j ++ Matrix.pickup x b 0 ++ Matrix.close e x

private theorem terminal (hu : u<2) :
    (ending e x k j b)[19+13*u]? = some (Matrix.signal (2110+30*u) x (160+8*u)) ∧
    ∀ y ∈ (ending e x k j b).drop (19+13*u), Finished u y := by
  rcases show u=0 ∨ u=1 by omega with rfl|rfl <;>
    simp [ending,Matrix.lastPair,Matrix.sums,Matrix.give,Matrix.only,Matrix.pickup,
      Matrix.close,List.forall_mem_cons]

private theorem terminal_steps (n : Nat) :
    ∃ es k' j', Matrix.rounds e e.lane x k j n = es ++ Matrix.lastPair e e.lane x k' j' := by
  induction n generalizing k j with
  | zero => exact ⟨[],k,j,rfl⟩
  | succ n ih =>
    obtain ⟨es,k',j',eq⟩ := ih (k:=k+1) (j:=j+1)
    exact ⟨_,k',j',by rw [Matrix.rounds,eq,← List.append_assoc]⟩

private theorem terminal_index (sched : Schedule c p f t b ι) (hu : u<2)
    (win : elect f t = (S.prog.env t).lane) :
    ∀ y ∈ (Matrix.working c p f t b).drop (ι (5+u)), Finished u y := by
  obtain ⟨es,k,j,eq⟩ := terminal_steps (e:=S.prog.env t) (x:=t.2.1.val)
    (k:=0) (j:=0) (Matrix.iterations c t.2.1.val b)
  let a := Matrix.opening c p t ++ Matrix.choices (S.prog.env t) c (params t) b ++
    Matrix.offsets c (words c p.ℓ) b ++ Matrix.initialScores (S.prog.env t)
      (S.prog.env t).lane t.2.1.val 0 0 ++ Matrix.nextScores (S.prog.env t)
      (S.prog.env t).lane t.2.1.val 0 0 ++ es
  unfold elect at win
  have final : Matrix.working c p f t b = a ++ ending (S.prog.env t) t.2.1.val k j c.batch := by
    simp only [Matrix.working,Matrix.visit,a,ending,win,eq,List.append_assoc]
  obtain ⟨found,after⟩ := terminal (e:=S.prog.env t) (x:=t.2.1.val) (k:=k) (j:=j)
    (b:=c.batch) hu
  have position : (Matrix.working c p f t b)[a.length+(19+13*u)]? =
      some (Matrix.signal (2110+30*u) t.2.1.val (160+8*u)) := by
    rw [final,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    exact found
  let ev := Access.signal (R:=Nat) (shared t.2.1.val (160+8*u) 8) (.mb 1 0) (.num 0)
  have key := index sched hu position (r:=⟨[[.issue .commit]],[[ev]]⟩) (m:=0)
    ⟨.num 0,rfl⟩ ⟨by simp,.num 0,by simp [ev]⟩
  rw [← key,final,← List.drop_drop,List.drop_left]
  exact after

theorem sum_before (sched : Schedule c p f t b ι) (hu : u<2)
    (get : (Matrix.working c p f t b)[j]?=some y)
    (shape : y.shape m r) (unit : r.unit ≠ [])
    (issue : Ev.issue (.mma (128+128*u) (128,128) false) ∈ r.own.flatten) : j < ι (5+u) := by
  by_contra! late
  have inside : y ∈ (Matrix.working c p f t b).drop (ι (5+u)) := by
    apply List.mem_of_getElem? (i:=j-ι (5+u))
    rw [List.getElem?_drop,Nat.add_sub_of_le late]
    exact get
  exact terminal_index sched hu (winner get shape unit) _ inside shape unit issue

end Lachesis.FA4SplitContext.Corr.Fix.Overlay
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Overlay.sum_before
