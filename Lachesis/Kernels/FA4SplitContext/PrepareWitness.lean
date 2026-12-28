import Kernels.FA4SplitContext.PrepareBefore

/-! # The two writes that supply the shared sum -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow Exec
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {i j m n pc k : Nat} {z z' : State}
  {r : StepOut (Option Nat × Loc)} {v : Val} {x : Entry (Option Nat × Loc)}

theorem at_barrier {env : Env Reg (Option Nat × Loc)} {u : Told}
    (h : (barrier env i).shape m (Dispatch.Bar.arrival env pc n u)) :
    pc = i := by
  obtain ⟨ins,first,_⟩ := reported_bar h
  change some (Ev.meet (env.meet full n) ⟨pc,0⟩ u.ins) = _ at first
  exact (Offer.mk.inj (Ev.meet.inj (Option.some.inj first)).2.1).1

private theorem actual_barrier (R : Role H t m x) {v : Told}
    (h : x.shape m (Dispatch.Bar.arrival (S.prog.env t) pc n v)) :
    x = barrier (S.prog.env t) pc := by
  cases R with
  | plain _ quiet =>
    exact (quiet _ h _ _ _ (.head _)).elim
  | shfl eq =>
    subst x
    obtain ⟨s,u,_,_,h⟩ := h
    rcases h with h|⟨h,_⟩|⟨h,_⟩ <;>
      have he := congrArg (fun r => r.own.length) h <;>
      simp [Dispatch.Bar.arrival,StepOut.fail,syncEvs,barEvs] at he
  | bar eq =>
    subst x
    rw [at_barrier h]

theorem exact_arrival (F : Frame H) (ht : t.1.val = 0)
    (P : OpenPath H t z) (Q : Path H t z')
    {e : H.E} {y} (ev : H.X.ev e = .own t (t,i) k y) (bar : H.barAt t i)
    (tag : Marks P i (barrier (S.prog.env t) 88)) :
    Marks Q i (barrier (S.prog.env t) 88) := by
  obtain ⟨pc,m,v,hr⟩ := bar
  have site : pc = 88 := by
    obtain ⟨a,n,mark,hx,shape⟩ := open_mark F ht P ev hr
    rcases (slot hx).arrival shape with rfl|rfl
    · exact (Nat.lt_irrefl _ ((mark.pc tag (open_order ..)).mpr (by change 24 < 88; decide))).elim
    · exact at_barrier shape
  subst pc
  have before := exact_before F ht P Q tag (by change 88 ≤ 89; decide) hr ev
  obtain ⟨a,n,mark,R,shape⟩ := actual ht Q hr (by intro h; cases h) before
  rwa [← actual_barrier R shape]

def increment (w : Nat) (v : Val) : Op Empty .thread :=
  .rmw (.strong (.relaxed,.relaxed) .gpu) (.atom (.alu (.add 32)) [w] 4) (some .ret) v

theorem posted (F : Frame H) (ht : t.1.val = 0) (hu : u.1.val = 0)
    (lead : tid u = 0)
    {e : H.E} (ev : H.X.ev e = .own t (t,i) 0 (.acc ⟨scratch,.read .weak .ret v⟩))
    (read : (H.runs t)[i]? = some ⟨[[.acc ⟨scratch,.read .weak .ret v⟩]],[]⟩) :
    ∃ w j y, H.X.ev w = .own u (u,j) 0 (.acc ⟨scratch,increment c.work y⟩) ∧
      H.X.Cause w e := by
  obtain ⟨_,⟨P⟩⟩ := openPath H hu
  obtain ⟨_,⟨Q⟩⟩ := path H hu
  obtain ⟨d,q,y,bar,tag,hd,no,after⟩ := ordered_arrival F ht hu ev read P
  have mark := exact_arrival F hu P Q hd bar tag
  obtain ⟨j,lt,_,w,m,hr,shape,_⟩ := mark.prior (pc_order ..)
    (exact_leader c p lead).2 (by change 87 < 88; decide)
  obtain ⟨uval,rfl⟩ := shape
  have step : ownAt H.runs u j 0 0 =
      some (.acc ⟨scratch,increment c.work uval⟩) := by rw [ownAt,hr]; rfl
  obtain ⟨w,hw⟩ := H.earlier hd (.inl lt) step
  have wd := CausalPo.ordinary (H.po hw hd (.inl lt)) (by simp [tcgen05,hw,increment]) no
  exact ⟨w,j,_,hw,H.ok.base_cause (wd.base.trans after)
    (by simp [proxy,hw,increment]) (by simp [proxy,ev]) (by simp [address,Ev.fp,hw,ev])⟩

end Lachesis.FA4SplitContext.Prepare
