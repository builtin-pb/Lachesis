import Kernels.FA4SplitContext.MatrixFinishPulse

/-! # The warp has the same number of rendezvous on every lane

Guarded product and commit instructions alter script indices but
leave the meeting ordinals and the last two waits invariant. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {H : History c S p f a} {σ : Stall c S p f a} {b : σ.E}
  {r : Record} {pc i j k l m n u x : Nat} {o : Access Location Empty .thread}
  {xs : List (Entry Location)} {y : Entry Location}


namespace Finish

noncomputable def cmds (c : Call) (t : S.Thread) (mid : List (Entry Location)) :=
  beforeRead c t ++ mid ++ Matrix.close (S.prog.env t) t.2.1.val

structure Route (H : History c S p f a) (t : S.Thread) (xs : List (Entry Location))
    (n : Nat) : Prop where
  plan : (c.tickets c.batch ≤ t.2.1.val ∧ xs=resting c p t) ∨
    ∃ d, d<c.batch ∧ c.tickets d ≤ t.2.1.val ∧ t.2.1.val < c.tickets (d+1) ∧ xs=working c p f t d
  run : ∃ fuel, Corr.Fix.FitsRun H t xs fuel
  total : meetings xs = n
  bind : ∃ mid, xs = cmds c t mid ∧ ∀ y ∈ mid, Soft.Pulse (S.prog.env t) y

def Family (H : History c S p f a) (x n : Nat) :=
  ∀ t : S.Thread, t.1.val=1 → t.2.1.val=x → t.2.2.val/32=12 → ∃ xs, Route H t xs n

private theorem resting_eq : resting c p t =
    cmds c t (reads c p t ++ [read 1517 (params t 17) c.batch]) := by
  simp only [resting,opening,acquire,cmds,beforeRead,boot,reads,
    List.cons_append,List.nil_append,List.append_assoc]

private theorem working_eq (b : Nat) : working c p f t b =
    cmds c t (reads c p t ++ choices (S.prog.env t) c (params t) b ++ offsets c (words c p.ℓ) b ++
      visit (S.prog.env t) (Fin.ofNat 32 (f.ℓ.leader t.2.1.val (t.2.2.val/32) full))
        t.2.1.val 0 0 (iterations c t.2.1.val b) ++ pickup t.2.1.val c.batch 0) := by
  simp only [working,opening,acquire,cmds,beforeRead,boot,reads,
    List.cons_append,List.nil_append,List.append_assoc]

theorem family (F : Frame H) (E : W15.Election H) (x : Nat) : ∃ n, Family H x n := by
  obtain ⟨G,D,R⟩ := W15.inputs F E
  rcases lt_or_ge x (c.tickets c.batch) with live|idle
  · obtain ⟨b,⟨hb,lo,hi⟩,_⟩ := c.request_of_ticket live
    refine ⟨agendaEnd (activeOffers c x b),?_⟩
    intro t ht hx hw
    subst x
    obtain ⟨_,steps⟩ := H.issued.1 t
    obtain ⟨P⟩ := segment (issued_live H ht hw hb lo hi) steps
    have ok := exact_live F D G R ht hw (handles F _) hb lo hi P
    have plan := live_plan F D G R ht (handles F _ t ht rfl hw) hb hi
    refine ⟨_,.inr ⟨b,hb,lo,hi,rfl⟩,⟨_,_,P,ok.checked⟩,by simpa using plan.total,_,working_eq b,?_⟩
    simp only [List.forall_mem_append,offsets,pickup,List.forall_mem_cons,List.not_mem_nil,
      false_implies,implies_true,Soft.Pulse.observe,Soft.Pulse.arrive,Soft.Pulse.load,
      Soft.Pulse.twin,true_and,and_true]
    exact ⟨⟨reads_pulse,chosen⟩,body⟩
  refine ⟨agendaEnd (inactiveOffers c),?_⟩
  intro t ht hx hw
  subst x
  obtain ⟨_,steps⟩ := H.issued.1 t
  obtain ⟨P⟩ := segment (issued_idle H ht hw idle) steps
  have ok := exact_idle F D ht hw (handles F _) idle P
  have plan := idle_plan F D ht (handles F _ t ht rfl hw)
  exact ⟨_,.inl ⟨idle,rfl⟩,⟨_,_,P,ok.checked⟩,by simpa using plan.total,_,resting_eq,
    List.forall_mem_append.mpr ⟨reads_pulse,by simp [Soft.Pulse.load]⟩⟩

end Finish
end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Finish.family
