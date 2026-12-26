import Kernels.GemmFp4.RingEvents
import Kernels.GemmFp4.RingOrders

/-! # The order from a load to matrix work -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec Stall
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {e f g w : E}
  {u k n m : Nat} {t : Thread ℓ} {c : Slot} {name : E → Name (Thread ℓ) Loc}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)
  (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))
  (inj : Function.Injective name)

  {p p' : Spot} {N j q : Nat} {r r' : StepOut Loc}
  {t' : Thread ℓ} {N' q' m' o : Nat} {x y i i' s : E} {op : AsyncOp}
  (cover : ∀ v, ((ℓ.prog text.program).evAt runs v).isSome → ∃ e, name e = v)

include hx in
theorem signal_cta {a : Nat} {up : Upd} {z : Val} (own : X.ev i = .own t (t,m) k (.issue op)) (ev : X.ev e = .unit i (.signal (bytes u a 8) up z)) :
    X.ctaOf e = u := by
  have := octet_home hx u a
  simp only [Exec.ctaOf,Exec.thOf,ev,own,Access.signal,bytes,Dynamic.bytes,List.range_succ_eq_map,List.map_cons,List.find?_cons,Nat.add_zero,this.1,decide_true,Option.map_some,this.2,Option.getD_some]

/-! ## The three orders -/

theorem Fill.done (F : Fill X runs name t N q m x i s) : X.CompletedBy x s := by
  obtain ⟨tx,z,ev⟩ := F.signal
  exact ⟨F.access.mem,.inl ⟨⟨i,F.unit,by rw [issueOf,ev]⟩,by simp [Exec.obj,acc?,ev,Access.signal]; rfl⟩⟩


def gates : List (Nat × Fence) := [(465,.thread .release .cta),(466,.restricted (.sharedCta false)),(467,.tcAfter)]

include a h hr hx ad
theorem Did.gate (D : Did runs t (inStep ℓ N q) m r) (late : 467 < q)
    (lead : Lead t (wins ℓ t)) (lt : N < turns ℓ (pair t) * steps ℓ)
    (W : Did runs t (inStep ℓ N 464) n r') {P : Ev Loc}
    (wait : X.ev w = .own t (t,n) 1 P) {g : Nat × Fence} (use : g ∈ gates) :
    ∃ k f, X.ev f = .own t (t,k) 0 (.fence g.2) ∧ X.po w f ∧
      ∀ e k' z, X.ev e = .own t (t,m) k' z → X.po f e := by
  obtain ⟨w4,r0,_⟩ := lead
  have made {g : Nat} (line : g ∈ [465,466,467]) : Made t (wins ℓ t) (inStep ℓ N g) :=
    (calls_step h (by omega) ((by decide : ∀ q ∈ [465,466,467], q ∈ control) g line)).mpr
      ⟨lt,by simp only [List.mem_cons,List.not_mem_nil,or_false] at line
             rcases line with rfl|rfl|rfl <;> simp [Role.inStep,role,w4,r0]⟩
  obtain ⟨c,hc,_,pc⟩ := D.slot
  obtain ⟨v,hv,_,pv⟩ := W.slot
  have spec : g.1 ∈ [465,466,467] ∧ 464 < g.1 ∧ g.1 ≤ 467 ∧
      ∀ x, callAt t (inStep ℓ N g.1) x = .fence g.2 := by
    simp only [gates,List.mem_cons,List.not_mem_nil,or_false] at use
    rcases use with rfl|rfl|rfl <;> exact ⟨by decide,by decide,by decide,fun _ => rfl⟩
  obtain ⟨line,lo,hi,call⟩ := spec
  obtain ⟨k,b,f,km,hb,pb,hf⟩ := (Window.full hx).fenced a h hr ad (fun _ => le_rfl)
    (List.getElem?_eq_some_iff.mp D.row).1.le hc (made line)
    (by rw [pc];exact step_lt (.inr ⟨rfl,by omega⟩)) call
  have nk := (sorted_index (tape_sorted _ _) hv hb).1.mp (by rw [pv,pb];exact step_lt (.inr ⟨rfl,lo⟩))
  exact ⟨k,f,hf,hx.upTo.order wait hf (.inl nk),fun _ _ _ ev => hx.upTo.order hf ev (.inl km)⟩

include named inj
theorem Fill.heard (F : Fill X runs name t N q m x i s) (w5 : kind t = 5)
    (D : Did runs t' (inStep ℓ N' 464) m' r') (lead : Lead t' (wins ℓ t'))
    (same : pair t' = pair t) (stage : N % 5 = N' % 5) (le : N ≤ N') {z : Val}
    (ev : X.ev w = .own t' (t',m') 1 (.acc ⟨(Word.full (pair t') (N'%5)).fp,.read (.strong .acquire .cta)
      (.wait (.parity ((N'/5+1) % 2 == 0))) z⟩)) : X.BasePath s w := by
  have due : (rank t,q) ∈ due (.full (pair t) (N % 5)) := by
    have all : ∀ q ∈ ships, ∀ r < 2, (r,q) ∈ GemmFp4.due (.full 0 0) := by decide
    exact all q F.ship _ (rank_lt t)
  have ne : q ≠ 244 := (by decide : ∀ q ∈ ships, q ≠ 244) q F.ship
  obtain ⟨_,d⟩ := F.did
  have real : Word.Real ℓ (.full (pair t) (N%5)) := ⟨h.pair_lt t,by omega⟩
  have pay : Pays ℓ (.full (pair t) (N%5)) (N/5) (rank t,q) t (inStep ℓ N q) (.unit 0 2) :=
    ⟨w5,rfl,rfl,by rw [Nat.div_add_mod],(ite_eq_right ne).symm⟩
  have ask : Asks ℓ (.full (pair t) (N%5)) (N'/5+1) t' (inStep ℓ N' 464) :=
    ⟨lead.warp,lead.first,same,N'/5,rfl,by rw [stage,Nat.div_add_mod]⟩
  rw [same,←stage] at ev
  have path := (saw a h hr hx ad named inj (d.arr real due pay F.signalName) (D.wait real ask ev) (by omega)).2
  obtain ⟨tx,z',sig⟩ := F.signal
  refine signal_heard sig ev ?_ path
  rw [signal_cta hx F.issue sig,hx.own_cta ev,← same]
  exact home_even lead.first

theorem Fill.used (F : Fill X runs name t N q m x i s) (w5 : kind t = 5)
    (U : Used X runs t' N' q' m' u o y i') (lead : Lead t' (wins ℓ t'))
    (lt : N' < turns ℓ (pair t') * steps ℓ) (at_ : other t = u) (stage : N % 5 = N' % 5)
    (le : N ≤ N') : X.Cause x y := by
  obtain ⟨_,D⟩ := U.did
  have late : 467 < q' := (by decide : ∀ q ∈ feeds, 467 < q) q' U.feed
  obtain ⟨_,_,w,_,_,D₁,ev⟩ := D.gated a h hr hx ad (by omega) lead lt
  obtain ⟨_,f,hf,wf,fi⟩ := D.gate a h hr hx ad late lead lt D₁ ev (g := (467,.tcAfter)) (by decide)
  obtain ⟨op,com,issue⟩ := U.issue
  have rl := rank_lt t
  have same : pair t' = pair t := by rw [← U.near,← at_]; unfold other; omega
  subst at_
  refine F.access.before U.access (fun e => U.reads (e ▸ F.writes.1))
    (F.done.reach.path ((F.heard a h hr hx ad named inj w5 D₁ lead same stage le ev).trans
      (path_after hf wf (fi _ _ _ issue) ?_ (Exec.allocator_read ev)))) U.unit
  rw [Exec.tcgen05,issue]; cases op <;> first | rfl | cases com

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Fill.used
