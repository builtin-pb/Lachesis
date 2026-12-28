import Kernels.FA4SplitContext.MatrixProgressBank

/-! # Every correction lane reaches the first lower-half release -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Soft (Pulse Prefix Missing)
open Soft.Link (Lane)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {σ : Stall c S p f a} {t u : S.Thread}
  {xs : List (Entry Location)} {xs' : S.Thread → List (Entry Location)} {group : S.Thread → Prop}
  {i j k m n x d : Nat} {lo hi : S.Thread → Nat} {y : Entry Location}
open Corr.Fix (Block turns)
open Soft.Link
variable {B : Block c} {h : Nat}

theorem opened (C : Soft.Certified σ.H) (K : Corr.Fix.Certified σ.H)
    (T : Team σ (Lane x 2) xs')
    (sp : ∀ ⦃t⦄, Lane x 2 t → startup c f t (t.2.2.val/32) ++ Corr.Fix.lead c p t <+: xs' t) :
    Reached σ (Lane x 2) xs' (fun t => (startup c f t (t.2.2.val/32)).length+3) := by
  let early (t : S.Thread) := [read 3321 (params t 17) c.batch,
    Tile.adjust (S.prog.env t) 3322 (some 1,.wg t.2.1.val (t.2.2.val/128))]
  let first (t : S.Thread) := (startup c f t (t.2.2.val/32)).length
  have start : Reached σ (Lane x 2) xs' first := by
    refine T.start ?_
    intro t lane
    obtain ⟨tail,eq⟩ := sp lane
    exact ⟨Corr.Fix.lead c p t ++ tail,by rw [←eq,List.append_assoc]⟩
  have initial {t : S.Thread} (lane : Lane x 2 t) := allocated T.rnd C K lane.launch
  have middle : Reached σ (Lane x 2) xs' (fun t => first t+2) := by
    refine start.chunk T (ys:=early) (fun _ h => initial h) ?_ (fun _ _ => rfl)
      (fun _ _ _ _ _ _ => rfl) ?_
    · intro t lane
      obtain ⟨tail,eq⟩ := sp lane
      rw [←eq,List.append_assoc]
      unfold first
      rw [List.drop_left]
      unfold Corr.Fix.lead Corr.Fix.scan
      exact ⟨_,rfl⟩
    intro t lane
    simp only [early,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
      Local.load,Local.wg,and_true]
  have get {t : S.Thread} (lane : Lane x 2 t) : (xs' t)[first t+2]? =
      some (Prepare.named (S.prog.env t) 3323 2 416 true) := by
    rw [← List.getElem?_drop]
    obtain ⟨tail,eq⟩ := sp lane
    unfold first
    rw [←eq,List.append_assoc,List.drop_left]
    rfl
  refine middle.bar T (id:=fun _ => 2) (pc:=3323) (n:=416) (post:=fun _ => True)
    (full_:=True) (fun _ h => get h) (by intros; trivial) ?_ (by intros; trivial)
  intro t lane pend
  obtain ⟨_,_,_,_,_,i,b,wait,_,a,at_,r,hs,hr,k,l,o,ev,hit,held⟩ := pend
  have eq := Option.some.inj (at_.symm.trans (get lane))
  subst a
  obtain ⟨seen,miss|⟨s,v,_,pc,rec_,arr,test⟩⟩ :=
    Finish.named_wait T.rnd lane.launch wait hr hs ev hit held
  · exact ⟨seen,.inl miss⟩
  have raw : Gate.Hit σ.H t i 0 := ⟨s,v,true,rec_,by rw [pc];rfl,by simp⟩
  have bar : (S.prog.env t).bar 2 = Gate.loc t.2.1.val := by rw [History.bar,lane.launch];rfl
  rw [bar] at test
  have inc : ownAt σ.H.runs t i 2 0 = some (Gate.inc t.2.1.val (v.own 2)) := by
    rw [ownAt,rec_,bar];rfl
  exact (Gate.incomplete σ.frame lane.launch wait.1 (T.rnd.blocked t lane.launch b wait)
    raw test inc (initial lane)).elim

end Lachesis.FA4SplitContext.Tile.Matrix.Progress
