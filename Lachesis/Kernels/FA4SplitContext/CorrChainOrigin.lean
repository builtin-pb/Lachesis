import Kernels.FA4SplitContext.CorrChainScript
import Kernels.FA4SplitContext.CorrOverlayFinal
import Kernels.FA4SplitContext.MatrixProduct

/-! # Locate any matrix product in a visible prefix -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Guard
open Front Flow Exec Prepare Tile Matrix
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {i j m : Nat} {r : Record}
  {e z : H.E} {o : Access Location H.E .unit} {tag : AsyncOp}

private theorem raw {tm ac : Bool} {col n av bv pc : Nat} {A K : List Location}
    (U : H.Units) (lane : Soft.Feed.MatrixLane t.2.1.val t)
    (ev : H.X.ev z=.own t (t,i) 0 (.issue tag))
    (hr : (H.runs t)[i]?=some r)
    (shape : (multiply pc t.2.1.val (Matrix.op tm ac col n av bv) A K).shape m r) :
    ∃ P : ProductEvents H, P.issue=z ∧ Product H t i tm ac col n A K P := by
  have eq : tag=.mma col (128,n) false := by
    obtain ⟨_,k,h,at_⟩ := H.own ev
    cases h
    obtain ⟨_,_,_,_,rfl⟩ := shape
    cases k
    · rw [ownAt,hr] at at_
      have ans : some (Ev.issue (.mma col (128,n) false) : Ev Location) =
          some (.issue tag) := at_
      exact (Ev.issue.inj (Option.some.inj ans)).symm
    simp [ownAt,hr] at at_
  rw [eq] at ev
  exact emitted U ev lane hr shape

theorem origin
    (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (U : H.Units) (ht : t.1.val=1) (warp : t.2.2.val/32=12)
    {col dims ws} (ev : H.X.ev z=.own t (t,i) 0 (.issue (.mma col dims ws)))
    (unit : H.X.ev e=.unit z o) :
    Soft.lead f t=(S.prog.env t).lane ∧
    ∃ b st n, ∃ Q : Combine.Path H t (Matrix.working c p f t b) st n,
      Combine.Checked Q (Matrix.working c p f t b).length ∧
      ∃ j, Combine.Point Q i j ∧
      ∃ P : ProductEvents H, P.issue=z ∧
       ((∃ pc u k d, u<2 ∧ (Matrix.working c p f t b)[j]?=some (Matrix.score pc t.2.1.val u k d) ∧
          Product H t i false (decide (d ≠ 0)) (64*u) 64
            (qBytes t.2.1.val u d) (kBytes t.2.1.val k d) P) ∨
        (∃ pc u k d ac, u<2 ∧ d<4 ∧ (Matrix.working c p f t b)[j]?=some (Matrix.sum pc t.2.1.val u k d ac) ∧
          Product H t i true ac (128+128*u) 128
            (cells t.2.1.val (32+64*u+8*d) 8) (vBytes t.2.1.val k d) P ∧
          Watched t.2.1.val u j (Matrix.working c p f t b))) := by
  obtain ⟨_,_,r,_,hr,noisy,issued⟩ := H.issuer unit
  cases issued.symm.trans ev
  obtain ⟨xs,st,n,Q,exact_,ph⟩ :=
    Matrix.visible F D G R ht warp (Matrix.handles F t.2.1.val)
  obtain ⟨j,y,pt,get,shape⟩ := Combine.at_point Q (exact_.checked.seen ev) hr
    (by rintro rfl; exact noisy rfl)
  rcases ph with ⟨_,rfl⟩|⟨b,_,_,_,rfl⟩
  · exact (noisy (rest _ (List.mem_of_getElem? get) shape)).elim
  refine ⟨Overlay.winner get shape noisy,b,st,n,Q,exact_.checked,j,pt,?_⟩
  have lane : Soft.Feed.MatrixLane t.2.1.val t := ⟨ht,rfl,warp⟩
  rcases work get with (no|⟨_,_,rfl⟩|⟨_,_,_,_,hu,rfl⟩)|⟨_,_,_,_,_,hu,hd,rfl,watch⟩
  · exact (noisy (no shape)).elim
  · obtain ⟨_,k,h,hx⟩ := H.own ev
    cases h
    obtain ⟨_,rfl⟩ := shape
    cases k <;> simp [ownAt,hr] at hx
  · unfold Matrix.score at shape
    obtain ⟨P,hp,prod⟩ := raw U lane ev hr shape
    exact ⟨P,hp,.inl ⟨_,_,_,_,hu,get,prod⟩⟩
  unfold Matrix.sum at shape
  obtain ⟨P,hp,prod⟩ := raw U lane ev hr shape
  exact ⟨P,hp,.inr ⟨_,_,_,_,_,hu,hd,get,prod,watch⟩⟩

end Lachesis.FA4SplitContext.Corr.Fix.Guard
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Guard.origin
