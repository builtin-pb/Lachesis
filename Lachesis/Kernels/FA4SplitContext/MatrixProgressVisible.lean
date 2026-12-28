import Kernels.FA4SplitContext.MatrixProgressElection
import Kernels.FA4SplitContext.MatrixProgressAwake

/-! # A visible issue between consecutive warp meetings -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Corr.Fix (Block turns)
open Soft.Feed (MatrixLane UnitAt Commit Port)
open Index (takeKV giveKV)
open Leader (base)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {σ : Stall c S p f a} {t u l : S.Thread} {B : Block c}
  {i j k m n x d h a' pc off : Nat} {y : Entry Location}
  {xs ys : List (Entry Location)} {e : Env Reg Location} {winner : Fin 32}
  {r : Record} {b : σ.E}

def Picking (B : Block c) (t : S.Thread) (m i off : Nat) :=
  Election (S.prog.env t) t.2.1.val (visit (S.prog.env t) (S.prog.env t).lane t.2.1.val
    0 0 (Soft.size B-1)) i m off

namespace Drive
variable (A : Drive σ B t)
include A

theorem site (pick : Picking B t m i off) :
    Election (S.prog.env t) t.2.1.val (working c p f t B.b) (base c p t B.b+i)
      (shift c B.b + m) off := by
  have win := A.main.won
  unfold Soft.lead at win
  rw [working,win,A.main.turns]
  have count := count_front σ.frame A.main.domains A.main.receipt A.main.lane.1
    A.main.lane.2.2 B.hb
  unfold Picking at pick
  exact ((pick.lift (j:=base c p t B.b) rfl count).extend).extend

theorem visible (pick : Picking B t m i off) (reached : Awake σ t B n)
    (le : m≤n) :
    A.main.Done i ∧ ∃ v q e, UnitAt σ.H t (A.main.pos i) (shared t.2.1.val off 8) v q e := by
  have where_ := A.site pick
  obtain ⟨pc,get⟩ := where_.send
  have present : A.main.Done i ∧ ∃ r, (σ.H.runs t)[A.main.pos i]?=some r ∧
      (signal pc t.2.1.val off).shape
        (meetings ((working c p f t B.b).take (base c p t B.b+i))) r ∧
      σ.H.Visible t (A.main.pos i) r := by
    rcases A.bank.round.peers t A.bank.launch with fin|⟨b,wait⟩
    · have lt : A.main.Done i := by
        unfold Reader.Done
        rw [terminal A.main.path A.main.ok fin]
        exact (List.getElem?_eq_some_iff.mp get).1
      obtain ⟨r,hr,_,shape,_⟩ := Combine.ran A.main.path lt get
      obtain ⟨_,_,_,ev⟩ := fin
      exact ⟨lt,r,hr,shape,History.Present.visible σ.H (σ.H.exit_last ev).1 hr⟩
    obtain ⟨s,j,k,y,pt,ev,pend⟩ :=
      boundary A.main.path A.main.ok A.bank.round A.bank.launch wait
    have lt : base c p t B.b+i<j := by
      rcases lt_trichotomy (base c p t B.b+i) j with lt|eq|gt
      · exact lt
      · subst j
        obtain ⟨_,_,_,_,_,_,_,_,_,x,hx,_,shape,_,g,d,o,_,mem,block⟩ := pend
        cases Option.some.inj (hx.symm.trans get)
        obtain ⟨_,rfl⟩ := shape
        cases g <;> cases d <;> simp at mem
      exact ((where_.earlier gt).not_ge ((Nat.add_le_add_left le _).trans
        (reached A.main.lane pend))).elim
    obtain ⟨small,r,hr,shape,_⟩ := pt.prior lt get
    exact ⟨lt.trans_le (pt.through le_rfl).1,r,hr,shape,W15.stage_before wait.1 ev small hr⟩
  obtain ⟨ok,_,hr,⟨v,rfl⟩,vis⟩ := present
  obtain ⟨q,ev⟩ := vis (k:=0) (j:=0) (x:=.issue .commit) rfl
  obtain ⟨ix,U,_⟩ := σ.units hr ev
  exact ⟨ok,v,q,ix 0,ev,U 0 _ rfl,hr⟩

theorem prevents {fp : List Location} {odd : Bool}
    (lane : MatrixLane t.2.1.val u) (pend : Pending σ u (working c p f u B.b) j)
    (get : (working c p f u B.b)[j]?=some (Tile.observe pc fp odd))
    (pick : Picking B t m i off)
    (lt : meetings ((working c p f u B.b).take j) < shift c B.b+m)
    (done : A.main.Done i) {v q e}
    (post : UnitAt σ.H t (A.main.pos i) (shared t.2.1.val off 8) v q e) :
    False := by
  have where_ := A.site pick
  have pos := where_.positive
  obtain ⟨_,elect⟩ := where_.meet
  have pt : Combine.Point A.main.path (A.main.pos i) (base c p t B.b+i) := .inl ⟨done,rfl⟩
  have met := crossed A.bank.launch post.issuer pt (by omega) elect
  rw [←where_.rank] at lt
  exact pend.uncrossed lane.1 A.bank.launch lane.2.1 (lane.2.2.trans A.main.lane.2.2.symm)
    get (A.bounded lane) (Nat.le_of_lt_succ lt) met

end Drive
end Lachesis.FA4SplitContext.Tile.Matrix.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Progress.Drive.visible
