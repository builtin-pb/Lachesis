import Kernels.FA4SplitContext.MatrixProgressWait
import Kernels.FA4SplitContext.RelayReceipt
import Kernels.FA4SplitContext.W15LoaderPath
import Kernels.FA4SplitContext.W15Reached

/-! # Relay lanes consume the stop packet on live tickets -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Corr.Fix (Block turns)
open Soft.Feed (MatrixLane UnitAt Commit Port)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {σ : Stall c S p f a} {t u l : S.Thread} {B : Block c}
  {i j k m n x d h a' pc off : Nat} {y : Entry Location}
  {xs ys : List (Entry Location)} {e : Env Reg Location} {winner : Fin 32}
  {r : Record} {b : σ.E}

def AtWarp (x d : Nat) (t : S.Thread) :=
  t.1.val=1 ∧ t.2.1.val=x ∧ t.2.2.val/32=d

theorem group {xs : S.Thread → List (Entry Location)} (rnd : σ.Round 1) (x d : Nat)
    (path : ∀ ⦃t⦄, AtWarp x d t → ∃ n, Corr.Fix.FitsRun σ.H t (xs t) n) :
    Team σ (AtWarp x d) xs :=
  ⟨rnd,fun _ h => h.1,fun _ _ lane hv vx vw =>
    ⟨hv,vx.trans lane.2.1,vw.trans lane.2.2⟩,path⟩

theorem relay_live (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (ht : t.1.val=1) (hw : t.2.2.val/32=13)
    (hb : d<c.batch) (lo : c.tickets d ≤ t.2.1.val) (hi : t.2.1.val < c.tickets (d+1)) :
    Corr.Fix.FitsRun H t (Relay.active c p f t d) 199 := by
  obtain ⟨z,run⟩ := H.issued.1 t
  obtain ⟨P⟩ := segment (Relay.active_warp H ht hw hb lo hi) run
  exact ⟨z,P,W15.Exact.checked (W15.Relay.live F D G ht hw hb lo hi P)⟩

private noncomputable def early (c : FA4SplitContext.Call) (p : Launched) (t : S.Thread) :=
  adjust (S.prog.env t) 180 (some 1,.wg t.2.1.val (t.2.2.val/128)) ::
    Relay.scan (S.prog.env t) c (words c p.ℓ) (params t)

private theorem split : Relay.setup c p f t=startup c f t 13 ++ early c p t := by
  rw [Relay.setup,Relay.opening,List.append_assoc];rfl

private theorem early_work :
    meetings (early c p t)=8 ∧ ∀ y ∈ early c p t, Local (S.prog.env t) y := by
  simp only [early,Relay.scan,Tile.loads,Prepare.fetch,Tile.requestCount,Tile.rounds]
  split_ifs <;> constructor <;> first | rfl |
    simp only [List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,Local.wg,Local.meeting,Local.load,true_and,and_true]

variable (C : Soft.Certified σ.H) (K : Corr.Fix.Certified σ.H)
  (rnd : σ.Round 1) (ht : t.1.val=1) (hw : t.2.2.val/32=13)
include C K rnd ht hw

private theorem relay_idle (idle : c.tickets c.batch ≤ t.2.1.val) : σ.Finished t := by
  obtain ⟨G,D,R⟩ := W15.inputs σ.frame (W15.election_stall σ)
  let xs (u : S.Thread) := Relay.setup c p f u ++ [Tile.leave]
  have T : Team σ (AtWarp t.2.1.val 13) xs := by
    refine group rnd _ _ ?_
    rintro u ⟨hu,hx,hw⟩
    have high := idle.trans_eq hx.symm
    obtain ⟨z,run⟩ := σ.H.issued.1 u
    obtain ⟨P⟩ := segment (Relay.idle_warp σ.H hu hw high) run
    exact ⟨_,z,P,W15.Exact.checked (W15.Relay.resting σ.frame D hu hw high P)⟩
  have eq {u : S.Thread} (lane : AtWarp t.2.1.val 13 u) :
      xs u=startup c f u (u.2.2.val/32) ++ (early c p u ++ [Tile.leave]) := by
    unfold xs
    rw [split,lane.2.2,List.append_assoc]
  have start := T.start (fun _ lane => ⟨_,(eq lane).symm⟩)
  refine T.finished ⟨ht,rfl,hw⟩ (start.chunk T (ys:=fun u => early c p u ++ [Tile.leave])
    (fun _ l => allocated rnd C K l.1) ?_ ?_ ?_ ?_)
  · intro u lane
    rw [eq lane,List.drop_left]
  · intro u lane
    rw [eq lane,List.length_append]
  · intro u v _ _ _ _
    rw [W15.meetings_append,W15.meetings_append,early_work.1,early_work.1]
  intro u _
  exact List.forall_mem_append.mpr ⟨early_work.2,by simp [Local.endStep]⟩

theorem relay (W : W15.Returns σ.H) : σ.Finished t := by
  obtain ⟨G,D,R⟩ := W15.inputs σ.frame (W15.election_stall σ)
  rcases lt_or_ge t.2.1.val (c.tickets c.batch) with live|idle
  case inr => exact relay_idle C K rnd ht hw idle
  obtain ⟨d,⟨hb,lo,hi⟩,_⟩ := Call.request_of_ticket live
  let xs (u : S.Thread) := Relay.active c p f u d
  let ys (u : S.Thread) := early c p u ++ Relay.choices (S.prog.env u) c (params u) d
  let stop (u : S.Thread) := Relay.stop (shared u.2.1.val) c.batch
  let pos (u : S.Thread) := (startup c f u (u.2.2.val/32)).length + (ys u).length
  have T : Team σ (AtWarp t.2.1.val 13) xs := by
    refine group rnd _ _ ?_
    rintro u ⟨hu,hx,hw⟩
    exact ⟨_,relay_live σ.frame D G hu hw hb (lo.trans_eq hx.symm) (hx.trans_lt hi)⟩
  have eq {u : S.Thread} (lane : AtWarp t.2.1.val 13 u) :
      xs u=startup c f u (u.2.2.val/32) ++ (ys u ++ stop u) := by
    simp only [xs,ys,stop,Relay.active,split,lane.2.2,List.append_assoc]
  have start := T.start (fun _ l => ⟨_,(eq l).symm⟩)
  have lead : Reached σ (AtWarp t.2.1.val 13) xs pos := by
    refine start.chunk T (ys:=ys) (fun _ l => allocated rnd C K l.1) ?_ (by intros;rfl) ?_ ?_
    · intro u lane
      rw [eq lane,List.drop_left]
      exact ⟨_,rfl⟩
    · intro u v _ _ _ _
      unfold ys
      rw [W15.meetings_append,W15.meetings_append,early_work.1,early_work.1]
      unfold Relay.choices Relay.prior
      split <;> rfl
    intro u _
    refine List.forall_mem_append.mpr ⟨early_work.2,?_⟩
    unfold Relay.choices Relay.prior
    split <;> simp [Local.meeting,Local.load]
  have seen {u : S.Thread} (lane : AtWarp t.2.1.val 13 u) :
      (xs u).drop (pos u)=stop u := by
    unfold pos
    rw [eq lane,←List.drop_drop,List.drop_left,List.drop_left]
  have read := lead.observe (pc:=358) (o:=2368) (odd:=false) (by
      intro u l
      rw [←Nat.add_zero (pos u),←List.getElem?_drop,seen l];rfl)
    (by
      rintro u l i b wait ⟨_,_,ev,raw⟩
      exact W15.full_answer D G l.1 (rnd.blocked _ l.1 _ wait) wait.1 ev raw
        (Soft.published D G W rnd l.1 (l.2.1.trans_lt live)))
  refine T.finished ⟨ht,rfl,hw⟩ (read.chunk T
    (ys:=fun u => W15.Relay.rest u.2.1.val c.batch)
    (fun _ l => allocated rnd C K l.1) ?_ ?_ (by intros;rfl) ?_)
  · intro u l
    rw [←List.drop_drop,seen l]
    exact List.prefix_rfl
  · intro u l
    have len := congrArg List.length (seen l)
    rw [List.length_drop] at len
    change (xs u).length-pos u=4 at len
    change (xs u).length=pos u+1+3
    omega
  intro u _
  simp [W15.Relay.rest,Local.load,Local.endStep,Local.arrive]

end Lachesis.FA4SplitContext.Tile.Matrix.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Progress.relay
