import Kernels.FA4SplitContext.InputMap
import Kernels.FA4SplitContext.InputCorr
import Kernels.FA4SplitContext.CopyVisit

/-! # A tensor copy issue itself touches no input. The unit holds the reads. -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Flow Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x : Entry Location}
  {pc i j b n o m u : Nat} {l : Location} {v : Val} {fp : List Location}
  {xs ys : List (Entry Location)}
open Loader Strip
variable {k fk : KLaunch} {winner : Fin 32} {h top y r z : Nat}

theorem directIssue {buf} :
    Loads c p t (direct pc c k i buf n j y h o u) := by
  rintro _ _ ⟨_,_,rfl⟩ x mem _
  simp [tileRec] at mem

theorem indirectIssue : Loads c p t (indirect pc c k fk i n j y h o u) := by
  rintro _ r ⟨_,_,_,⟨tail,eq,clean⟩,_⟩ x mem _
  rw [eq] at mem
  simp only [List.flatten_cons,List.mem_append,List.mem_singleton,List.mem_flatten] at mem
  rcases mem with no|⟨z,hz,ha⟩
  · cases no
  simp [clean _ hz] at ha

theorem send (ok : Loads c p t x) :
    Range c p t (byWinner (S.prog.env t) winner pc x) := by
  unfold byWinner
  split <;> simp only [cons,nil,meeting,ok,true_and]

theorem loops : Range c p t (moreKeys c k fk (S.prog.env t) winner i b h top n j r) := by
  induction n generalizing j r with
  | zero => exact nil
  | succ n ih =>
    simp only [moreKeys,issuePair,beginKV,Loader.keys,values,append,cons,test,ih,send directIssue,send indirectIssue,send post,
      directIssue,indirectIssue,post,true_and]

theorem transfer : Range c p t (Loader.copies (S.prog.env t) winner c k fk i b j h y r z) := by
  have acq : Range c p t (acquireAt c i b y) := by
    unfold acquireAt
    split <;> simp only [cons,nil,fence,true_and]
  simp only [Loader.copies,beginKV,beginQ,Loader.keys,Loader.queries,values,append,cons,test,send directIssue,send indirectIssue,send post,
    directIssue,indirectIssue,post,acq,loops,true_and]

theorem finish : Range c p t (Loader.finish c (S.prog.env t) winner t.2.1.val j) := by
  simp only [Loader.finish,append,cons,test,send post,post,quad,drainEnd,true_and]

theorem loaderActive (H : History c S p f a) (ht : t.1.val=1) (hb : b<c.batch) :
    Range c p t (Loader.active c p f t b) := by
  simp only [Loader.active,loadTile,Loader.offsets,Loader.segment,append,cons,nil,mapStart H ht,
    p17 H ht,Input.queries hb.le,Input.keys hb.le,Input.keys hb,update,transfer,finish,true_and]

end Lachesis.FA4SplitContext.Tile.Input
