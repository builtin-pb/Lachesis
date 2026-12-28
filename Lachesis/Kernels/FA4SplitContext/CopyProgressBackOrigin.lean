import Kernels.FA4SplitContext.CopyProgressBack
import Kernels.FA4SplitContext.MatrixRingOrder

/-! # The unique Q return and its two adjacent observations
A visible return has a prior successful Q wait. A returned last V
also entails both Q returns. -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Progress.Back
open Front Flow Prepare Exec
open Dispatch (Location)
open Matrix (Reader visit signal)
open Matrix.Leader (base)
open Corr.Fix (Block)
open Soft.Feed (UnitAt)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c}
  {i j k u n : Nat} {M : Reader H B t} {e w : H.E}

def Posted (M : Reader H B t) (u : Nat) (e : H.E) :=
  M.Done (at_ (Soft.size B-1) u) ∧ ∃ v q, UnitAt H t (M.pos (at_ (Soft.size B-1) u))
    (shared t.2.1.val (16+8*u) 8) v q e

private theorem site (M : Reader H B t) (hu : u<2) :
    (Matrix.working c p f t B.b)[base c p t B.b+at_ (Soft.size B-1) u]? =
      some (signal (2066+4*u) t.2.1.val (16+8*u)) := by
  apply M.get
  apply Matrix.Index.in_pair le_rfl
  simp only [Matrix.Index.pair,if_pos rfl,Matrix.lastPair,Matrix.give,Matrix.only,
    List.cons_append,List.nil_append]
  interval_cases u <;> rfl

theorem sender (M : Reader H B t) (hu : u<2)
    (post : Low.Sender H t.2.1.val (16+8*u) e) : Posted M u e := by
  rcases all_regions M.frame M.domains M.setup M.receipt
      (by omega) (by omega) (by omega) post with ⟨bad,_⟩|⟨_,l,i,q,v,ht,hx,hw,sig⟩
  · omega
  obtain rfl := M.lane_eq ht hx hw sig.issuer sig.source (by simp)
  obtain ⟨j,y,pt,get,shape⟩ :=
    Combine.at_point M.path (M.ok.seen sig.issuer) sig.source (by simp)
  obtain ⟨d,rfl,at_⟩ := M.in_visit get shape (by simp)
  obtain rfl := index hu at_ ⟨_,v,shape⟩
  obtain ⟨done,rfl⟩ := M.reached pt (site M hu) sig.source trivial
  exact ⟨done,v,q,sig⟩

theorem Posted.unique (a : Posted M u e) (b : Posted M u w) : e=w := by
  obtain ⟨_,_,_,aa⟩ := a
  obtain ⟨_,_,_,bb⟩ := b
  obtain ⟨_,inj,_,hn,_⟩ := H.graph
  exact inj ((aa.locate hn).trans (bb.locate hn).symm)

private theorem query_at (E : Env Reg Location) (x : Nat) (hu : u<2) :
    (visit E E.lane x 0 0 n)[20*u]?=
      some (observe (1608+94*u) (shared x (8*u) 8) false) := by
  simp only [visit,Matrix.initialScores,Matrix.nextScores,Matrix.give,Matrix.scores,Matrix.products,
    List.range'_succ,List.range'_zero,List.flatMap_cons,List.flatMap_nil,Matrix.only,if_pos rfl,
    List.cons_append,List.nil_append]
  interval_cases u <;> rfl

theorem Posted.prior (h : Posted M u e) (hu : u<2) : ∃ q i v,
    H.X.ev q=.own t (t,i) 1 (.acc ⟨shared t.2.1.val (8*u) 8,
      .read (.strong .acquire .cta) (.wait (.parity false)) v⟩) := by
  obtain ⟨done,_,_,post⟩ := h
  have atQ := M.get (query_at (S.prog.env t) t.2.1.val hu)
  have pt : Combine.Point M.path (M.pos (at_ (Soft.size B-1) u))
      (base c p t B.b+at_ (Soft.size B-1) u) := .inl ⟨done,rfl⟩
  obtain ⟨lt,_,hr,⟨_,v,rfl⟩,_⟩ := pt.prior (by unfold at_;omega) atQ
  obtain ⟨q,wait⟩ := H.earlier post.issuer (.inl lt) (n:=1) (j:=0)
    (z:=.acc ⟨shared t.2.1.val (8*u) 8,
      .read (.strong .acquire .cta) (.wait (.parity false)) v⟩)
    (by rw [ownAt,hr] <;> rfl)
  exact ⟨q,_,_,wait⟩

theorem sent (U : H.Units) (hu : u<2) (last : M.Gave (2*Soft.size B-1) e) :
    ∃ w, Low.Sender H t.2.1.val (16+8*u) w := by
  obtain ⟨done,_,_,post⟩ := last
  let i := Matrix.Index.giveKV (Soft.size B-1) (2*Soft.size B-1)
  have pt : Combine.Point M.path (M.pos i) (base c p t B.b+i) := .inl ⟨done,rfl⟩
  have lt : at_ (Soft.size B-1) u < i := by
    have := (Soft.extent B H.contract).1
    unfold at_ i Matrix.Index.giveKV
    split_ifs <;> omega
  obtain ⟨before,_,hr,⟨v,rfl⟩,_⟩ := pt.prior (Nat.add_lt_add_left lt _) (site M hu)
  obtain ⟨q,he⟩ := H.earlier post.issuer (.inl before) (n:=0) (j:=0) (z:=.issue .commit)
    (by rw [ownAt,hr] <;> rfl)
  obtain ⟨ix,unit,_⟩ := U hr he
  have sig : H.X.ev (ix 0)=.unit q (.signal (shared t.2.1.val (16+8*u) 8) (.mb 1 0) v) :=
    unit 0 _ rfl
  have mem : Corr.Fix.Output.atByte t.2.1.val (16+8*u) ∈ shared t.2.1.val (16+8*u) 8 :=
    List.mem_map.mpr ⟨0,by simp,rfl⟩
  have hit : H.X.In (ix 0) (Corr.Fix.Output.atByte t.2.1.val (16+8*u)) := by
    rw [In,fp_unit sig]
    simp only [Access.signal,shared,List.map_map]
    exact mem
  have rd : H.X.Reads (ix 0) := by rw [Exec.Reads,acc?,sig];rfl
  refine ⟨_,(Low.write M.frame (by unfold Low.slot;omega) (by rw [Writes,acc?,sig];rfl)
    rd.not_init mem hit).resolve_left ?_⟩
  rintro ⟨_,_,_,_,bad⟩
  cases sig.symm.trans bad

end Lachesis.FA4SplitContext.Tile.Loader.Progress.Back
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Progress.Back.sent
