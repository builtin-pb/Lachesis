import Kernels.FA4SplitContext.KVWord
import Kernels.FA4SplitContext.CorrLowScope

/-! # Each acquired word carries all earlier contributions on that slot -/
namespace Lachesis.FA4SplitContext.Tile.KV
open Front Flow Exec Ring2
open Corr.Fix (Block)
open Loader (Runner)
open Matrix (Reader)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {B : Block c}
  {R : Runner H B t} {M : Reader H B u} {s i j k m n d p' : Nat}
  {e w q : H.E} {full : Bool}

theorem Arr.release (h : Arr R M s full m d e) : H.X.rel e := by
  cases h with
  | fill paid =>
    have at_ := paid.at_
    split at at_
    · obtain ⟨_,_,_,A⟩ := at_
      rw [rel,acc?,A.event];rfl
    obtain ⟨_,_,_,_,_,ev,_⟩ := at_
    rw [rel,acc?,ev];rfl
  | give _ sent =>
    obtain ⟨_,_,_,A⟩ := sent
    rw [rel,acc?,A.event];rfl

theorem Wait.acquire (h : Wait R M s full n q) : H.X.acq q := by
  cases h with
  | use _ got =>
    obtain ⟨_,_,A⟩ := got
    rw [acq,acc?,A.event];rfl
  | test got =>
    obtain ⟨_,_,_,_,A⟩ := got
    rw [acq,acc?,A.event];rfl

theorem carried (law : (plan R M s).Rules H.X)
    (offer : Arr R M s full j d e) (wait : Wait R M s full n q) (earlier : j<n) :
    H.X.Sync e q := by
  have seen := ((law.good H.ok q).wait (w:=full) (m:=n) wait).reached
  obtain ⟨e',arrival,_,edge⟩ := seen j earlier d (law.bounds offer)
  have eq : e'=e := law.unique arrival offer
  subst e'
  have ok : Low.slot (atWord s full) := by
    unfold atWord Low.slot fullOff emptyOff
    split <;> omega
  let x := t.2.1.val
  have F := M.frame
  let l := (some 1,Loc.byte "__dynamic_shmem__0" (some (x,none)) (atWord s full))
  have mem : l ∈ shared x (atWord s full) 8 :=
    List.mem_map.mpr ⟨0,by simp,rfl⟩
  obtain ⟨fe,re,oe⟩ := offer.uses
  obtain ⟨fq,rq,oq⟩ := wait.uses
  have he : H.X.In e l := by rw [In,fe]; exact mem
  have hq : H.X.In q l := by rw [In,fq]; exact mem
  obtain ⟨_,z,fresh,_⟩ := Low.read F (Tile.barriers F) ok re (.inl oe) mem he
  obtain ⟨se,pe,ce⟩ := Low.local_scope F ok re oe he
  obtain ⟨sq,pq,cq⟩ := Low.local_scope F ok rq oq hq
  have cta := ce.trans cq.symm
  have ez : H.X.SameFp e z := fun _ => by rw [In,In,fe,fresh.fp]
  have qz : H.X.SameFp q z := fun _ => by rw [In,In,fq,fresh.fp]
  refine (edge ?_).2 offer.release wait.acquire
  exact ⟨.inr ⟨.of_cta cta se,.of_cta cta.symm sq⟩,pe.trans pq.symm,
    fun _ _ => ⟨fun l => (ez l).trans (qz l).symm,
      .inl ((fresh.address ez re.not_init).trans (fresh.address qz rq.not_init).symm)⟩⟩

end Lachesis.FA4SplitContext.Tile.KV
#print axioms Lachesis.FA4SplitContext.Tile.KV.carried
