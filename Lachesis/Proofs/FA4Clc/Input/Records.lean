import Proofs.FA4Clc.Input.Labels
import Proofs.FA4Clc.Steer.Local
import Proofs.FA4Clc.Steer.Tiles
import Proofs.Kit.Barriers.Continue.Outward

/-!
# The exact destinations and sources of each tensor load

The continuation check gives a packed input box, its global address
and its two sets of shared destinations. The profile fixes the slot.
Use the same box for a reached program point or a named unit event.
-/

namespace Lachesis.FA4Clc.Proof.Input

open Exec.Protocol Front Flow Flow.Barriers
open FA4 (Profile Thread LoadBox)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {g : Schedule Cut LocalWord Nat}
  {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {n u sh addr word : Nat} {r : StepOut Loc} {b : Batch w}

/-- All three descriptors are among the by-value maps. Even if a box
is entirely outside the global tensor, the fill covers all its bytes. -/
private theorem as_box (heap : Tiles.HeapOnly d)
    (recv : Tiles.Received ℓ d Out.storage t.1 t.2 (boxes d) (1024+sh) addr word r) :
    ∃ i ∈ [5,6,7], ∃ off, LoadBox ℓ d t.1 i sh off r := by
  obtain ⟨mem,m,found,parts,ps,hps,ls,ld,fl,v,q,rfl,perm,loc⟩ := recv
  obtain ⟨i,hi,arg⟩ := List.mem_filterMap.mp mem
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp arg
  have map : FA4.mapAt ℓ d i = some m := by simpa [FA4.mapAt,hp] using found
  refine ⟨i,hi,word-1024,ls,ld,fl,v,q,rfl,?_,?_⟩
  · simpa only [Out.storage,boxes,Mailbox.span,FA4.shared,Nat.add_sub_cancel_left] using perm
  intro l hl
  obtain ⟨a,k,inBox,atLoc⟩ := loc _ hl
  rw [heap.address] at atLoc
  exact ⟨m,map,a,⟨_,_,_,(some a,k),hps,inBox,rfl⟩,atLoc⟩

private theorem ranked :
    (decodeKernelText text).toOption.map (fun d => d.body.all fun (_,i) =>
      !(i matches .cpBulk (.sp .shared) (.sp .global) _ _ (.tile [[]]) (some _) none false)) =
        some true := by native_decide

variable (H : Execution w f tape G)
  (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
  (checked : Checked d g) (hr : (ℓ.prog d).Runs runs)

include H hd hc checked hr

theorem Execution.record {mask : Guard Nat} {dst src mb : Src Nat} {cs : List (Src Nat)}
    (home : t.1 = w.home) (atN : (runs t)[n]? = some r)
    (line : d.body[((tape t).st n).pc]? =
      some (mask,.cpBulk (.sp .shared) (.sp .global) dst src (.tile [cs]) (some mb) none false))
    (on : mask.eval ((ℓ.prog d).env t) ((tape t).st n) = some true) :
    ∃ b : Batch w, ∃ u, u < 2 ∧ t.2.val/32 = 14 ∧ f.wins t ∧ f.pos t n = b.load u ∧
      ∃ idx ∈ [5,6,7], ∃ off, LoadBox ℓ d t.1 idx (b.base+16384*u) off r := by
  cases cs with
  | nil =>
    have yes := List.all_eq_true.mp (FA4.of_decode ranked hd) _ (List.mem_of_getElem? line)
    exact (Bool.false_ne_true yes).elim
  | cons head cs =>
    have lt := (List.getElem?_eq_some_iff.mp atN).1
    obtain ⟨b,u,hu,warp,won,pos,dest⟩ := H.load home lt line on
    refine ⟨b,u,hu,warp,won,pos,?_⟩
    have pass := FA4.of_decode defined hd
    simp only [Operands.allowed,Operands.tested,Bool.and_eq_true,Option.any_eq_true] at pass
    obtain ⟨⟨_,_,test⟩,_⟩ := pass
    have live := (tape t).fault_free lt
    have actual := (Operands.atEnd checked.ready test ((tape t).prior lt.le) live line).2
    obtain ⟨ns,read⟩ := Option.isSome_iff_exists.mp actual
    simp only [Operands.reads,port,Option.map_some,Option.getD_some,List.append_nil] at read
    have audit := FA4.of_decode inbound hd
    have arr : Footprints.array d 232448 = some Out.storage := congrArg Prod.fst (FA4.of_decode Out.addressSpace hd)
    simp only [transfers,Tiles.audit,arr,Option.any_some] at audit
    obtain ⟨args,values,ok⟩ := (Watch.certified audit).passes (tape := tape)
      (checked.blocks ℓ (block_of hd hc.admits) hc.cluster) checked.ready hr lt line on rfl
    have taken := Flow.took (e := (ℓ.prog d).env t) (s := (tape t).st n)
      line on live ((tape t).step atN)
    obtain ⟨sh,a,m,p,eq,box⟩ := (Tiles.active (c := t.1) (t := t.2) (dst := dst)
      (src := src) (mb := mb) (head := head) (cs := cs)
      hc.admits (supplied hc.maps hc.inputs) H.matrix.space read values ok).2 _ _ taken
    rw [eq] at values
    have v : ((tape t).st n).val ((ℓ.prog d).env t) dst = some sh := (mapM_head.mp values).1
    have atSlot := Option.some.inj (v.symm.trans dest)
    rw [atSlot,Nat.add_assoc 1024] at box
    exact as_box (t := t) (Out.storage_eq hd hc.cluster hc.smem).2 box

theorem Execution.at_load (home : t.1 = w.home) (warp : t.2.val/32 = 14)
    (won : f.wins t) (hu : u < 2) (hit : f.reached t (b.load u)) :
    ∃ n r, (runs t)[n]? = some r ∧ f.pos t n = b.load u ∧
      ∃ idx ∈ [5,6,7], ∃ off, LoadBox ℓ d t.1 idx (b.base+16384*u) off r := by
  obtain ⟨n,lt,pos⟩ := hit
  have atN := List.getElem?_eq_getElem lt
  have cmd := (H.site (b.loader home warp won hu).1).2
  rw [← pos,H.matrix.matrix.pc home lt] at cmd
  simp only [Routing.named,Option.any_eq_true] at cmd
  obtain ⟨⟨mask,i⟩,line,h⟩ := cmd
  obtain ⟨eg,ok⟩ := Bool.and_eq_true_iff.mp h
  obtain rfl := Option.isNone_iff_eq_none.mp eg
  simp only [Routing.accepts] at ok
  split at ok <;> try exact (Bool.false_ne_true ok).elim
  obtain ⟨b',v,hv,_,_,pos',box⟩ := H.record hd hc checked hr home atN line rfl
  obtain ⟨rfl,rfl⟩ := Batch.load_inj hu hv (pos.symm.trans pos')
  exact ⟨_,_,atN,pos,box⟩

end Lachesis.FA4Clc.Proof.Input
