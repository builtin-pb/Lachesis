import Kernels.FA4Backward.Main.ReductionLocate

/-! # Strips with equal record arguments

A proposed record may name a size or address outside the host
buffers. Compare its access lists with two real strips, allowing
different values of every read. Only their actual destination bytes
are used to recover the common address. -/

namespace Lachesis.Backward.Main
open Front Setup

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {t : S.Thread}
    {i i' s s' : Nat} {x x' : Grad}

theorem Reduce.dest_unique (hs : s < 8) (hs' : s' < 8)
    (eq : Reduce.dest D t i s = Reduce.dest D t i' s') : i = i' ∧ s = s' := by
  unfold Reduce.dest Reduce.rankBase Reduce.origin Reduce.tile at eq
  omega

theorem Final.dest_unique (eq : Final.dest D t x s = Final.dest D t x s') :
    s = s' := by
  unfold Final.dest at eq
  omega

namespace Reduction

variable {k k' k₀ a a' a₀ p p' p₀ q q' : Nat} {u u' v v' : Told}

theorem Strip.pos (b : Strip D t x q p a k) : 0 < k := by
  obtain ⟨_,_,g⟩ := b
  split at g
  · rw [g.2.2.1]; decide
  rw [g.2.2.2.2.1]; decide

private theorem first {ls ld ls' ld' : List Place}
    {w w' : Val} {old old' : Nat → Val} (hk : 0 < k)
    (h : Bulk.record ls ld k add w old = Bulk.record ls' ld' k' add w' old') :
    k = k' ∧ ls = ls' ∧ Bulk.word ld 0 = Bulk.word ld' 0 := by
  have hw : Bulk.work ls ld k add w old = Bulk.work ls' ld' k' add w' old' :=
    (List.cons.inj (congrArg StepOut.unit h)).1
  have len := congrArg List.length hw
  have size : k = k' := by simpa [Bulk.work] using len
  have src : ls = ls' := congrArg (fun z : Lachesis.Access Place Nat .unit => z.fp) (List.cons.inj hw).1
  have head := congrArg (fun l : List (Lachesis.Access Place Nat .unit) => l[0+1]?) hw
  rw [Bulk.get_update hk,Bulk.get_update (hk.trans_eq size)] at head
  exact ⟨size,src,congrArg (fun z : Lachesis.Access Place Nat .unit => z.fp)
    (Option.some.inj head)⟩

theorem Strip.same_arguments (b : Strip D t x q p a k) (b' : Strip D t x' q' p' a' k')
    (h : Reduce.bulk D t p a k u = Reduce.bulk D t p₀ a₀ k₀ v)
    (h' : Reduce.bulk D t p' a' k' u' = Reduce.bulk D t p₀ a₀ k₀ v') :
    x = x' ∧ a = a' ∧ p = p' ∧ k = k' := by
  have hk := b.pos
  have hk' := b'.pos
  unfold Reduce.bulk at h h'
  obtain ⟨size,src,dst⟩ := first hk h
  obtain ⟨size',src',dst'⟩ := first hk' h'
  have key := congrArg (fun l : List Place => l[0]?) (src.trans src'.symm)
  rw [sharedBytes_get (by omega : 0 < 4*k),sharedBytes_get (by omega : 0 < 4*k')] at key
  have pos : p = p' := by simpa [FA4Causal.sm_eq] using key
  obtain ⟨ws,sub,raw⟩ := b.window hk
  obtain ⟨ws',sub',raw'⟩ := b'.window hk'
  have eq := dst.trans dst'.symm
  rw [raw,raw'] at eq
  have words : ws = ws' := by
    simpa [Function.comp_def] using congrArg (List.map Prod.snd) eq
  subst ws'
  obtain ⟨y,hx,hy,_,_,addr⟩ := b.cell hk
  obtain ⟨y',hx',hy',_,_,addr'⟩ := b'.cell hk'
  rw [← addr] at sub
  rw [← addr'] at sub'
  have len := (mapM_getElem? sub).1.trans List.length_range
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil ws (by intro z; rw [z] at len; cases len)
  have cellEq := Reduction.same D hy hy' sub sub' hl hl
  subst y'
  exact ⟨hx.symm.trans hx',by omega,pos,size.trans size'.symm⟩

theorem Strip.equal_record (b : Strip D t x q p a k) (b' : Strip D t x' q' p' a' k')
    (h : Reduce.bulk D t p a k u = Reduce.bulk D t p₀ a₀ k₀ v)
    (h' : Reduce.bulk D t p' a' k' u' = Reduce.bulk D t p₀ a₀ k₀ v') :
    x = x' ∧ a = a' := by
  obtain ⟨gx,ga,_⟩ := b.same_arguments b' h h'
  exact ⟨gx,ga⟩

end Reduction
end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.Reduction.Strip.equal_record
#print axioms Lachesis.Backward.Main.Reduce.dest_unique
#print axioms Lachesis.Backward.Main.Final.dest_unique
