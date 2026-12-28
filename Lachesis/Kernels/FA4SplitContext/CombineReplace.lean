import Kernels.FA4SplitContext.CombineIndex
import Kernels.FA4SplitContext.CombineOverwritten

/-! # The shared weights are exactly the posted lane choices -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare Exec
open Dispatch (Location Record)

variable {S : Launches} {c : Call} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {i j k n l m b pc x : Nat} {z : State}
  {P : Lane H t b z} {e w : H.E} {v : Val}

theorem weight_unique (F : Frame H) (G : Supply H) (U : H.Units)
    (A : Active c t b) (P : Lane H t b z)
    (enough : firstBar t c p a b + 17 < P.done.length)
    (posted : H.X.ev e = .own t (t,P.along.pos (firstBar t c p a b + 17)) 0
      (.acc ⟨logBytes t,.write .weak m⟩))
    (W : H.X.ev w = .own t (t,i) 0 (.acc ⟨logBytes t,.write .weak n⟩))
    (epoch : 0 < H.barIndex t i) : w = e := by
  obtain ⟨_,_,eq,hit⟩ := H.own W
  cases eq
  obtain ⟨r,hr,raw⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp raw
  have byte : Shared.addr t.2.1.val (4*slot (producer t.2.2.val)+0) ∈ logBytes t :=
    (Shared.member A.third).mpr ⟨0,by decide,rfl⟩
  have wr : Shared.Writer H w t.2.1.val (4*slot (producer t.2.2.val)+0) t i r :=
    .own W (List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩) rfl byte
  have lane := (H.combine_thread A.third).1
  have small := Shared.below byte (by unfold producer; omega)
  rcases wr.post A.third hr epoch (index_checked F G U A P) with ⟨pt,_⟩|⟨_,_,index⟩|⟨_,ring⟩
  · obtain rfl : i = P.along.pos (firstBar t c p a b+17) :=
      pt.elim And.right fun eq => (enough.ne eq.1).elim
    obtain ⟨_,_,h⟩ := pt.shape weight_entry hr
    exact H.singleton (hr.trans (congrArg some h)) W posted
  · exact (small.not_ge (Shared.index_above index)).elim
  have := Shared.ring_above ring
  omega

theorem weight_word (F : Frame H) (G : Supply H) (U : H.Units)
    (A : Active c t b) (P : Lane H t b z)
    (enough : firstBar t c p a b + 17 < P.done.length)
    (posted : H.X.ev e = .own t (t,P.along.pos (firstBar t c p a b + 17)) 0
      (.acc ⟨logBytes t,.write .weak m⟩)) :
    stored H t.2.1.val (t.2.2.val/32) (t.2.2.val%32) = m := by
  have gt : firstBar t c p a b < firstBar t c p a b+17 := by omega
  have has : ∃ n, Stored H t.2.1.val (t.2.2.val/32) (t.2.2.val%32) n :=
    ⟨m,t,A.third,rfl,rfl,rfl,e,_,after_first A.third (gt.trans enough) (P.along.strict gt),posted⟩
  obtain ⟨u,hu,ux,uw,ul,w,j,epoch,event⟩ := has.choose_spec
  have eq := same_thread (t:=u) (u:=t) (hu.trans A.third.symm) ux (by omega)
  subst u
  have same := weight_unique F G U A P enough posted event epoch
  subst w
  rw [stored,dif_pos has]
  cases event.symm.trans posted
  rfl

theorem replacement (F : Frame H) (G : Supply H) (U : H.Units)
    (A : Active c t b) (P : Lane H t b z)
    (enough : firstBar t c p a b + 17 < P.done.length)
    (posted : H.X.ev e = .own t (t,P.along.pos (firstBar t c p a b + 17)) 0
      (.acc ⟨logBytes t,.write .weak m⟩))
    (hit : Shared.addr t.2.1.val n ∈ logBytes t) (wr : H.X.Writes w) (ni : ¬H.X.IsInit w)
    (ww : H.X.In w (Shared.addr t.2.1.val n)) :
    w = e ∨ H.X.Cause w e ∧
      ∀ ⦃t' : S.Thread⦄ ⦃i' off v⦄ ⦃y : H.E⦄, t'.1 = t.1 → t'.2.1.val = t.2.1.val →
        H.X.ev y = .own t' (t',i') 0 (.acc ⟨localBytes t' off 4,.read .weak .ret v⟩) →
        0 < H.barIndex t' i' → H.X.Cause w y := by
  have gt : firstBar t c p a b < firstBar t c p a b+17 := by omega
  have epoch := after_first A.third (gt.trans enough) (P.along.strict gt)
  have lane_lt := (H.combine_thread A.third).1
  have bound : producer t.2.2.val < 256 := by unfold producer; omega
  have small := Shared.below hit bound
  obtain ⟨u,hu,ux,j,r,hj,W⟩ := Shared.at_byte F G (expected H t b) wr ni ww
  have B := A.peer (u:=u) (hu.trans A.third.symm) ux
  obtain ⟨z',⟨Q⟩⟩ := lane H B
  rcases W.position B hj (log_checked B Q F G) with
      ⟨pt,_⟩|⟨lt,after,loc,_⟩|index|⟨_,ring⟩
  · refine .inr ⟨W.before_weight U A.third (Fin.ext (hu.trans A.third.symm)) ux hj wr
      (first_checked B Q F G) pt posted epoch (proxy_own posted) (by simp [tcgen05,posted]),?_⟩
    intro t' i' off v y he hx ev ge
    exact W.before_weight U ((congrArg Fin.val he).trans A.third)
      (Fin.ext ((hu.trans A.third.symm).trans (congrArg Fin.val he).symm)) (ux.trans hx.symm) hj wr
      (first_checked B Q F G) pt ev ge (proxy_own ev) (by simp [tcgen05,ev])
  · have h := (H.combine_thread hu).1
    have same := Shared.byte_eq loc hit (by unfold producer; omega) bound
    have eq := same_thread (t:=u) (u:=t) (hu.trans A.third.symm) ux (Shared.producer_inj h lane_lt same)
    subst u
    have positive := after_first hu lt after
    rcases W.post hu hj positive (index_checked F G U A P) with ⟨pt,_⟩|⟨_,_,ix⟩|⟨_,ring⟩
    · obtain rfl : j = P.along.pos (firstBar t c p a b+17) :=
        pt.elim And.right fun eq => (enough.ne eq.1).elim
      obtain ⟨_,_,shape⟩ := pt.shape weight_entry hj
      obtain ⟨_,_,ev⟩ := W.single shape
      exact .inl (H.singleton (hj.trans (congrArg some shape)) ev posted)
    · exact (small.not_ge (Shared.index_above ix)).elim
    have := Shared.ring_above ring; omega
  · exact (small.not_ge (Shared.index_above index)).elim
  have := Shared.ring_above ring; omega

end Lachesis.FA4SplitContext.Combine
