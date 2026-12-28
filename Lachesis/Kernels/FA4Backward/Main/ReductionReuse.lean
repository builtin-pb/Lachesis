import Kernels.FA4Backward.Main.ReductionSupply

/-! # Reusing the four dQ source slots

The wait in strip n+3 covers strip n. All four commits have occurred
by then, even when the wait and the issue are in different query
turns. The right barrier of strip n+3 publishes this property to
every thread overwriting that address. -/

namespace Lachesis.Backward.Main.Reduce.Shared
open Front Setup Exec Script
open FA4Causal (sm sm_eq)
open Load (Evidence Book)

set_option maxHeartbeats 800000
set_option maxRecDepth 12000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p s b g : Nat}
  {x y q f : H.E} {a : Act} {v : Val} {r : Record}


theorem Copy.completed (r : Copy D H pos t n x) (path : Evidence D H pos)
    (past : n+3 < 8*work D t)
    (waited : H.X.ev q = .own t (t,pos t (startAt D t (n+3)+7)) 0 (.asyncWait (.groupRead 3))) :
    H.X.CompletedBy x q := by
  have found (i : Nat) (hi : i ≤ n+3) :
      ∃ a, H.X.ev a = .own t (t,pos t (startAt D t i+6)) 0 (.commitGroup true) := by
    refine path.prior_fixed r.active waited (freeing D r.role r.chosen
      (lt_of_le_of_lt hi past)).1 ?_
    rcases hi.eq_or_lt with rfl|lt
    · omega
    have := separate D t lt
    omega
  obtain ⟨a,ha⟩ := found n (by omega)
  obtain ⟨b,hb⟩ := found (n+1) (by omega)
  obtain ⟨c,cc⟩ := found (n+2) (by omega)
  obtain ⟨d,hd⟩ := found (n+3) le_rfl
  obtain ⟨o,_,own,read⟩ := r.event
  have tick := (path.emb r.active).mono
  have next (j : Nat) : startAt D t j+6 < startAt D t (j+1)+6 := by
    have := separate D t (show j < j+1 by omega)
    have := (widths D t).1
    omega
  exact Load.Draining.tracked own read waited
    ⟨a,H.po own ha (.inl (tick (Nat.lt_succ_self _))),⟨_,_,_,ha⟩,
     b,H.po ha hb (.inl (tick (next n))),⟨_,_,_,hb⟩,
     c,H.po hb cc (.inl (tick (next (n+1)))),⟨_,_,_,cc⟩,
     d,H.po cc hd (.inl (tick (next (n+2)))),⟨_,_,_,hd⟩,
     H.po hd waited (.inl (tick (Nat.lt_succ_self _)))⟩

theorem Copy.reuse (r : Copy D H pos t n x) (path : Evidence D H pos)
    (w : Store D H pos u m j y)
    (hx : H.X.In x (some 1,sm c p)) (hy : H.X.In y (some 1,sm c p))
    (lt : n < m) : H.X.Cause x y := by
  obtain ⟨same,eq⟩ := (r.page hx).matching (w.page hy).1
  have gap : n+3 < m := by omega
  have more := lt_trans gap w.turn
  have past := more
  rw [← work_eq D same] at past
  have role : warp t < 4 := by have := r.role; omega
  obtain ⟨_,_,_,own⟩ := w.event
  have src := right_gate D role past
  have dst := right_gate D w.role more
  have later : rightAt D u (n+3) < startAt D u m+j :=
    lt_of_lt_of_le (bounds D u (n+3)).2
      ((separate D u gap).trans (Nat.le_add_right _ _))
  obtain ⟨_,_,ev,via⟩ := path.publishes r.active w.active same (seat role) (seat w.role)
    src.tag dst.tag (by rw [src.phase,dst.phase]) own (by simp [tcgen05,own]) later
  obtain ⟨_,test,cut⟩ := freeing D r.role r.chosen past
  have fit : startAt D t (n+3)+8 < rightAt D t (n+3) := by
    rw [rightAt,elected_width r.role r.chosen]; omega
  obtain ⟨b,hb⟩ := path.prior_fixed (z:=.fence (.proxy (.sp .shared))) r.active ev cut fit
  obtain ⟨q,hq⟩ := path.prior_fixed (z:=.asyncWait (.groupRead 3)) r.active hb test
    (Nat.lt_succ_self _)
  have tick := (path.emb r.active).mono
  have drain : Load.Draining H t (pos t (startAt D t n+5)) x := by
    obtain ⟨_,_,iss,rd⟩ := r.event
    exact ⟨_,_,_,_,iss,rd⟩
  exact drain.reuse hx r.active own (r.completed path past hq) hb
    (CausalPo.ordinary (H.po hq hb (.inl (tick (Nat.lt_succ_self _))))
      (by simp [tcgen05,hq]) (by simp [tcgen05,hb])).base
    ((CausalPo.ordinary (H.po hb ev (.inl (tick fit))) (by simp [tcgen05,hb])
      (by simp [tcgen05,ev,Named.arrive])).base.trans via)

theorem Store.order (w : Store D H pos t n j x) (path : Evidence D H pos)
    (v : Store D H pos u m k y)
    (hx : H.X.In x (some 1,sm c p)) (hy : H.X.In y (some 1,sm c p))
    (lt : n < m) : H.X.Cause x y := by
  obtain ⟨same,eq,_⟩ := w.meet_store v hx hy
  subst u k
  obtain ⟨_,_,_,a⟩ := w.event
  obtain ⟨_,_,_,b⟩ := v.event
  have earlier : startAt D t n+j < startAt D t m+j := by
    have := separate D t lt
    have := (widths D t).1
    omega
  have causal := CausalPo.ordinary (H.po a b (.inl ((path.emb w.active).mono earlier)))
    (by simp [tcgen05,a]) (by simp [tcgen05,b])
  refine H.ok.base_cause causal.base (proxy_own a) (proxy_own b) ?_
  rw [Exec.address_own a,Exec.address_own b]
  simp only [Ev.fp,sharedBytes,List.range_succ_eq_map,List.map_cons]
  exact (Launches.address_own (by simp [sm_eq]) _).trans
    (Launches.address_own (by simp [sm_eq]) _).symm

end Lachesis.Backward.Main.Reduce.Shared
#print axioms Lachesis.Backward.Main.Reduce.Shared.Copy.reuse
#print axioms Lachesis.Backward.Main.Reduce.Shared.Store.order
