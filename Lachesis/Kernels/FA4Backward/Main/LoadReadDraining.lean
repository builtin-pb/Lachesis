import Kernels.FA4Backward.Main.LoadReadBridge

/-! # A reduction's bulk source read

A proxy fence orders the source store with the async read. A read
wait makes the first strip's read available at its issuing lane.
The proxy fence after that wait orders reuse by generic stores. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxHeartbeats 520000
set_option maxRecDepth 13000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p : Nat} {z : Feed} {b : Bool}
  {x y q f : H.E} {a : Tile.Plane} {v : Val} {r : Record}


def Draining (H : History S) (t : S.Thread) (n : Nat) (x : H.E) :=
  ∃ o p k v, H.X.ev o = .own t (t,n) 0 (.issue .bulkGroup) ∧
    H.X.ev x = .unit o ⟨sharedBytes (block t) p k,.read .weak (.feed .src) v⟩

namespace Draining

theorem page (drain : Draining H t n x) (D : Setup S) {l : Place}
    (hit : H.X.In x l) : Page H (block t) x := by
  obtain ⟨_,_,_,_,own,ev⟩ := drain
  refine page_unit D own ev rfl ?_ hit rfl (by simp [Op.operand?])
  intro l mem
  obtain ⟨i,_,eq⟩ := mem_sharedBytes.mp mem
  exact ⟨_,eq.symm⟩

theorem fence {l : Place} (drain : Draining H t n x)
    (hit : H.X.In x l) (ht : Active D u) (cta : block u = block t)
    (cut : H.X.ev f = .own u (u,k) 0 (.fence (.proxy (.sp .shared)))) :
    H.X.ProxyFence f f x ∧ H.X.proxy x = .async ∧ H.X.address x = some 0 := by
  have a := drain.page D hit
  obtain ⟨_,_,_,_,_,ct,_⟩ := H.graph
  have same : H.X.ctaOf f = (1,block t) := by
    rw [ctaOf_own cut,ct]
    exact Prod.ext ht.launch cta
  exact ⟨.shared cut a.proxy (a.cta.trans same.symm) (by rw [same]; exact a.shared),
    a.proxy,a.address⟩

theorem tracked {o : H.E}
    (issue : H.X.ev o = .own t (t,n) 0 (.issue .bulkGroup))
    (read : H.X.ev x = .unit o ⟨sharedBytes (block t) p m,.read .weak (.feed .src) v⟩)
    (wait : H.X.ev q = .own t (t,j) 0 (.asyncWait (.groupRead i)))
    (commits : H.X.CommitsBetween true o q (i+1)) :
    H.X.CompletedBy x q := by
  refine ⟨obj_unit read,.inr ⟨o,.bulkGroup,⟨by rw [issueOf,read],by rw [asyncOp,issue]⟩,?_⟩⟩
  rw [TrackedByArm,wait]
  exact ⟨.inl rfl,commits,by rw [operand?,acc?,read]; rfl⟩

theorem commit (drain : Draining H t n x)
    (arm : H.X.ev y = .own t (t,i) 0 (.commitGroup true)) (ni : n < i)
    (wait : H.X.ev q = .own t (t,j) 0 (.asyncWait (.groupRead 0))) (ij : i < j) :
    H.X.CompletedBy x q := by
  obtain ⟨o,_,_,_,own,ev⟩ := drain
  exact tracked own ev wait ⟨y,H.po own arm (.inl ni),⟨_,_,_,arm⟩,H.po arm wait (.inl ij)⟩

theorem to_read {l : Place} {o : H.E} {w : Nat}
    (issue : H.X.ev o = .own t (t,n) 0 (.issue .bulkGroup))
    (read : H.X.ev x = .unit o ⟨sharedBytes (block t) p m,.read .weak (.feed .src) v⟩)
    (hit : H.X.In x l) (ht : Active D u) (cta : block u = block t)
    (spill : H.X.ev y = .own u (u,i) 0
      (.acc ⟨sharedBytes (block u) j 4,.write .weak w⟩))
    (cut : H.X.ev f = .own u (u,k) 0 (.fence (.proxy (.sp .shared))))
    (before : i < k) (reach : H.X.BasePath f o) :
    H.X.Cause y x := by
  have drain : Draining H t n x := ⟨_,_,_,_,issue,read⟩
  obtain ⟨pf,async,addr⟩ := drain.fence hit ht cta cut
  have left := CausalPo.ordinary (H.po spill cut (.inl before))
    (by simp [tcgen05,spill]) (by simp [tcgen05,cut])
  have edge : H.X.IssueEdge o x := ⟨obj_unit read,by rw [issueOf,read]⟩
  refine .inl (.cross ?_ left.base.reach (.inl (proxy_own spill)) (.inr pf)
    (reach.trans edge.base) ?_)
  · rintro rfl
    cases async.symm.trans (proxy_own spill)
  rw [addr,Exec.address_own spill]
  simp only [Ev.fp,sharedBytes,List.range_succ_eq_map,List.map_cons]
  exact Launches.address_own (by simp [FA4Causal.sm_eq]) _

theorem reuse {l : Place} {w : Nat} {z : S.Thread}
    (drain : Draining H t n x) (hit : H.X.In x l)
    (ht : Active D t)
    (spill : H.X.ev y = .own z (z,i) 0
      (.acc ⟨sharedBytes (block z) j 4,.write .weak w⟩))
    (wait : H.X.CompletedBy x q)
    (cut : H.X.ev f = .own t (t,k) 0 (.fence (.proxy (.sp .shared))))
    (via : H.X.BasePath q f) (path : H.X.BasePath f y) :
    H.X.Cause x y := by
  obtain ⟨pf,async,addr⟩ := drain.fence hit ht rfl cut
  refine .inl (.cross ?_ (wait.reach.path via) (.inr (.inl pf))
    (.inl (proxy_own spill)) path ?_)
  · rintro rfl
    cases async.symm.trans (proxy_own spill)
  rw [addr,Exec.address_own spill]
  simp only [Ev.fp,sharedBytes,List.range_succ_eq_map,List.map_cons]
  exact (Launches.address_own (by simp [FA4Causal.sm_eq]) _).symm

end Draining
end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Draining.reuse
