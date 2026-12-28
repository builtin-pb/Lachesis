import Kernels.FA4Backward.Main.LoadReadCut
import Kernels.FA4Backward.Main.LoadReadDraining
import Kernels.FA4Backward.Main.LoadReadConsumers
import Kernels.FA4Backward.Main.Once

/-! # Reconstructing the reductions actually issued in a prefix

Use the program's reduction index to identify the site. The site
computed from the enclosing burst has the same index, hence the
same ordinal in the script. No inverse of a descriptor is assumed.
-/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxHeartbeats 520000
set_option maxRecDepth 13000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p : Nat} {z : Feed} {b : Bool}
  {x y q f : H.E} {a : Tile.Plane} {v : Val} {r : Record}


open Final (leftAt rightAt headAt issueAt)

structure Transfer (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (t : S.Thread) (d : Grad) (s : Nat) (x : H.E) : Prop where
  active : Active D t
  role : 4 ≤ warp t ∧ warp t < 12
  first : warp t%4 = 0
  chosen : lane t = leader D t
  grad : d ≠ .q
  strip : s < 2
  event : ∃ o v,
    H.X.ev o = .own t (t,pos t (issueAt D t d s)) 0 (.issue .bulkGroup) ∧
    H.X.ev x = .unit o ⟨sharedBytes (block t) (Final.src t d) 16384,
      .read .weak (.feed .src) v⟩

open Reduction

private theorem lifted {a : Act} (hw : 4 ≤ warp t ∧ warp t < 12)
    (hit : (Final.program D t)[j]? = some a) :
    (Main.actions D t)[(statBook D t).baseAt (work D t)+j]? = some a := by
  have full : Main.actions D t = (statBook D t).pre ++ (statBook D t).page (work D t) ++
      Final.program D t := by
    simp only [Main.actions,role,ite_eq_right (not_lt.mpr hw.1),ite_eq_left hw.2,Compute.program,
      statBook,Book.page,lead,Compute.iterations,List.append_assoc,List.cons_append,List.nil_append]
  rw [full,Book.baseAt,← List.length_append]
  exact Feed.follow_get hit

private theorem exact_sender {a : Act}
    (ht : Active D t)
    (hit : (Main.actions D t)[j]? = some a)
    (form : shape t a m r)
    (kind : ∃ p l k u, r = Reduce.bulk D t p l k u) :
    ∃ z, Reduction.Sends D t z a ∧
      ∀ n, (Main.actions D t)[n]? = some a → j = n := by
  obtain ⟨p,l,k,u,rfl⟩ := kind
  obtain ⟨place,index⟩ := Reduction.index ht
  have sent {i : Nat} (site : (Main.actions D t)[i]? = some a) :
      ∃ z, i = place z ∧ Reduction.Sends D t z a := by
    rcases index _ _ site with other|⟨z,_,e,w⟩
    · rcases other.traffic ht form with no|copy
      · exact no.no_reduce.elim
      cases copy.own
    exact ⟨z,e,w⟩
  obtain ⟨z,e,w⟩ := sent hit
  refine ⟨z,w,?_⟩
  intro n test
  obtain ⟨z',e',w'⟩ := sent test
  obtain ⟨_,_,_,_,s,eq⟩ := w.resolve ht form
  obtain ⟨_,_,_,_,s',eq'⟩ := w'.resolve ht form
  obtain ⟨grad,addr⟩ := s.equal_record s' eq.symm eq'.symm
  exact e.trans ((congrArg place (w.same w' grad addr)).trans e'.symm)

private theorem reconstruct {a : Act}
    (ht : Active D t) (hw : 4 ≤ warp t ∧ warp t < 12)
    (hit : (Main.actions D t)[n]? = some a)
    (form : shape t a m r)
    (kind : ∃ p l k u, r = Reduce.bulk D t p l k u)
    (hr : (H.runs t)[pos t n]? = some r) (here : AtIssue H t (pos t n) x)
    (live : H.X.In x (some 1,sm c p)) :
    ∃ d s, Transfer D H pos t d s x := by
  obtain ⟨_,send,unique⟩ := exact_sender ht hit form kind
  cases send with
  | query zero => omega
  | @key d s _ first elect grad strip =>
    obtain ⟨w,rfl⟩ := form.1
    obtain rfl := unique _ (Final.at_reduce D hw first elect grad strip)
    obtain ⟨o,own,ev⟩ := reduce_read hr here live
    exact ⟨d,s,ht,hw,first,elect,grad,strip,o,_,own,ev⟩

theorem transfer {a d : Nat} (ht : Active D t) (hw : 4 ≤ warp t ∧ warp t < 12)
    (site : (Final.program D t)[j]? = some (.cpReduce D t a d k))
    (form : shape t (.cpReduce D t a d k) m r)
    (hr : (H.runs t)[pos t ((statBook D t).baseAt (work D t)+j)]? = some r)
    (here : AtIssue H t (pos t ((statBook D t).baseAt (work D t)+j)) x)
    (live : H.X.In x (some 1,sm c p)) :
    ∃ d s, Transfer D H pos t d s x :=
  reconstruct ht hw (lifted hw site) form ⟨a,d,k,form.1⟩ hr here live

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.transfer
