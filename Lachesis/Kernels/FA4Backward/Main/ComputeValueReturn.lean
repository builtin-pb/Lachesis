import Kernels.FA4Backward.Main.ComputeValueHeader

/-! # Composing a commit, an elected lane and a returning observation

The elected lane has a tc.after, tc.before pair before posting.
One path carries earlier multiplication bodies through the earlier
commit. Another carries all local transfers through the rendezvous.
Neither depends on how far the producer progressed after posting. -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec Pulse Issuer

set_option maxHeartbeats 1300000
set_option maxRecDepth 16000

variable {S : Launches} {D : Setup S} {H : History S} {t u v : S.Thread}
  {pos : S.Thread → Nat → Nat} {n m k p i j x y z b d r c s : Nat} {a e l : H.E}
  {op : AsyncOp} {product : Product t} {store : Bool}

theorem Header.before (head : Header D H pos t u n k)
    (path : Load.Evidence D H pos)
    (source : Product.Work H t (pos t (site D t m)) product.x.issue a)
    (plain : H.X.obj a = false)
    (memory : ∃ l, H.X.In a l ∧ H.X.space l = .tmem) (le : m ≤ k)
    (endpt : H.X.ev e = .own u (u,pos u n) 0 (.fence .tcBefore)) : H.X.BaseCause a e := by
  obtain ⟨_,_,_,_,given,lt,lo,hi,hit⟩ := head.ready
  obtain ⟨_,after⟩ := fence path given.receiver ⟨_,_,_,endpt⟩ hi hit
  have done := given.ordered path source rfl plain
    (lt_of_le_of_lt (by unfold site; omega) lt) memory after lo
  exact done.path (CausalPo.base (.of
    (H.po after endpt (.inl ((path.emb given.receiver).mono hi)))
    (.inl (by simp [tcgen05,after,endpt]))))

structure Replied (H : History S) (pos : S.Thread → Nat → Nat)
    (u t : S.Thread) (i j : Nat) : Prop where
  pair : ∃ f g, H.X.ev f = .own u (u,pos u i) 0 (.fence .tcBefore) ∧
    H.X.ev g = .own t (t,pos t j) 0 (.fence .tcAfter) ∧ RelayAt H f g

theorem Response.replied (resp : Response H pos u t p x y z .relaxed)
    (path : Load.Evidence D H pos)
    (hu : Active D u) (ht : Active D t) (past : H.Present t (pos t n))
    (before : (actions D u)[i]? = some (fixed Compute.tcBefore))
    (after : (actions D t)[j]? = some Issuer.after)
    (lo : i < y) (hi : z < j) (late : j < n) : Replied H pos u t i j := by
  obtain ⟨f,first⟩ := fence path hu resp.sent lo before
  obtain ⟨g,second⟩ := fence path ht past late after
  exact ⟨f,g,first,second,resp.relay first second ((path.emb hu).mono lo) ((path.emb ht).mono hi)⟩

theorem Replied.sent (reply : Replied H pos u t i j) : H.Present u (pos u i) := by
  obtain ⟨f,_,first,_⟩ := reply.pair
  exact ⟨f,_,_,first⟩

theorem Replied.through (reply : Replied H pos u t i j)
    (path : Load.Evidence D H pos)
    (dest : Data D H pos c r d e t n op)
    (late : j < n) (hit : H.X.In a (some 1,.cell c r d))
    (reach : ∀ f, H.X.ev f = .own u (u,pos u i) 0 (.fence .tcBefore) → H.X.BaseCause a f) :
    H.X.BaseCause a e := by
  obtain ⟨f,g,first,second,relay⟩ := reply.pair
  exact dest.incoming path second late (relay.move (reach f first) hit
    (by rw [H.graph.space]; simp [Launches.prog,D.ls,Vars.spaceOf]) first second)

theorem Replied.prior (reply : Replied H pos u t i j)
    (path : Load.Evidence D H pos)
    (head : Header D H pos t u i k)
    (source : Data D H pos c r d a t (site D t m) product.x.issue)
    (dest : Data D H pos c r d e t n op)
    (le : m ≤ k) (late : j < n) : H.X.BaseCause a e :=
  reply.through path dest late source.touch.hit
    (fun _ first => head.before (product:=product) path source.work source.payload.1.1 (source.touch.cell D) le first)

theorem Replied.transfer (reply : Replied H pos u t i j)
    (path : Load.Evidence D H pos)
    (hu : Active D u)
    (edge : Heard H pos v u x y)
    (source : Data D H pos c r d a v s (if store then .tcSt else .tcLd))
    (dest : Data D H pos c r d e t n op)
    (drain : Drain D v s store b)
    (after : (actions D u)[z]? = some Issuer.after)
    (bx : b+1 < x) (yz : y < z) (zi : z < i) (late : j < n) :
    H.X.BaseCause a e := by
  obtain ⟨g,inward⟩ := fence path hu reply.sent zi after
  have early := edge.published path source hu drain bx inward yz
  apply reply.through path dest late source.touch.hit
  intro f first
  exact early.path (CausalPo.base (.of (H.po inward first (.inl ((path.emb hu).mono zi)))
    (.inl (by simp [tcgen05,inward,first]))))

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.Replied.transfer
#print axioms Lachesis.Backward.Main.Tensor.Replied.prior
