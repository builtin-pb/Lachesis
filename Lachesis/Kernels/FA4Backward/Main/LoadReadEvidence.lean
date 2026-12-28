import Kernels.FA4Backward.Main.Plan
import Kernels.FA4Backward.Main.LoadReadProtocol
import Kernels.FA4Backward.Main.ComputeValueNotify

/-! # Evidence available at an issuing instruction

A started instruction has brought every earlier barrier poll through
its acquiring step. This only needs the embedding of the observed
prefix, even for a thread stopped at its very next instruction. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 460000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h : Nat} {z : Feed} {b : Bool} {x y q f : H.E}
  {a : Tile.Plane} {v : Val} {op : AsyncOp} {p : Nat → Nat}


structure Evidence (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat) : Prop where
  runs : S.prog.Executes H.runs H.X
  emb : ∀ ⦃t⦄, Active D t →
    (schedule (Main.actions D) (finish D) t).Embedding H t (Main.actions D t) (pos t)
  proto : (plan D H pos).Protocol Word.mode H.X

namespace Evidence

theorem pulse (path : Evidence D H pos) :
    Pulse.Evidence D H pos (plan D H pos) :=
  ⟨path.emb,fun _ _ _ _ a => .inr (.inl a),fun _ _ _ a => .inr (.inl a),path.proto⟩

theorem probe {d : Ev Place} (path : Evidence D H pos)
    (ht : Active D t) (who : z.roleOf b t) (ok : z.Valid b (work D t) i)
    (here : H.X.ev x = .own t (t,pos t n) 0 d)
    (lt : z.pollAt b D t i < n) :
    ∃ q v, H.X.ev q = .own t (t,pos t (z.pollAt b D t i)) 1
      (.acc ⟨sharedBytes (block t) (z.offset (!b)) 8,
        .read (.strong .acquire (z.testScope b t)) (.wait (.parity (Feed.phase b i%2 == 0))) v⟩) ∧
      (plan D H pos).wait (.mb (block t) (z.offset (!b))) (Feed.phase b i) q := by
  have earlier := (path.emb ht).mono lt
  obtain ⟨r,m,hr,form,_⟩ := (path.emb ht).prior (i:=pos t n)
    ⟨x,0,_,here⟩ earlier (Feed.poll_get ht who ok)
  obtain ⟨u,rfl⟩ := form.1.1
  obtain ⟨q,ev⟩ := H.earlier here (n:=1) (j:=0)
    (z:=.acc ⟨sharedBytes (block t) (z.offset (!b)) 8,
       .read (.strong .acquire (z.testScope b t)) (.wait (.parity (Feed.phase b i%2 == 0))) (u.own 1)⟩)
    (.inl earlier) (by rw [ownAt,hr]; rfl)
  exact ⟨q,u.own 1,ev,.inl (.inl ⟨t,z,b,i,u.own 1,ht,who,ok,rfl,rfl,ev⟩)⟩

theorem fence (path : Evidence D H pos) {d : Fence}
    (ht : Active D t) (here : H.X.ev x = .own t (t,pos t n) 0 (.issue op))
    (hit : (Main.actions D t)[j]? = some (fixed ⟨[[.fence d]],[]⟩))
    (lt : j < n) :
    ∃ f, H.X.ev f = .own t (t,pos t j) 0 (.fence d) := by
  have earlier := (path.emb ht).mono lt
  obtain ⟨r,m,hr,form,_⟩ := (path.emb ht).prior (i:=pos t n) ⟨x,0,_,here⟩ earlier hit
  obtain rfl := form.1.1
  exact H.earlier here (n:=0) (j:=0) (z:=.fence d) (.inl earlier) (by rw [ownAt,hr]; rfl)

end Evidence
end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Evidence.fence
