import Kernels.FA4Backward.Main.LoadReadEffect
import Kernels.FA4Backward.Main.LoadReadFull
import Kernels.FA4Backward.Main.LoadReadEvidence
import Kernels.FA4Backward.Main.LoadReadOperand

/-! # Receiving a tile and forwarding the fact of its receipt -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 460000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h : Nat} {z : Feed} {b : Bool} {x y q f : H.E}
  {a : Tile.Plane} {v : Val} {op : AsyncOp} {p : Nat → Nat}

namespace Evidence

theorem ready (path : Evidence D H pos)
    (who : Issuer.Selected D t) (group : z.localWord = false)
    (ok : z.Valid false (work D t) i)
    (here : H.X.ev x = .own t (t,pos t n) 0 (.issue op))
    (lt : z.pollAt false D t i < n) :
    ∃ q v, H.X.ev q = .own t (t,pos t (z.pollAt false D t i)) 1
      (.acc ⟨sharedBytes (block t) z.ready 8,
        .read (.strong .acquire .cluster) (.wait (.parity ((i+1)%2 == 0))) v⟩) ∧
      (plan D H pos).wait (.mb (block t) z.ready) (i+1) q := by
  have role : z.roleOf false t := by
    simp only [Feed.roleOf,group,Bool.false_eq_true,↓reduceIte]
    exact who.role
  obtain ⟨q,v,ev,ask⟩ := path.probe who.active role ok here lt
  simp only [Feed.testScope,who.even,group,Bool.false_eq_true,↓reduceIte] at ev
  exact ⟨q,v,ev,ask⟩

theorem consume (path : Evidence D H pos)
    (who : Issuer.Selected D t) (group : z.localWord = false)
    (ok : z.Valid false (work D t) i)
    (here : H.X.ev x = .own t (t,pos t (Issuer.site D t k)) 0 (.issue op))
    (inOrder : Issuer.Uses D t z i k) :
    ∃ q v j f, H.X.ev q = .own t (t,pos t (z.pollAt false D t i)) 1
      (.acc ⟨sharedBytes (block t) z.ready 8,
        .read (.strong .acquire .cluster) (.wait (.parity ((i+1)%2 == 0))) v⟩) ∧
      (plan D H pos).wait (.mb (block t) z.ready) (i+1) q ∧
      H.X.ev f = .own t (t,pos t j) 0 (.fence .tcAfter) ∧
      pos t (z.pollAt false D t i) < pos t j ∧ pos t j < pos t (Issuer.site D t k) := by
  obtain ⟨j,hit,left,right,_⟩ := inOrder
  obtain ⟨q,v,ev,ask⟩ := path.ready who group ok here (lt_trans left right)
  obtain ⟨f,ef⟩ := path.fence (d:=.tcAfter) who.active here hit right
  exact ⟨q,v,j,f,ev,ask,ef,(path.emb who.active).mono left,(path.emb who.active).mono right⟩

theorem commit (path : Evidence D H pos)
    (who : Issuer.Selected D t) (ht : i < work D t)
    (group : z.localWord = false) (ne : z ≠ .kt)
    (send : (Main.actions D t)[z.sendAt false D t i 0]? = some (.commitBoth t (z.ready+8)))
    (rank : block u = block t+h) (hh : h < 2)
    (ask : (plan D H pos).wait (.mb (block u) (z.ready+8)) n q) (hi : i < n) :
    ∃ o s v, H.X.ev o = .own t (t,pos t (z.sendAt false D t i 0)) 0 (.issue .commit) ∧
      H.X.ev s = .unit o (.signal (sharedBytes (block u) (z.ready+8) 8) (.mb 1 0) v) ∧
      (plan D H pos).arr (.mb (block u) (z.ready+8)) i 0 s := by
  have tick := Feed.multicast_ticket who.active who.role who.even who.elect ht group ne hh
  rw [rank] at ask
  obtain ⟨e,eff⟩ := tick.observed path ask hi
  obtain ⟨_,_,hr,form⟩ := eff.shaped path who.active send
  obtain ⟨v,rfl⟩ := form.1
  obtain ⟨o,s,own,ev⟩ := Pulse.multicast_events path.runs hr hh
  rw [rank]
  exact ⟨o,s,_,own,ev,.inl (tick.multicast group rfl hr own ev)⟩

end Evidence
end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Evidence.commit
