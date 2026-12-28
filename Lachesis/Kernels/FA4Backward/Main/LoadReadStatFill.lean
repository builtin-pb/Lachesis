import Kernels.FA4Backward.Main.LoadReadStatGet
import Kernels.FA4Backward.Main.LoadReadPublishStats

/-! # The unique statistics copy completing a particular round -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxHeartbeats 520000
set_option maxRecDepth 13000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p : Nat} {z : Feed} {b : Bool}
  {x y q f : H.E} {a : Tile.Plane} {v : Val} {r : Record}
  {w : Told} {d : Ev Place}


theorem StatFill.signal (a : StatFill D H pos t z i x)
    (path : Evidence D H pos) :
    ∃ o e s w, (H.runs t)[pos t (z.sendAt true D t i 1)]? =
      some (record D t (statBuffer z) (firstTile D t+i) (statBase z) z.ready w) ∧
      H.X.ev o = .own t (t,pos t (z.sendAt true D t i 1)) 0 (.issue .bulkMb) ∧
      H.X.ev e = .unit o ⟨D.localBytes t (source D t (statBuffer z) (firstTile D t+i)) 512,
        .read .weak (.feed .src) (w.unit 0 1)⟩ ∧
      H.X.ev x = .unit o ⟨sharedBytes (block t) (statBase z) 512,.copy e⟩ ∧
      H.X.ev s = .unit o (.signal (sharedBytes (block t) z.ready 8)
        (.mb 0 (-512)) (w.unit 0 2)) ∧
      (plan D H pos).arr (.mb (block t) z.ready) i 1 s := by
  obtain ⟨o,e,w,hr,own,copy⟩ := a.body path.runs
  unfold record at hr
  obtain ⟨o',r,b,s,y,_,read,cp,sig,_,only,cover⟩ := tile_events path.runs hr
  have eq := only _ _ own
  subst o'
  have eq : x = b := by
    rcases cover x _ copy with rfl|rfl|rfl|⟨bad,_⟩
    · cases (Lachesis.Access.mk.inj (Event.unit.inj (read.symm.trans copy)).2).2
    · rfl
    · cases (Lachesis.Access.mk.inj (Event.unit.inj (sig.symm.trans copy)).2).2
    exact (bad rfl).elim
  subst b
  have credit : (parts z.ready i)[0]? = some 512 := by rcases a.kind with rfl|rfl <;> rfl
  have width : nFull (block t) z.ready + 0 = 1 := by rcases a.kind with rfl|rfl <;> rfl
  have tick := a.ticket
  refine ⟨o,r,s,w,hr,own,read,cp,sig,.inl ?_⟩
  rw [← width] at tick ⊢
  exact tick.completion (ls:=D.localBytes t (source D t (statBuffer z) (firstTile D t+i)) 512)
    (ld:=sharedBytes (block t) (statBase z) 512) (lf:=[]) (r:=w.unit 0 1) (s:=w.unit 0 2)
    (k:=0) (b:=512) (by rw [width]) credit hr own sig

theorem StatFill.unique (a : StatFill D H pos t z i x) (b : StatFill D H pos u z i y)
    (path : Evidence D H pos) (same : block t = block u) : x = y := by
  have ticket := a.ticket
  rw [same] at ticket
  obtain rfl := ticket.unique b.ticket
  obtain ⟨o,e,w,hr,own,copy⟩ := a.body path.runs
  obtain ⟨o',e',w',_,own',copy'⟩ := b.body path.runs
  unfold record at hr
  obtain ⟨j,r,v,s,g,_,read,_,sig,_,only,cover⟩ := tile_events path.runs hr
  have e₁ := only _ _ own
  subst j
  have eq := only _ _ own'
  subst o'
  have plain {f k : H.E}
      (h : H.X.ev f = .unit o ⟨sharedBytes (block t) (statBase z) 512,.copy k⟩) : f = v := by
    rcases cover f _ h with rfl|rfl|rfl|⟨bad,_⟩
    · cases (Lachesis.Access.mk.inj (Event.unit.inj (read.symm.trans h)).2).2
    · rfl
    · cases (Lachesis.Access.mk.inj (Event.unit.inj (sig.symm.trans h)).2).2
    exact (bad rfl).elim
  exact (plain copy).trans (plain copy').symm

theorem StatFill.publish (a : StatFill D H pos u z j x)
    (r : StatUse D H pos t z i y) (path : Evidence D H pos)
    (same : block u = block t) (le : j ≤ i) : H.X.Cause x y := by
  obtain ⟨n,l,addr,val,lt,_,posL,_,_,read⟩ := r.read
  obtain ⟨q,w,atWait,ask⟩ := stat_wait path r.active r.role r.turn r.kind read lt
  obtain ⟨o,e,s,w',hr,own,_,copy,sig,pay⟩ := a.signal path
  rw [same] at pay
  exact stat_publish r.active same own copy sig atWait read posL ((path.emb r.active).mono lt)
    path.proto pay ask (by omega)

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.StatFill.publish
#print axioms Lachesis.Backward.Main.Load.StatFill.unique
