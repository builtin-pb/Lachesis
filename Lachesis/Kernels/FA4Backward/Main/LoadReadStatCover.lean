import Kernels.FA4Backward.Main.LoadReadStatFill
import Kernels.FA4Backward.Main.LoadReadSender

/-! # A statistics read forces its round's entire producer record -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxHeartbeats 520000
set_option maxRecDepth 13000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p : Nat} {z : Feed} {b : Bool}
  {x y q f : H.E} {a : Tile.Plane} {v : Val} {r : Record}
  {w : Told} {d : Ev Place}


theorem StatUse.writer (r : StatUse D H pos t z i y) (path : Evidence D H pos) :
    ∃ u x, block u = block t ∧ StatFill D H pos u z i x := by
  obtain ⟨n,l,addr,val,lt,_,posL,_,_,read⟩ := r.read
  obtain ⟨q,w,atWait,ask⟩ := stat_wait path r.active r.role r.turn r.kind read lt
  obtain ⟨u,⟨hu,eq,role,el⟩,_⟩ := sender r.active (Nat.mod_lt (block t) Nat.two_pos)
  have same : block u = block t := by omega
  have turn : i < work D u := by rw [work_eq D same]; exact r.turn
  have ticket := Feed.stat_ticket hu role el turn (z:=z) (by rcases r.kind with rfl|rfl <;> rfl)
  rw [← same] at ask
  obtain ⟨_,eff⟩ := ticket.reached path ask i.lt_succ_self
  obtain ⟨_,_,hr,form⟩ := eff.shaped path hu (Feed.stat_get el role turn r.kind)
  obtain ⟨u',rfl⟩ := form.1
  unfold record at hr
  obtain ⟨o,r',b,s,y',own,_,cp,_⟩ := tile_events path.runs hr
  exact ⟨u,b,same,ticket,r.kind,⟨o,u',hr,own,by rw [issueOf,cp]⟩,
    obj_unit cp,by rw [Writes,acc?,cp]; rfl⟩

theorem StatUse.covered (r : StatUse D H pos t z i y) (path : Evidence D H pos)
    (hit : H.X.In y (some 1,sm c p)) :
    ∃ x, H.X.Writes x ∧ ¬ H.X.IsInit x ∧ H.X.In x (some 1,sm c p) ∧ H.X.Cause x y := by
  obtain ⟨u,x,same,w⟩ := r.writer path
  obtain ⟨_,_,_,_,_,ev⟩ := w.body path.runs
  refine ⟨x,w.writes,by simp [IsInit,ev],?_,w.publish r path same le_rfl⟩
  obtain ⟨cta,lo,hi,_⟩ := r.region hit
  rw [In,(fp_unit ev).trans (Reduction.shared_map S _ _ 512)]
  exact mem_sharedBytes.mpr ⟨p-statBase z,by omega,by rw [same,cta,Nat.add_sub_of_le lo]⟩

theorem StatFill.free (w : StatFill D H pos t z i x) (path : Evidence D H pos)
    (issue : H.X.ev y = .own t (t,pos t (z.sendAt true D t i 1)) 0 (.issue .bulkMb)) :
    ∃ q v, H.X.ev q = .own t (t,pos t (z.pollAt true D t i)) 1
      (.acc ⟨sharedBytes (block t) (z.ready+8) 8,
        .read (.strong .acquire .cta) (.wait (.parity (i%2 == 0))) v⟩) ∧
      (plan D H pos).wait (.mb (block t) (z.ready+8)) i q := by
  have h := w.ticket
  have ne : z ≠ .kt := by rcases w.kind with rfl|rfl <;> decide
  have prior : z.pollAt true D t i < z.sendAt true D t i 1 := by
    unfold Feed.pollAt Feed.sendAt
    apply Nat.add_lt_add_left
    exact h.bounds.1
  have role : z.roleOf true t := by rcases w.kind with rfl|rfl <;> exact h.role
  obtain ⟨q,v,ev,ask⟩ := path.probe (z:=z) (b:=true) h.active role
    ⟨h.turn.le,fun e => (ne e).elim⟩ issue prior
  have localEq : z.testScope true t = .cta := by rcases w.kind with rfl|rfl <;> rfl
  rw [localEq] at ev
  exact ⟨q,v,ev,ask⟩

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.StatUse.covered
#print axioms Lachesis.Backward.Main.Load.StatFill.free
