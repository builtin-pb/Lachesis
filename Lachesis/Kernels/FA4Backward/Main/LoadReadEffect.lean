import Kernels.FA4Backward.Main.LoadReadEvidence

/-! # Inverting an actual update in a possibly stopped execution

An observed completion need not have a later instruction in its
thread. Its update still identifies a nonquiet instruction, and its
precise ordinal determines the recorded action at that instruction.
-/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 460000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h : Nat} {z : Feed} {b : Bool} {x y q f : H.E}
  {a : Tile.Plane} {v : Val} {op : AsyncOp} {p : Nat → Nat}


theorem Evidence.shaped (path : Evidence D H pos) {a : Act} {event : Ev Place}
    (active : Active D t)
    (hit : (Main.actions D t)[i]? = some a)
    (own : H.X.ev x = .own t (t,pos t i) 0 event)
    (loud : ∀ v o w val, event ≠ Fields.read t v o w val) :
    ∃ r m, (H.runs t)[pos t i]? = some r ∧ shape t a m r := by
  obtain ⟨n,j,eq,site⟩ := H.own own
  have en : n = pos t i := (Prod.mk.inj eq).2.symm
  subst n
  unfold ownAt at site
  cases hr : (H.runs t)[pos t i]? with
  | none => simp [hr] at site
  | some r =>
    rcases (path.emb active).observed hr ⟨_,_,_,own⟩ with hidden|⟨k,b,m,get,same,form⟩
    · rcases hidden with rfl|⟨_,st,hs,hx⟩
      · simp [hr] at site
      simp only [hr,Option.bind_some,hs,List.getElem?_cons_zero] at site
      obtain ⟨v,_,o,w,val,e⟩ := hx _ (List.mem_of_getElem? site)
      exact (loud v o w val e).elim
    obtain rfl := (path.emb active).mono.injective same
    obtain rfl := Option.some.inj (get.symm.trans hit)
    exact ⟨r,m,rfl,form.1⟩

theorem Effect.shaped {w : Word} {d : Upd} {a : Act}
    (eff : Effect H x t (pos t i) w d)
    (path : Evidence D H pos) (active : Active D t)
    (hit : (Main.actions D t)[i]? = some a) :
    ∃ r m, (H.runs t)[pos t i]? = some r ∧ shape t a m r := by
  cases eff with
  | localRmw _ own | remote _ _ _ _ _ own => exact path.shaped active hit own (by simp [Fields.read])
  | unit _ _ _ own _ => exact path.shaped active hit own (by intro _ _ _ _ e; cases e)

theorem Feed.Ticket.observed (ticket : z.Ticket b D t n i k)
    (path : Evidence D H pos)
    (ask : (plan D H pos).wait (.mb n (z.offset b)) m q) (lt : i < m) :
    ∃ e, Effect H e t (pos t (z.postAt b D t n i k)) (.mb n (z.offset b))
      ((Word.mode (.mb n (z.offset b)) i).upd k) := by
  have bound : k < (Word.mode (.mb n (z.offset b)) i).slots := by
    rw [z.slots b n i fun e => (ticket.kt e).1]
    exact ticket.limit
  obtain ⟨e,pay,_⟩ := ((path.proto.good H.ok q).wait ask).reached i lt k bound
  obtain ⟨w,z',d,c,other,eq,_,eff⟩ := plan.load
    (z.full_or_empty b fun e => (ticket.kt e).1) pay
  obtain ⟨rfl,eq'⟩ := Word.mb.inj eq
  obtain ⟨rfl,rfl⟩ := Feed.index_eq eq'
  obtain rfl := ticket.unique other
  exact ⟨e,eff⟩

theorem Feed.Ticket.reached (ticket : z.Ticket true D t (block t) i k)
    (path : Evidence D H pos)
    (ask : (plan D H pos).wait (.mb (block t) z.ready) m q) (lt : i < m) :
    ∃ e, Effect H e t (pos t (z.sendAt true D t i k)) (.mb (block t) z.ready)
      ((Word.mode (.mb (block t) z.ready) i).upd k) := by
  have own : z.extra (block t) k ≠ true := by
    intro extra
    have conflict := (ticket.odd extra).1
    omega
  have eff := ticket.observed path ask lt
  simp only [Feed.postAt,Bool.true_and,ite_eq_right own] at eff
  exact eff

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Feed.Ticket.reached
