import Kernels.FA4Backward.Main.ForwardWait
import Kernels.FA4Backward.Main.ForwardMessage

/-! # Nothing from after the stopped stage is present

The leader's own blocking read-modify-write is the only possible
grant. If the leader is still at that wait, the allocator has
space for all sixteen units. Likewise the initial tests are before
the two stores to the hand-over byte. -/

namespace Lachesis.Backward.Main.Alloc
open Front Setup Exec

open private name from Kernels.FA4Backward.Main.AllocProtectSites in
theorem Events.origin {S : Launches} {H : History S} {c : Nat} {a : H.E}
    (ev : Events H c) (ha : Changed H c a .take) :
    ∃ t : S.Thread, ∃ i y, Site H c t i .take ∧ lane t = 0 ∧ H.X.ev a = .own t (t,i) 2 y := by
  obtain ⟨_,_,_,valid,_⟩ := H.graph
  obtain ⟨t,i,y,g,lead,_,he⟩ := name ev valid ha
  exact ⟨_,_,_,g,lead,he⟩

end Lachesis.Backward.Main.Alloc

namespace Lachesis.Backward.Main.Forward
open Front Setup Exec Alloc

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t : S.Thread}
  {i k n : Nat} {b : σ.E} {v : Val}

theorem Halt.not_posted (h : Halt σ D t i k b)
    (lead : lane t = 0) (lt : k < 5-block t%2) :
    ¬∃ w, Post σ.H (block t) (block t%2) w := by
  rintro ⟨w,u,j,p,hu,lu,eq,side,g,_,ev⟩
  obtain ⟨pos,emb,_⟩ := Cluster.rounds D σ.sound
  have ai := grant_position (pos:=pos) (emb t h.active) h.present h.granted
  have au : Active D u := ⟨hu⟩
  have aj := grant_position (pos:=pos) (emb u au) ⟨_,_,_,ev⟩ g
  obtain rfl := leader_eq h.active au h.issuer aj.1 lead lu eq side.symm
  obtain rfl := ai.2.trans aj.2.symm
  obtain ⟨_,eb⟩ := h.hereAt
  have after : σ.X.ev (Subtype.val w) = _ := σ.hp.own_iff.mp ev
  obtain ⟨_,_,_,_,ro,_⟩ := σ.hx.upTo
  have po := Prog.po_own ro eb after (.inr ⟨rfl,lt⟩)
  exact h.wait.1.1 (σ.hang.before (fun _ _ _ => σ.hx.upTo.po_trans) _ _ w.property po)

theorem Halt.no_grant (h : Halt σ D t i 2 b)
    (lead : lane t = 0) (even : block t%2 = 0) :
    ¬∃ a, Changed σ.H (block t) a .take := by
  rintro ⟨a,update⟩
  obtain ⟨u,j,y,site,lu,ev⟩ := (events D σ.sound _).origin update
  obtain ⟨pos,emb,_⟩ := Cluster.rounds D σ.sound
  have ai := grant_position (pos:=pos) (emb t h.active) h.present h.granted
  have au : Active D u := ⟨site.launch⟩
  have aj := site_position (pos:=pos) (emb u au) ⟨_,_,_,ev⟩ site
  have eq : hand (block t) = hand (block u) := by rw [hand,hand,site.cluster]

  obtain rfl := leader_eq h.active au h.issuer site.role lead lu eq
    (even.trans (show block u%2 = 0 from site.side).symm)
  obtain rfl := ai.2.trans aj.symm
  obtain ⟨_,eb⟩ := h.hereAt
  obtain ⟨r,hr,sh,pass⟩ := h.record
  obtain ⟨u,p,_,rr⟩ := passed (grant_clean t _) sh pass
  have first : r.own[2]? = some [.acc ⟨[word (block t)],
      .rmw .weak (.alloc (p.num 0) 16) (some (.wait (.room 16))) (u.own 2)⟩] := by
    rw [rr]
    simp only [grant,lead,even,show ¬(0 : Nat) = 1 by decide,↓reduceIte]
    rfl
  have after : σ.X.ev (Subtype.val a) = _ := σ.hp.own_iff.mp ev
  have same := one_stage σ.hx.upTo hr first after eb
  exact h.wait.1.1 (same ▸ Subtype.property a)

theorem Halt.room (h : Halt σ D t i 2 b)
    (lead : lane t = 0) (even : block t%2 = 0)
    (ev : σ.X.ev b = .own t (t,i) 2 (.acc ⟨[word (block t)],
      .rmw .weak (.alloc n 16) (some (.wait (.room 16))) v⟩)) : False := by
  have updates := (events D σ.sound (block t)).updates D (Handle.census D σ.sound)
  exact (Updates.answer D σ.hi σ.hx σ.hang σ.hp σ.ok updates ev
    (.inl ⟨n,v,rfl,h.no_grant lead even⟩)).not_blocked h.blocked

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.Halt.room
#print axioms Lachesis.Backward.Main.Forward.Halt.not_posted
