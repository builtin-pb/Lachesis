import Kernels.FA4Backward.Main.HandleAccess
import Kernels.FA4Backward.Main.HandleSafe

/-! # Barrier five orders publication on the actual histories

Only issuer warps allocate. Their first barrier visit follows the
grant, even in the case when the visit has not yet returned. A visit
without a wait in another warp must be its last visit. -/

namespace Lachesis.Backward.Main.Handle
open Front Setup Script Exec

variable {S : Launches} {D : Setup S} {t : S.Thread} {H : History S}
  {i j k c : Nat} {w : Bool} {r : Record} {l : Place}
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

private theorem bar_touch {pc m : Nat} (h : Active D t)
    (b : shape t (.barrier t pc 5 416 w) m r) (pass : r.fails = false) :
    ∃ s ∈ r.own, ∃ y ∈ s, gate (block t) ∈ y.fp := by
  by_contra no
  apply bar_not_avoid h b pass
  constructor
  · intro s hs y hy l hl p
    exact no ⟨s,hs,y,hy,bar_protected h b hs hy hl p ▸ hl⟩
  rw [bar_unit b]
  simp

private theorem issuer_visit (ok : H.Sound) (h : Active D t) (hw : warp t = 12)
    (v : Visit H t i w) (pe : H.Present t i) :
    w = true ∧ ∃ j < i, Grant H t j := by
  obtain ⟨pc,m,r,hr,b,pass⟩ := v
  obtain ⟨s,hs,y,hy,mem⟩ := bar_touch h b pass
  rcases possible ok h hr pe with av|⟨_,g⟩|cut|⟨_,_,_,b',_,prev⟩
  · exact (bar_not_avoid h b pass av).elim
  · exact (alloc_gate g hs hy _ mem).elim
  · obtain ⟨z,hz⟩ := cut.read
    rw [Option.some.inj (hr.symm.trans hz)] at hs
    exact (handle_gate hs hy _ mem).elim
  exact ⟨(bar_wait b pass b').trans (prev hw).1,(prev hw).2⟩

private theorem last (ok : H.Sound) (h : Active D t) (lt : i < j)
    (v : Visit H t i false) (u : Visit H t j w) (pe : H.Present t j) : False := by
  have before := v.present (pe.before lt)
  by_cases hw : warp t = 12
  · cases (issuer_visit ok h hw v before).1
  obtain ⟨pos,mono,labels⟩ := (paths D).logged ok h
  have atPos {n : Nat} {b : Bool} (vis : Visit H t n b) (present : H.Present t n) :
      ∃ l, pos l = n ∧ l+2 ≤ (actions D t).length ∧
        (b = false → l+2 = (actions D t).length) := by
    obtain ⟨pc,m,r,hr,step,pass⟩ := vis
    have nonempty := bar_not_avoid h step pass
    rcases labels hr present with q|⟨l,a,k,e,atL,f,_⟩|⟨_,_,cut,_⟩
    · exact (nonempty (quiet q)).elim
    · rcases separated h hw e with out|⟨p,z,rfl,_,le,last⟩
      · exact (nonempty (out k r f)).elim
      exact ⟨l,atL,le,fun bz => last ((bar_wait step pass f).symm.trans bz)⟩
    exact (hw cut.issuer).elim
  obtain ⟨a,rfl,_,endA⟩ := atPos v before
  obtain ⟨b,rfl,le,_⟩ := atPos u pe
  have := mono.lt_iff_lt.mp lt
  have := endA rfl
  omega

private theorem different {m pc x : Nat} {u : Told} {rest : List (List (Ev Place))}
    {test : Bool} {z : Val}
    (e : handleRead t z = sync t m pc x false u rest test) : False := by
  have key := sync_head (t:=t) (m:=m) (pc:=pc) (x:=x) (ord:=false) (u:=u)
    (after:=rest) (test:=test)
  rw [← e] at key
  cases key

private theorem published (ok : H.Sound) (h : Active D t) {v : Val}
    (hr : (H.runs t)[i]? = some (handleRead t v)) (hc : H.Covered t i) :
    ∃ j < i, Visit H t j true := by
  rcases possible ok h hr (load_present hr hc) with av|⟨_,g⟩|cut|⟨_,_,_,b,_⟩
  · exact (handle_not_avoid t v av).elim
  · obtain ⟨_,_,_,eq⟩ := g.1
    exact (different eq).elim
  · obtain ⟨_,j,_,lt,_,visit⟩ := cut.grant
    exact ⟨j,lt,visit⟩
  obtain ⟨_,eq⟩ := b.1
  exact (different eq).elim

theorem census (D : Setup S) (ok : H.Sound) : Census H where
  writes _ _ _ loc hl ni hw := writes D ok loc hl ni hw
  gates _ _ hl ni := gates D ok hl ni
  last _ ht _ _ _ lt v u pe := last ok (D:=D) ⟨ht⟩ lt v u pe
  grant _ ht id _ _ v pe := (issuer_visit ok (D:=D) ⟨ht⟩
    (by unfold warp; rw [id]) v pe).2
  load _ ht _ _ hr hc := published ok (D:=D) ⟨ht⟩ hr hc

end Lachesis.Backward.Main.Handle

namespace Lachesis.Backward.Main
open Front

theorem uniform {S : Launches} (D : Setup S) {H : History S} (ok : H.Sound) :
    Slots.Uniform (schedule (actions D) (finish D)) (meeting (actions D)) H 1 :=
  control D ok ((Handle.census D ok).ready D) (paths D).walk (paths D).agree

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.uniform
