import Kernels.TopkMask.RangeSignal
import Kernels.TopkMask.Posts
import Kernels.TopkMask.LaneSuffix

/-! # Every counter access belongs to a post or to the final reset

For an ordinary row, the post number is zero during setup and one
plus the digit during the four passes. A copied row has only post
zero. The reset indices do not depend on the intra-row decisions. -/

namespace Lachesis.TopkMask.History.Trace
open Front Exec
set_option Elab.async false
variable {S : Launches} {H : History S} {t : S.Thread} {T : H.Trace t}
    {e : H.E} {op : Op Empty .thread} {n k i u : Nat}

private theorem on_post {x : Ev (Option Nat × Loc)} {p s j base : Nat}
    (he : H.X.ev e = .own t (t,n) k x)
    (seen : H.X.ev e = .own t (t,T.path.pos p) s x)
    (loc : (j = base+1 ∧ s = 0) ∨ (j = base+2 ∧ (s = 0 ∨ s = 1)))
    (a : T.Post i u) (idx : p + base = a.index + j) :
    (n = T.path.pos (a.index+1) ∧ k = 0) ∨
    (n = T.path.pos (a.index+2) ∧ (k = 0 ∨ k = 1)) := by
  obtain ⟨_,eq,key,_⟩ := Event.own.inj (he.symm.trans seen)
  rw [(Prod.mk.inj eq).2,key]
  rcases loc with ⟨_,s⟩|⟨_,s⟩
  · exact .inl ⟨congrArg T.path.pos (by omega),s⟩
  · exact .inr ⟨congrArg T.path.pos (by omega),s⟩

theorem counter_pos (T : H.Trace t) (F : T.Finish)
    (he : H.X.ev e = .own t (t,n) k (.acc ⟨stateWord t 3080,op⟩)) :
    t.2.2.val = 0 ∧
      ((∃ i u, ∃ a : T.Post i u,
         (n = T.path.pos (a.index+1) ∧ k = 0) ∨
         (n = T.path.pos (a.index+2) ∧ (k = 0 ∨ k = 1))) ∨
       (k = 0 ∧
         ((n = T.path.pos (T.seq.endPos+2) ∧ T.seq.endPos+2 < T.path.count) ∨
          (n = T.path.pos (T.seq.endPos+12) ∧ Reset.clears F.reply ∧
           op = .write (.strong .release .gpu) 0)))) := by
  rcases T.state_cases he with ⟨i,⟨r⟩,use⟩|⟨i,⟨r⟩,use⟩|⟨j,pc,z,l,pos,hit,own,seen⟩
  · rcases use r with ⟨pc,⟨g⟩⟩|⟨d,b,pc,⟨g⟩⟩
    · obtain ⟨lead,loc⟩ := Signal.setup g
      have known := T.knows g.event g.seen r.live (by unfold Radix.Row.setupIndex; omega)
      obtain ⟨a,eq⟩ := known.setup r lead
      refine ⟨lead,.inl ⟨i,0,a,on_post (base := 3) he g.event loc a ?_⟩⟩
      rw [eq]
      unfold Radix.Row.setupIndex
      omega
    · obtain ⟨rfl,lead,loc⟩ := Signal.digit g
      have known := T.knows g.event g.seen r.live (by unfold Radix.Row.index; omega)
      obtain ⟨a,eq⟩ := known.digit r lead g.hd
      refine ⟨lead,.inl ⟨i,d+1,a,on_post (base := 0) he g.event loc a ?_⟩⟩
      rw [eq]
      unfold Radix.Row.index Radix.Row.offset
      omega
  · obtain ⟨pc,⟨g⟩⟩ := use r
    obtain ⟨lead,loc⟩ := Signal.handoff g
    have known := T.knows g.event g.seen r.live (by unfold Copy.Row.index; omega)
    obtain ⟨a,eq⟩ := known.copy r lead
    refine ⟨lead,.inl ⟨i,0,a,on_post (base := 0) he g.event loc a ?_⟩⟩
    rw [eq]
    unfold Copy.Row.index
    omega
  · obtain ⟨stage,lead,⟨rfl,_⟩|⟨rfl,c,value⟩⟩ := F.counter_cases hit own
    · exact ⟨lead,.inr ⟨stage,.inl ⟨pos,seen⟩⟩⟩
    · exact ⟨lead,.inr ⟨stage,.inr ⟨pos,c,value⟩⟩⟩

end Lachesis.TopkMask.History.Trace
#print axioms Lachesis.TopkMask.History.Trace.counter_pos
