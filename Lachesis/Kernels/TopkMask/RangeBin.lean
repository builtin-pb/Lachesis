import Kernels.TopkMask.RangeParts
import Kernels.TopkMask.DigitClock

/-! # One of the three versions of a histogram bin

The slot and operation are independent of the decomposition chosen
to read the script. In particular the number of preceding meetings
fixes both the digit and its segment. -/

namespace Lachesis.TopkMask
open Front Exec
set_option Elab.async false

variable {S : Launches} {H : History S} {t : S.Thread} {T : H.Trace t}
    {e : H.E} {op : Op Empty .thread} {x y : Ev (Option Nat × Loc)}
    {n k u s i d d' b b' pc q : Nat}

namespace Radix.Row.At
variable {r r' : Radix.Row T i}

theorem time_unique (a : r.At d b pc e x) (z : r'.At d' b' q e y) : d = d' ∧ b = b' := by
  have index := T.path.inc.injective
    (Prod.mk.inj (Event.own.inj (a.event.symm.trans z.event)).2.1).2
  have ha := a.time.2
  rw [index,z.time.2] at ha
  have := a.hb
  have := z.hb
  omega

theorem bin (a : r.At d b pc e (.acc ⟨stateWord t (4*u+1024*s),op⟩))
    (hu : u < 256) (hs : s < 3) :
    t.2.2.val = u ∧
      ((s = (4*i+d)%3 ∧ b = 2 ∧ pc = 442) ∨
       (s = (4*i+d+1)%3 ∧ b = 2 ∧ pc = 452 ∧ t.2.1.val%3 = 0 ∧ op = .write .weak 0) ∨
       (s = (4*i+d)%3 ∧ b = 5 ∧ pc = 466 ∧ op.writes = false)) := by
  obtain ⟨ht,h⟩ := a.access.bins rfl (by omega)
  rcases h with ⟨eq,h⟩|⟨eq,h⟩|⟨eq,h⟩
  · exact ⟨by omega,.inl ⟨by omega,h⟩⟩
  · exact ⟨by omega,.inr (.inl ⟨by omega,h⟩)⟩
  · exact ⟨by omega,.inr (.inr ⟨by omega,h⟩)⟩

theorem bin_unique
    (a : r.At d b pc e (.acc ⟨stateWord t (4*u+1024*s),op⟩))
    (z : r'.At d' b' q e (.acc ⟨stateWord t (4*u+1024*s),op⟩))
    (hu : u < 256) (hs : s < 3) : d = d' ∧ b = b' ∧ pc = q := by
  obtain ⟨rfl,rfl⟩ := a.time_unique z
  exact ⟨rfl,rfl,by
    rcases (a.bin hu hs).2 with h|h|h <;> rcases (z.bin hu hs).2 with g|g|g <;> omega⟩

end Radix.Row.At

theorem History.Trace.bin_cases (T : H.Trace t)
    (he : H.X.ev e = .own t (t,n) k (.acc ⟨stateWord t (4*u+1024*s),op⟩))
    (hu : u < 256) (hs : s < 3) :
    let x := Ev.acc ⟨stateWord t (4*u+1024*s),op⟩
    t.2.2.val = u ∧
      ((∃ i d, d < 4 ∧ Nonempty (Radix.Row T i) ∧
         ((s = (4*i+d)%3 ∧ ∀ r : Radix.Row T i, Nonempty (r.At d 2 442 e x)) ∨
          (s = (4*i+d+1)%3 ∧ t.2.1.val%3 = 0 ∧ op = .write .weak 0 ∧
            ∀ r : Radix.Row T i, Nonempty (r.At d 2 452 e x)) ∨
          (s = (4*i+d)%3 ∧ op.writes = false ∧ ∀ r : Radix.Row T i, Nonempty (r.At d 5 466 e x)))) ∨
       (∃ i, Nonempty (Copy.Row T i) ∧ t.2.1.val%3 = 0 ∧ s = (4*i+4)%3 ∧
         op = .write .weak 0 ∧ ∀ r : Copy.Row T i, Nonempty (r.HandoffAt 194 e x)) ∨
       (op = .write .weak 0 ∧ k = 0 ∧ ∀ F : T.Finish, Reset.clears F.reply ∧
         n = T.path.pos (T.seq.endPos + (F.flagPos+1+s)) ∧
           T.seq.endPos + (F.flagPos+1+s) < T.path.count)) := by
  let x := Ev.acc ⟨stateWord t (4*u+1024*s),op⟩
  have ne : 4*u+1024*s ≠ 3080 := by omega
  rcases T.state_cases he with ⟨i,⟨r⟩,use⟩|⟨i,⟨r⟩,use⟩|⟨j,pc,z,l,pos,hit,own,seen⟩
  · have digit (r : Radix.Row T i) : ∃ d b pc, Nonempty (r.At d b pc e x) := by
      rcases use r with ⟨_,⟨a⟩⟩|h
      · have := (a.auxiliary ne).1
        omega
      · exact h
    obtain ⟨d,b,pc,⟨a⟩⟩ := digit r
    have each (r' : Radix.Row T i) : Nonempty (r'.At d b pc e x) := by
      obtain ⟨d',b',q,⟨g⟩⟩ := digit r'
      obtain ⟨hd,hb,hp⟩ := a.bin_unique g hu hs
      subst d' b' q
      exact ⟨g⟩
    obtain ⟨tId,action⟩ := a.bin hu hs
    refine ⟨tId,.inl ⟨i,d,a.hd,⟨r⟩,?_⟩⟩
    rcases action with ⟨slot,rfl,rfl⟩|⟨slot,rfl,rfl,c,op⟩|⟨slot,rfl,rfl,quiet⟩
    · exact .inl ⟨slot,each⟩
    · exact .inr (.inl ⟨slot,c,op,each⟩)
    · exact .inr (.inr ⟨slot,quiet,each⟩)
  · obtain ⟨pc,⟨a⟩⟩ := use r
    obtain ⟨eq,_,leader,lane,op⟩ := a.erased ne
    refine ⟨by omega,.inr (.inl ⟨i,⟨r⟩,leader,by omega,op,?_⟩)⟩
    intro r'
    obtain ⟨q,⟨g⟩⟩ := use r'
    obtain rfl := (g.erased ne).2.1
    exact ⟨g⟩
  · obtain ⟨F⟩ := T.finish
    obtain ⟨stage,op,_,lane,_,_,eq,_⟩ := F.reset_bin hit own ne
    refine ⟨by omega,.inr (.inr ⟨op,stage,?_⟩)⟩
    intro F'
    obtain ⟨_,_,clear,_,s',_,eq',time⟩ := F'.reset_bin hit own ne
    have slot : s' = s := by omega
    rw [time,slot] at pos seen
    exact ⟨clear,pos,seen⟩

end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.History.Trace.bin_cases
