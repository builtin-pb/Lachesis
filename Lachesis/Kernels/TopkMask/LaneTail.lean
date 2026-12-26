import Kernels.TopkMask.TurnClock

/-! # Positions in the final handoff

Indices are relative to the start of the reset suffix. Between its
two mandatory barriers the leader publishes a mark and the flag.
All threads read the flag after the second barrier.
-/

namespace Lachesis.TopkMask.History.Trace
open Front Exec Lane
variable {S : Launches} {H : History S} {t : S.Thread}

structure Finish (T : H.Trace t) where
  first : Told
  ticket : Told × Pick
  second : Told
  reply : Told × Pick
  last : Told
  eq : T.seq.done =
    Bar.item t Site.last (T.seq.atRow T.seq.count).meets first ++
    Reset.wrote t (T.seq.atRow T.seq.count).phase ticket ++
    Bar.item t Site.flag ((T.seq.atRow T.seq.count).meets+1) second ++
    Reset.ending t (T.seq.atRow T.seq.count).meets reply last

theorem finish (T : H.Trace t) : Nonempty T.Finish := by
  obtain ⟨a,x,b,y,c,h⟩ := T.seq.finish
  exact ⟨⟨a,x,b,y,c,h⟩⟩

namespace Finish
variable {T : H.Trace t} (F : T.Finish)

def old := (F.ticket.1.own 0).loaded 4 (F.ticket.2.num 0)

def value := resetFlag F.old (3*((T.seq.atRow T.seq.count).phase+1))

def beforeRead :=
  Bar.item t Site.last (T.seq.atRow T.seq.count).meets F.first ++
  Reset.wrote t (T.seq.atRow T.seq.count).phase F.ticket ++
  Bar.item t Site.flag ((T.seq.atRow T.seq.count).meets+1) F.second

def flagPos := F.beforeRead.length

theorem flagPos_eq : F.flagPos = if t.2.2.val = 0 then 6 else 2 := by
  unfold flagPos beforeRead Reset.wrote
  split <;> simp [Bar.item, *]

theorem mark_get (leader : t.2.2.val = 0) :
    T.seq.done[2]? = some (763,Action.add (stateWord t 3080) 1 (F.ticket.1.own 0) true) := by
  rw [F.eq,Reset.wrote,ite_eq_left leader]
  rfl

theorem store_get (leader : t.2.2.val = 0) :
    T.seq.done[3]? = some (767,Action.writes .weak [Reset.flag t] [F.value]) := by
  rw [F.eq,Reset.wrote,ite_eq_left leader]
  rfl

theorem read_get :
    T.seq.done[F.flagPos]? = some (770,Action.reads [Reset.flag t] F.reply.1) := by
  rw [F.eq]
  change (F.beforeRead ++ Reset.ending t (T.seq.atRow T.seq.count).meets F.reply F.last)[F.flagPos]? = _
  rw [List.getElem?_append_right (show F.beforeRead.length ≤ F.flagPos from le_rfl)]
  change (Reset.ending t _ F.reply F.last)[F.flagPos-F.flagPos]? = _
  rw [Nat.sub_self]
  simp [Reset.ending]

include F in
theorem write_weight (lead : t.2.2.val = 0) : weight (T.seq.done.take 3) = 1 := by
  rw [F.eq,Reset.wrote,ite_eq_left lead]
  change weight (Bar.item t Site.last (T.seq.atRow T.seq.count).meets F.first ++
    [(761,⟨[[.fence (.thread .acqRel .gpu)]],[]⟩),
     (763,Action.add (stateWord t 3080) 1 (F.ticket.1.own 0) true)]) = 1
  rw [weight.append,weight.bar,weight.cons,weight.quiet Quiet.fence,weight.quiet Quiet.add]

theorem read_weight : weight (T.seq.done.take F.flagPos) = 2 := by
  have silent : weight (Reset.wrote t (T.seq.atRow T.seq.count).phase F.ticket) = 0 := by
    unfold Reset.wrote
    split
    · exact weight.none t (fun _ =>
        Quiet.fence.cons (Quiet.add.cons (Quiet.writes.cons Quiet.fence.tagged)))
    · rfl
  rw [F.eq,flagPos,beforeRead,List.take_left,weight.append,weight.append,
    silent,weight.bar,weight.bar]

theorem bin_get (clear : Reset.clears F.reply) (lane : t.2.2.val < 256)
    {d : Nat} (hd : d < 3) :
    T.seq.done[F.flagPos+1+d]? = some (778+d,
      Action.writes .weak [stateWord t (4*t.2.2.val + 1024*d)] [0]) := by
  rw [F.eq]
  change (F.beforeRead ++ Reset.ending t (T.seq.atRow T.seq.count).meets F.reply F.last)[F.flagPos+1+d]? = _
  rw [List.getElem?_append_right (show F.beforeRead.length ≤ F.flagPos+1+d by
    change F.flagPos ≤ _; omega),show F.flagPos+1+d - F.beforeRead.length = d+1 by
    unfold flagPos; omega,Reset.ending,ite_eq_left clear,Reset.bins,ite_eq_left lane]
  simp [List.getElem?_append_left,hd]

theorem release_get (lead : t.2.2.val = 0) (clear : Reset.clears F.reply) :
    T.seq.done[12]? = some
      (787,Action.writes (.strong .release .gpu) [stateWord t 3080] [0]) := by
  rw [F.eq,Reset.wrote,ite_eq_left lead,Reset.ending,ite_eq_left clear,Reset.bins,
    ite_eq_left (by omega),Reset.released,ite_eq_left lead]
  rfl

end Finish
end Lachesis.TopkMask.History.Trace
#print axioms Lachesis.TopkMask.History.Trace.Finish.mark_get
#print axioms Lachesis.TopkMask.History.Trace.Finish.read_weight
