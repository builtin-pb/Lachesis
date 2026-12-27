import Kernels.GatedDelta.ProtocolJoined
import Kernels.GatedDelta.ProtocolRequired

/-! # A missing wait prevents the next phase from filling

On a paired channel the phase following the missing query requires
the opposite phase. One of its contributors must be this thread or
a thread that has met it since the query. Each contributor is placed
using the same seat table as for the preceding phase. -/

namespace Lachesis.GatedDelta.Protocol

open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c : Fin k.nctas}
    {J : Journal H c} {s : Place k c} {x : MbWord} {m p n r j u : Nat}
    {w l l' : Nat} {e e' b : Bool} {y : Channel}

private def waits (ts : List Tick) := ts.filter fun t => t.seat.isNone

private theorem append {ts us : List Tick} : waits (ts ++ us) = waits ts ++ waits us :=
  List.filter_append ..

private theorem loop {f g : Nat → List Tick} (h : ∀ i, waits (f i) = waits (g i)) :
    waits ((List.range n).flatMap f) = waits ((List.range n).flatMap g) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.range_succ,List.flatMap_append,List.flatMap_singleton,
      append,h,ih]

/-- Changing lane or election affects only contributions. -/
private theorem lane_waits (w n l l' : Nat) (e e' : Bool) :
    waits (body w l e n) = waits (body w l' e' n) := by
  unfold body
  split_ifs
  · apply loop
    intro i
    simp [waits,inverse,post,wait]
  · simp only [append]
    have middle : ∀ a b, waits ((List.range n).flatMap (state a)) =
        waits ((List.range n).flatMap (state b)) := by
      intro a b
      apply loop
      intro i
      unfold state
      split_ifs <;> simp [waits,wait,post]
    rw [middle _ (32*w+l'-128)]
    unfold init
    split_ifs <;> simp [waits,finish,wait,post]
  · apply loop
    intro i
    cases e <;> cases e' <;> simp [waits,first,wait,post]
  · apply loop
    intro i
    cases e <;> cases e' <;> simp [waits,load,fill,wait,post]
  · apply loop
    intro i
    cases e <;> cases e' <;> simp [waits,second,wait,post]
  · simp only [append]
    congr 1
    · apply loop
      intro i
      simp [waits,fetch,wait,post]
    · apply loop
      intro i
      unfold store
      split <;> simp [waits,fetch,wait,post]

theorem Place.beforeIssue (ht : s.tick ∈ body s.w s.lane s.elect n)
    (none : s.tick.seat = Option.none)
    (earlier : BeforeTick (body s.w l e n) (post r s.tick.j y b p u)
      s.tick.channel s.tick.back s.tick.u) : s.tick.rank < r := by
  obtain ⟨z,hz,lt,j,x,y,v,h⟩ := earlier
  have same : s.tick ∈ body s.w l e n := by
    have hw : s.tick ∈ waits (body s.w s.lane s.elect n) :=
      List.mem_filter.mpr ⟨ht,by simp [none]⟩
    rw [lane_waits s.w n s.lane l s.elect e] at hw
    exact (List.mem_filter.mp hw).1
  obtain rfl := body_unique _ _ _ _ hz same
    (by simp [Tick.label,h,j,post,x,y,v,none])
  exact lt

theorem Journal.Sound.filledOther (ok : J.Sound) (pair : x.channel.paired)
    (filled : J.Filled x (m + if x.back then 0 else 1)) :
    J.Filled ⟨x.channel,!x.back,x.stage⟩ m := by
  obtain ⟨a,h⟩ := filled 0 (Exec.Ring.Mode.valid_slots x.valid)
  obtain ⟨t,here,hs⟩ := h.locate
  obtain ⟨hi,ht,seat,eq,phase⟩ := t.arrived hs
  have old := (body_linked _ _ _ _ _ ht (by simp [seat])).1
  have name : t.tick.channel = x.channel := congrArg MbWord.channel eq
  have side : t.tick.back = x.back := congrArg MbWord.back eq
  have stage := congrArg MbWord.stage eq
  obtain ⟨z,hz,lt,hj,hx,hb,hu,none⟩ := old (by rw [name];exact pair)
  have prev : z.op t.i (prior k c t.i) = .wait ⟨x.channel,!x.back,x.stage⟩ (m+1) := by
    rw [Tick.op,none]
    simp only [Channel.take,hx,hj,hb,hu,phase,side,Channel.word]
    simp only [Channel.word] at stage
    rw [stage,name]
    cases x.back <;> simp
  obtain ⟨q,hq,_⟩ := here.priorWait (.inl ⟨hi,hz⟩) (.inr ⟨rfl,lt⟩) prev
  intro p hp
  obtain ⟨a,ha,_⟩ := ok.heard hq m (by omega) p hp
  exact ⟨a,ha⟩

namespace Journal.Joined

theorem respond (joins : J.Joined) (leadOK : ∀ w < 12, J.lead w < 32)
    (sel : s.Selected J.lead) (hs : s.op = .wait x m)
    (hi : s.i < tasks k c) (use : Uses (chunks k c s.i) y b j u)
    (paired : b → y.paired)
    (hp : p < (MbWord.mk y b 0).mode.slots) (hl : l < 32)
    (owner : Owner s.w l (decide (l = J.lead s.w)) p u y b)
    (same : s.lane = l ∨ across s.w y b p)
    (filled : J.Filled (y.word b (prior k c s.i+j)) (y.turn s.i (prior k c s.i+j) u))
    (earlier : ∀ r, post r j y b p u ∈ body s.w l (decide (l=J.lead s.w)) (chunks k c s.i) →
      s.tick.rank < r) : ∃ q, J.atEvent s q := by
  obtain ⟨w,hw,l',hl',r,hr⟩ := supplies leadOK (chunkPairs _ _ _) use paired hp
  have owner' := (body_assigned hw hl' _ _ _ hr p rfl).2
  obtain ⟨rfl,rfl,_⟩ := owner_unique owner owner' hl hl' rfl rfl
  exact joins.passed (t := ⟨_,_,_,s.i,_,hl,.inl ⟨hi,hr⟩⟩) sel hs ⟨hw,rfl⟩
    (p := p) rfl rfl rfl (earlier _ hr) same filled

theorem paired (joins : J.Joined) (leadOK : ∀ w < 12, J.lead w < 32)
    (sel : s.Selected J.lead) (hs : s.op = .wait x m)
    (hi : s.i < tasks k c) (ht : s.tick ∈ body s.w s.lane s.elect (chunks k c s.i))
    (pair : s.tick.channel.paired) (ne : s.tick.channel ≠ .state)
    (other : J.Filled (s.tick.channel.word (!s.tick.back) (prior k c s.i+s.tick.j))
      (s.tick.channel.turn s.i (prior k c s.i+s.tick.j) s.tick.u)) :
    ∃ q, J.atEvent s q := by
  obtain ⟨none,_⟩ := s.waiting hs
  obtain ⟨watch,hu⟩ := body_recognized _ _ _ _ _ ht none (.inl ne)
  have hj := ((body_span (w := s.w) s.lt _ (chunkPairs _ _ _)).every _ ht).2.2.1.1
  obtain ⟨p,l,hp,hl,owner,same⟩ := Schedule.responder leadOK sel.1 s.lt watch pair ne s.tick.u
  refine joins.respond leadOK sel hs hi (by
    rw [Uses,ite_eq_right ne]
    exact ⟨hj.resolve_right (fun h => ne h.1),hu⟩) (fun _ => pair) hp hl owner same other ?_
  intro r mem
  have old := (body_linked _ _ _ _ _ mem (by simp [post])).1 pair
  apply s.beforeIssue (l := l) (e := decide (l=J.lead s.w)) (y := s.tick.channel) (b := !s.tick.back) (p := p) (u := s.tick.u) ht none
  simpa only [post,Bool.not_not] using old

end Journal.Joined
end Lachesis.GatedDelta.Protocol
