import Kernels.SparseAttention.NamedClock
import Kernels.SparseAttention.SoftPositions

/-! # Counting the three kinds of meetings in a softmax trace

A Tensor Memory transfer has one extra issue stage at the front.
A vote, election or wait has at most one stage after its meeting.
Only a named barrier can have an arrival and passage in stages 2 and 3. -/

namespace Lachesis.SparseAttention.Named
open Front Warp

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
  {m pc i a x y : Nat} {b : Bar} {xs : List Tree.Item} {pos : Nat → Nat}
  {P : Tree.Item → Prop} {next : Told → Pick → Tree}

theorem barAt (p : Tree.Positions (H.runs t) xs pos)
    (site : Soft.Site xs i m (Tree.bar t pc b .done)) :
    ∃ u, (H.runs t)[pos i]? = some (record t m pc b u) := by
  obtain ⟨w,iw,h,_⟩ := site
  have eq : w.recd = Tree.meetRecord t m pc b.id.val false (ArgOk b.id.val w.told.ins)
      (barEvs (.bar t.1 b.id) (b.count,none) 0 b.size 1 true (w.told.own 2) (w.told.own 3))
      true w.told := h.effect
  have good := h.good.1
  rw [eq] at good
  exact ⟨w.told,(p.hit iw).trans (congrArg some (eq.trans (Tree.meetRecord_ok good).2.2.2))⟩

theorem Clock.pass {tail : Told → Pick → List (List (Ev Loc))} {ord : Bool}
    {ok : Offers → Bool} {check : Told → Pick → Prop}
    (clock : Clock H t m x y) (p : Tree.Positions (H.runs t) xs pos)
    (site : Soft.Site xs i m
      (.ask (Tree.meeting t pc a ord ok tail (fun _ _ => true) check) next) P)
    (short : ∀ u v, (tail u v).length ≤ 1) :
    Clock H t (m+1) x y := by
  obtain ⟨w,iw,h,_⟩ := site
  have eq : w.recd = Tree.meetRecord t m pc a ord (ok w.told.ins)
      (tail w.told w.pick) true w.told := h.effect
  have good := h.good.1
  rw [eq] at good
  have bell : Bell H t m (pos i) w.recd :=
    ⟨p.hit iw,⟨pc,a⟩,w.told.ins,0,0,by rw [eq]; exact Tree.meetRecord_offer ..⟩
  refine bell.same clock ?_
  intro b u v mark
  have len := (List.getElem?_eq_some_iff.mp mark.2).1
  rw [eq,(Tree.meetRecord_ok good).2.2.2] at len
  change 3 < (Tree.met t m pc a ord w.told ++ tail w.told w.pick).length at len
  rw [List.length_append,show (Tree.met t m pc a ord w.told).length = 2 by rfl] at len
  have := short w.told w.pick
  omega

theorem Clock.transfer {op : AsyncOp} {accesses : Told → List (Access Loc Nat .unit)}
    {check : Told → Pick → Prop}
    (clock : Clock H t m x y) (p : Tree.Positions (H.runs t) xs pos)
    (site : Soft.Site xs i m (.ask (Tree.transfer t pc a op accesses check) next) P) :
    Clock H t (m+1) x y := by
  obtain ⟨w,iw,h,_⟩ := site
  have eq : w.recd =
      ⟨[.issue op] :: (Tree.meetRecord t m pc a false (ArgOk a w.told.ins) [] true w.told).own,
        [accesses w.told]⟩ := h.effect
  have bell : Bell H t m (pos i) w.recd :=
    ⟨p.hit iw,⟨pc,a⟩,w.told.ins,1,0,by rw [eq]; exact Tree.meetRecord_offer ..⟩
  refine bell.same clock ?_
  intro b u v mark
  have len := (List.getElem?_eq_some_iff.mp mark.2).1
  rw [eq] at len
  unfold Tree.meetRecord at len
  split at len <;> simp [Tree.met] at len

end Lachesis.SparseAttention.Named
#print axioms Lachesis.SparseAttention.Named.Clock.transfer
