import Kernels.FA4SplitContext.StartPhase
import Kernels.FA4SplitContext.CombineReached

/-! # Two arrival ranks for each setup site
The ordinal of a warp meeting can differ across warps. A program counter
gives one common rank for a CTA barrier even with warp zero's elections. -/
namespace Lachesis.FA4SplitContext.Tile.Start
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {i j k l m n w pc : Nat} {r : Record} {x : Entry Location} {z : State}
  {P : SetupPath H t z}


def Reached (H : History c S p f a) (t : S.Thread) (n : Nat) :=
  ∀ {j x}, (startup c f t (t.2.2.val/32))[j]? = some x → x.meets = 1 →
    let m := meetings ((startup c f t (t.2.2.val/32)).take j)
    (2*W15.key x.pc ≤ n → W15.Joined H t m) ∧
    (2*W15.key x.pc+1 ≤ n → ∀ pc, x = barrier (S.prog.env t) pc →
      (pc = 161 ∨ pc = 177) → Combine.Arrived H t m (if pc=161 then 0 else 1))

theorem Reached.lower (h : Reached H t n) (lo : k ≤ n) : Reached H t k :=
  fun {_ _} hx one => ⟨fun small => (h hx one).1 (small.trans lo),
    fun small => (h hx one).2 (small.trans lo)⟩

private theorem arrived (s : Site t x) (one : x.meets = 1)
    (shape : x.shape m r) (reply : x.reply r) :
    ∃ v, (r.own[0]?).bind (·[1]?) = some
      (.acc ⟨[(S.prog.env t).meet full m],.rmw .weak .rendezvousArrive none v⟩) := by
  cases s with
  | sync =>
    obtain ⟨s,u,_,eq,rfl⟩ := exchange_done shape reply
    exact ⟨u.own 0,by rw [← eq]; rfl⟩
  | cta =>
    obtain ⟨s,u,_,eq,rfl⟩ := barrier_done shape reply
    exact ⟨u.own 0,by rw [← eq]; rfl⟩
  | _ => contradiction

theorem extended (hx : (startup c f t w)[j]? = some x) :
    (startup c f t w ++ [cutoff])[j]? = some x := by
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]

theorem seen (ht : t.1.val=1) (P : SetupPath H t z)
    (hx : (startup c f t (t.2.2.val/32))[j]? = some x) (one : x.meets = 1)
    (small : j < P.done.length) (post : ∀ k, H.Posted t (P.along.pos j) k) :
    let m := meetings ((startup c f t (t.2.2.val/32)).take j)
    W15.Joined H t m ∧ ∀ pc, x = barrier (S.prog.env t) pc →
      (pc = 161 ∨ pc = 177) → Combine.Arrived H t m (if pc=161 then 0 else 1) := by
  obtain ⟨r,hr,late,shape,reply⟩ := Combine.ran P small (extended hx)
  rw [List.take_append_of_le_length (List.getElem?_eq_some_iff.mp hx).1.le] at shape
  refine ⟨?_,?_⟩
  · obtain ⟨v,hv⟩ := arrived (site (List.mem_of_getElem? (extended hx))) one shape reply
    obtain ⟨e,ev⟩ := post 0 (j:=1) (x:=.acc ⟨[(S.prog.env t).meet full
      (meetings ((startup c f t (t.2.2.val/32)).take j))],.rmw .weak .rendezvousArrive none v⟩)
        (by rw [ownAt,hr]; exact hv)
    exact ⟨_,_,_,_,_,ev⟩
  intro pc eq here
  subst x
  obtain ⟨s,u,hs,hm,rfl⟩ := barrier_done shape reply
  exact ⟨_,pc,u,hr.trans (congrArg some (record H ht s u hs hm)),post 2,
    phase (P:=P) ht late.le here ⟨_,extended hx,.inl ⟨small,rfl⟩⟩⟩

theorem completed (ht : t.1.val=1) (P : SetupPath H t z)
    (done : P.done = startup c f t (t.2.2.val/32))
    (posted : ∀ j < P.pre.length, ∀ k, H.Posted t j k) : Reached H t n := by
  intro j x hx one
  have small : j < P.done.length := by rw [done]; exact (List.getElem?_eq_some_iff.mp hx).1
  have prior := (Combine.ran P small (extended hx)).choose_spec.2.1
  have ok := seen ht P hx one small (posted _ prior)
  exact ⟨fun _ => ok.1,fun _ => ok.2⟩

theorem at_wait (ht : t.1.val=1)
    (pt : Combine.Point P i j) (hx : (startup c f t (t.2.2.val/32))[j]? = some x)
    (posted : ∀ h < i, ∀ k, H.Posted t h k)
    (warp : W15.Joined H t (meetings ((startup c f t (t.2.2.val/32)).take j)))
    (lim : n ≤ 2*W15.key x.pc+1)
    (cta : 2*W15.key x.pc+1 ≤ n → ∀ pc, x = barrier (S.prog.env t) pc →
      (pc = 161 ∨ pc = 177) → Combine.Arrived H t
        (meetings ((startup c f t (t.2.2.val/32)).take j)) (if pc=161 then 0 else 1)) :
    Reached H t n := by
  intro k y hy one
  rcases lt_trichotomy k j with lt|rfl|gt
  · have before := pt.through le_rfl
    have prior := seen ht P hy one (lt.trans_le before.1) (posted _ (before.2 _ lt))
    exact ⟨fun _ => prior.1,fun _ => prior.2⟩
  · cases Option.some.inj (hx.symm.trans hy)
    exact ⟨fun _ => warp,cta⟩
  have lt := (W15.tags_lt (startup_order ..) (extended hx) (extended hy)).mp gt
  exact ⟨fun _ => by omega,fun _ => by omega⟩

end Lachesis.FA4SplitContext.Tile.Start
#print axioms Lachesis.FA4SplitContext.Tile.Start.at_wait
