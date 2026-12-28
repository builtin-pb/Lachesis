import Kernels.FA4SplitContext.W15Track
import Kernels.FA4SplitContext.CombineRun

/-! # A lane's reached meetings, after exit and before a blocked action -/

namespace Lachesis.FA4SplitContext.W15
open Front Flow Prepare
open Dispatch (Location Record)

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j k b m n pc stop : Nat} {live : Bool}
  {xs : List (Entry Location)} {z : State} {x y : Entry Location} {r : Record}
  {P : Combine.Path H t xs z n}

theorem Exact.checked (good : Exact P) : Combine.Checked P xs.length := by
  intro r hr vis
  have nil := good (by
    intro r' hr'
    cases Option.some.inj (hr'.symm.trans hr)
    exact vis)
  simp [P.steps_eq,nil] at hr

theorem Exact.complete (good : Exact P) (exit : ∃ q k e, H.X.ev e = .own t q k .exit) :
    H.Present t ∧ Nonempty (Along 0 xs (H.runs t)) := by
  obtain ⟨_,_,_,ev⟩ := exit
  obtain ⟨vis,end_⟩ := H.exit_last ev
  exact ⟨vis,good.checked.complete vis (end_ (good.checked.issued vis).2.1.issues)⟩

theorem joined_exchange {v : Nat → Nat}
    (shape : (exchange (S.prog.env t) pc v).shape m r)
    (reply : (exchange (S.prog.env t) pc v).reply r)
    (vis : H.Visible t i r) : Joined H t m := by
  obtain ⟨s,u,_,rfl,rfl⟩ := exchange_done shape reply
  obtain ⟨a,ev⟩ := vis (k:=0) (j:=1)
    (x:=.acc ⟨[(S.prog.env t).meet full s.meets],.rmw .weak .rendezvousArrive none (u.own 0)⟩) rfl
  exact ⟨_,_,_,_,_,ev⟩

def Through (H : History c S p f a) (t : S.Thread) (n : Nat) :=
  ∀ m, 6 ≤ m → m < n → Joined H t m

theorem Through.lower (high : Through H t n) (le : m ≤ n) :
    Through H t m := fun _ lo hi => high _ lo (hi.trans_le le)

def Released (H : History c S p f a) (t : S.Thread) :=
  Fin.ofNat 32 (f.ℓ.leader t.2.1.val 15 full) = (S.prog.env t).lane →
    ∃ e, Arrived H t.2.1.val false e

namespace Track
variable (A : Track H t live stop xs)
include A

omit A in
def Seen (H : History c S p f a) (t : S.Thread) (xs : List (Entry Location)) (j : Nat) : Prop :=
  ∀ ⦃k⦄, k < j → ∀ ⦃x⦄, xs[k]? = some x →
    ∃ i r, x.shape (meetings (xs.take k)) r ∧ x.reply r ∧ H.Visible t i r

omit A in
theorem complete_seen (good : Exact P) (exit : ∃ q k e, H.X.ev e = .own t q k .exit) :
    Seen H t xs xs.length := by
  obtain ⟨pres,⟨A⟩⟩ := good.complete exit
  intro k _ x hx
  obtain ⟨r,hr,shape,ok⟩ := A.visit hx
  rw [Nat.zero_add] at shape
  exact ⟨_,_,shape,ok,History.Present.visible H pres hr⟩

omit A in
theorem before_seen (g : Combine.Point P i j)
    (prior : ∀ k < i, ∀ {r}, (H.runs t)[k]? = some r → H.Visible t k r) :
    Seen H t xs j := by
  intro k lt x hx
  obtain ⟨before,r,hr,shape,ok⟩ := g.prior lt hx
  exact ⟨_,_,shape,ok,prior _ before hr⟩

theorem reaches (seen : Seen H t xs j) (lt : ∀ m, 6 ≤ m → m < stop → m < n →
    ∀ k pc v, xs[k]? = some (exchange (S.prog.env t) pc v) →
      meetings (xs.take k) = m → pc ≤ 728 → k < j)
    (le : n ≤ stop) : Through H t n := by
  intro m lo hi
  obtain ⟨k,pc,v,h,eq,small⟩ := A.encounter lo (hi.trans_le le)
  obtain ⟨_,_,shape,ok,vis⟩ := seen (lt m lo (hi.trans_le le) hi k _ _ h eq small) h
  rw [← eq]
  exact joined_exchange shape ok vis

theorem before_sync (seen : Seen H t xs j) {v}
    (hx : xs[j]? = some (exchange (S.prog.env t) pc v)) :
    Through H t (meetings (xs.take j)) ∧ meetings (xs.take j) < stop := by
  have pos := (List.getElem?_eq_some_iff.mp hx).1
  have bound : meetings (xs.take j) < stop := by
    have next := before_meet hx pos
    rw [List.take_length,A.size] at next
    exact next
  refine ⟨A.reaches seen ?_ bound.le,bound⟩
  intro m _ _ hi k p w h eq small
  rcases lt_trichotomy k j with lt|rfl|gt
  · exact lt
  · exact (hi.ne eq.symm).elim
  have less := before_meet hx gt
  omega

theorem after_sync (seen : Seen H t xs j) (hx : xs[j]? = some x)
    (later : 734 ≤ key x.pc) : Through H t stop := by
  refine A.reaches seen ?_ le_rfl
  intro m _ _ _ k p w h eq small
  apply (tags_lt A.order h hx).mpr
  change key p < _
  unfold key at later ⊢
  split <;> omega

theorem release_full (seen : Seen H t xs j) (ht : t.1.val = 1) (warp : t.2.2.val/32 = 15)
    (yes : live = true)
    (sent : ∀ k, xs[k]? = some (Tile.release 733 (Tile.shared t.2.1.val 2368 8)) → k < j) :
    Released H t := by
  intro pick
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp (A.send yes pick)
  obtain ⟨_,r,⟨v,rfl⟩,_,vis⟩ := seen (sent _ hk) hk
  obtain ⟨_,he⟩ := vis (k:=0) (j:=0) (x:=publishAt t.2.1.val false v) rfl
  exact ⟨_,t,_,_,ht,rfl,fun _ => ⟨warp,pick⟩,he⟩

theorem returned (seen : Seen H t xs j) (yes : live = true)
    (sent : ∀ k, xs[k]? = some (Tile.release 739 (Tile.shared t.2.1.val 2376 8)) → k < j) :
    ∃ e, Return H t e := by
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp (A.ret yes)
  obtain ⟨_,r,⟨v,rfl⟩,_,vis⟩ := seen (sent _ hk) hk
  obtain ⟨_,he⟩ := vis (k:=0) (j:=0) (x:=publishAt t.2.1.val true v) rfl
  exact ⟨_,_,_,he⟩

end Track
end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.Track.before_sync
