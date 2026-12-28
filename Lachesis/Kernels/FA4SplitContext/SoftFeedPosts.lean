import Kernels.FA4SplitContext.SoftFeedNumbers
import Kernels.FA4SplitContext.SoftPosts

/-! # Labelling the softmax events of all three words

The natural number used here counts key tiles, starting at zero.
The wait for tile j observes generation j+1 of the score word. -/
namespace Lachesis.FA4SplitContext.Soft.Feed
open Front Flow Prepare Tile Link
open Dispatch (Location Record)
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c}
  {j i k u d n m o : Nat} {tx : Int} {v : Val} {e : H.E} {r : Record}

def Heard (H : History c S p f a) (t : S.Thread) (j : Nat) (e : H.E) :=
  ∃ i v, sequence H t 1 (event t 96) i = j ∧ Stage H t i 1 (event t 96) (listen (j+1) v) e

def Post (H : History c S p f a) (t : S.Thread) (off j : Nat) (e : H.E) :=
  ∃ i v, sequence H t 0 (event t off) i = j ∧ Stage H t i 0 (event t off) (update v) e

private theorem increment {pc : Nat}
    (shape : (Tile.release pc (event t o)).shape m r)
    (at_ : r.own[0]? = some [.acc ⟨event t o,
      .rmw (.strong (.relaxed,.release) .cta) (.mb n tx) (some .ret) v⟩]) :
    n=1 ∧ tx=0 := by
  obtain ⟨w,rfl⟩ := shape
  cases at_
  exact ⟨rfl,rfl⟩

theorem label (C : Certified H) (ht : t.1.val=1) (hw : t.2.2.val<256)
    (small : o ≤ 136) (post : Stage H t i 0 (shared t.2.1.val o 8)
      (.rmw (.strong (.relaxed,.release) .cta) (.mb n tx) (some .ret) v) e) :
    n=1 ∧ tx=0 ∧ ∃ j,
      (o=flag t.2.2.val 112 ∧ Post H t 112 j e) ∨
      (o=flag t.2.2.val 128 ∧ lead f t=(S.prog.env t).lane ∧ Post H t 128 j e) := by
  rcases lt_or_ge t.2.1.val (c.tickets c.batch) with live|idle
  · obtain ⟨B,owner⟩ := live_block H live
    have pos := (extent B H.contract).1
    obtain ⟨_,P,ok⟩ := C.active ht hw B owner
    obtain ⟨d,x,r,pt,hx,hr,hs,raw⟩ := post.at_record ok
    obtain ⟨j,hj,⟨no,_⟩|⟨_,⟨rfl,rfl⟩|⟨rfl,rfl,won⟩⟩⟩ :=
      position pos hx hs (.signal _ _ _ _ _ small raw)
    · cases no
    · rw [lower_signal hj] at hx
      cases Option.some.inj hx
      obtain ⟨rfl,rfl⟩ := increment hs raw
      exact ⟨rfl,rfl,j,.inl ⟨rfl,i,v,(low hw pos).number hj pt,post⟩⟩
    rw [upper_signal hj won] at hx
    cases Option.some.inj hx
    obtain ⟨rfl,rfl⟩ := increment hs raw
    exact ⟨rfl,rfl,j,.inr ⟨rfl,won,i,v,(high hw pos won).number hj pt,post⟩⟩
  obtain ⟨_,P,ok⟩ := C.idle ht hw idle
  obtain ⟨_,_,_,_,hx,_,hs,raw⟩ := post.at_record ok
  exact (standby_clear _ (List.mem_of_getElem? hx) hs (.signal _ _ _ _ _ small raw)).elim

theorem lower_post (hw : t.2.2.val<256) (hj : j < size B)
    (sent : Signal H t B j 112 11) : ∃ e, Post H t 112 j e := by
  obtain ⟨_,_,P,i,e,v,pt,st⟩ := sent
  exact ⟨e,i,v,(low hw (extent B H.contract).1).number hj pt,st⟩

theorem upper_post (hw : t.2.2.val<256) (hj : j < size B)
    (won : lead f t=(S.prog.env t).lane)
    (sent : Signal H t B j 128 17) : ∃ e, Post H t 128 j e := by
  obtain ⟨_,_,P,i,e,v,pt,st⟩ := sent
  exact ⟨e,i,v,(high hw (extent B H.contract).1 won).number hj pt,st⟩

theorem Post.unique {w : H.E} (x : Post H t o j e) (y : Post H t o j w) : e=w := by
  obtain ⟨_,_,nx,sx⟩ := x
  obtain ⟨_,_,ny,sy⟩ := y
  exact sx.unique sy (indexed_update _) (indexed_update _) (nx.trans ny.symm)

theorem Heard.unique {w : H.E} (x : Heard H t j e) (y : Heard H t j w) : e=w := by
  obtain ⟨_,_,nx,sx⟩ := x
  obtain ⟨_,_,ny,sy⟩ := y
  exact sx.unique sy rfl rfl (nx.trans ny.symm)

end Lachesis.FA4SplitContext.Soft.Feed
#print axioms Lachesis.FA4SplitContext.Soft.Feed.label
