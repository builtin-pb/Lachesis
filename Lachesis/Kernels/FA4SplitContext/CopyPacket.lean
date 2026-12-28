import Kernels.FA4SplitContext.CopyVisit
import Kernels.FA4SplitContext.W15Results

/-! # The four words consumed by warp 14 -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Prepare
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
    {H : History c S p f a} {x m i b n h j pc : Nat} {e : Env Reg Location}
    {k fk : KLaunch} {winner : Fin 32}

def Received (x : Nat) (es : List (Entry Location)) : Prop :=
  ∀ (j : Nat) (y : Entry Location), es[j]? = some y → y.pc = 1304 →
    ∃ i < j, es[i]? = some (observe 1303 (shared x 2368 8) false)

theorem packet (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    {K : W15.Table} (ht : t.1.val = 1) (live : t.2.1.val < c.tickets c.batch)
    (accept : K.accepts = Received t.2.1.val) :
    W15.Role H t K m (read4 1304 (shared t.2.1.val 2384 4) (shared t.2.1.val 2388 4)
      (shared t.2.1.val 2392 4) (shared t.2.1.val 2396 4) 0 0 c.batch 0) := by
  refine .pinned rfl ?_ ?_
  · rintro _ ⟨_,_,_,_,rfl⟩; simp
  rintro xs z fuel P ok hx _ hr ⟨_,_,_,_,rfl⟩ vis
  rw [accept] at ok
  obtain ⟨j,lt,prior⟩ := ok P.done.length _ hx rfl
  rw [P.script_eq,List.getElem?_append_left lt] at prior
  obtain ⟨_,seen,before,⟨_,_,rfl⟩,_⟩ := action P prior
  obtain ⟨e0,h0⟩ := vis (k:=0) (j:=0) rfl
  obtain ⟨e1,h1⟩ := vis (k:=0) (j:=1) rfl
  obtain ⟨e2,h2⟩ := vis (k:=0) (j:=2) rfl
  obtain ⟨e3,h3⟩ := vis (k:=0) (j:=3) rfl
  have visible := H.visible_before h0 before seen
  obtain ⟨q,eq⟩ := visible (k:=1) (j:=0) rfl
  rw [W15.message F D G ht live (s:=0) (by decide) h0 eq before,
    W15.message F D G ht live (s:=1) (by decide) h1 eq before,
    W15.message F D G ht live (s:=2) (by decide) h2 eq before,
    W15.message F D G ht live (s:=3) (by decide) h3 eq before]
  rfl

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.packet
