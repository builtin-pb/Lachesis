import Kernels.FA4SplitContext.MatrixCloseRecord

/-! # A unique occurrence of each allocator operation, in program order -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Exec Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {s z : State} {r : Record}
  {x i j k m n q pc row col : Nat} {o : Offer} {ins : Offers}
  {e w d : H.E} {y : Ev Location}

namespace Seat
variable {B : Book H t} {b : Access Location Empty .thread}

def Posting (B : Book H t) (n : Nat) (e : H.E) :=
  ∃ i b, H.X.ev e=.own t (t,i) 2 (.acc b) ∧ Move t.2.1.val n b ∧
    Combine.Point B.path i (slot B n)

theorem postings (F : Frame H) (B : Book H t) (tid : t.2.2.val=384)
    (hi : ¬H.X.IsInit e) (hl : H.X.In e (Room.word t.2.1.val)) :
    ∃ n, Posting B n e := by
  obtain ⟨u,i,k,b,hu,ux,uid,ev,mem⟩ := holder F hi hl
  obtain rfl := Combine.same_thread (hu.trans B.launch.symm) ux.symm (uid.trans tid.symm)
  obtain ⟨_,_,eq,raw⟩ := H.own ev
  cases eq
  obtain ⟨rfl,_,n,tag,pt⟩ := operation B ev raw mem
  exact ⟨n,i,b,ev,tag,pt⟩

namespace Posting

theorem info (p : Posting B n e) :
    H.X.fp e = [Room.word t.2.1.val] ∧ H.X.Reads e ∧ H.X.Writes e ∧ H.X.obj e ∧
    ¬H.X.IsInit e ∧ H.X.proxy e = .generic := by
  obtain ⟨i,b,ev,tag,_⟩ := p
  have lone : (Lachesis.ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
      (some 1,.alloc t.2.1.val 1) := inferInstance
  have fp : H.X.fp e = [Room.word t.2.1.val] := by
    simp only [fp_own ev,Ev.fp,tag.single,List.map_cons,List.map_nil,Room.word,lone.byte]
  cases tag <;>
    exact ⟨fp,by rw [Exec.Reads,acc?,ev];rfl,by rw [Writes,acc?,ev];rfl,
      by rw [obj,acc?,ev];rfl,not_init_own ev,proxy_own ev⟩

theorem contains (p : Posting B n e) : H.X.In e (Room.word t.2.1.val) := by simp [In,p.info.1]

theorem once (left : Posting B n e) (right : Posting B n w) : e=w := by
  obtain ⟨i,b,ev,tag,pt⟩ := left
  obtain ⟨j,a,ew,tag',pt'⟩ := right
  obtain rfl := same_point pt pt'
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  obtain ⟨_,_,eq,ne,raw⟩ := Prog.own_name hn ev
  obtain ⟨_,_,eq',nw,raw'⟩ := Prog.own_name hn ew
  cases eq
  cases eq'
  obtain ⟨_,rfl,_⟩ := operation B ev raw (by simp [tag.single])
  obtain ⟨_,rfl,_⟩ := operation B ew raw' (by simp [tag'.single])
  exact inj (ne.trans nw.symm)

theorem limit (p : Posting B n e) : n ≤ 2 := by
  obtain ⟨_,_,_,tag,_⟩ := p
  cases tag <;> decide

theorem before (left : Posting B m e) (right : Posting B n w) (lt : m<n) :
    H.X.Cause e w ∧ e≠w := by
  have pe := left.info.2.2.2.2.2
  have pw := right.info.2.2.2.2.2
  have hi := right.limit
  obtain ⟨i,b,ev,tag,pt⟩ := left
  obtain ⟨j,a,ew,tag',pt'⟩ := right
  have le := B.head.length_le
  rw [List.length_append,List.length_singleton] at le
  have small : i<j := (pt.order pt').mpr (by
    rcases show (m=0 ∧ n=1) ∨ (m=0 ∧ n=2) ∨ (m=1 ∧ n=2) by omega with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [slot] <;> omega)
  have ne : e≠w := by
    rintro rfl
    cases ev.symm.trans ew
    omega
  exact ⟨(BaseCause.of_po_acc (H.po ev ew (.inl small)) ev ew).cause ne pe pw
    (by simp only [address,ev,ew,Ev.fp,tag.single,tag'.single]),ne⟩

end Posting
end Seat
end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Seat.Posting.before
