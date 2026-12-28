import Kernels.FA4SplitContext.W15Passed
import Kernels.FA4SplitContext.W15Own

/-! # Publication to any receiving thread

A full wait covers at least one release by the chosen lane. The lane's
conditional simulation accounts for all its visible writes including
the release and the preceding four-word vector. Program order on either
side of the release/acquire pair then fixes each scalar read.
-/

namespace Lachesis.FA4SplitContext.W15
open Front Flow Exec Prepare
open Dispatch (Location)

variable {c : Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {i j x b n m k s o : Nat} {z : State}
  {e q w : H.E} {v vq : Val}

def publishAt (x : Nat) (empty : Bool) (v : Val) : Ev Location :=
  .acc ⟨Tile.shared x (offset empty) 8,.rmw (.strong (.relaxed,.release) .cta) (.mb 1 0) (some .ret) v⟩

theorem release_mark {empty : Bool} {N : Nat} (P : Combine.Path H t (Tile.working c p f t b j) z N)
    (ev : H.X.ev w = .own t (t,i) 0 (publishAt t.2.1.val empty v))
    (le : i ≤ P.pre.length) :
    Marks P i (Tile.release (if empty then 739 else 733) (Tile.shared t.2.1.val (offset empty) 8)) ∧
    (H.runs t)[i]? = some ⟨[[publishAt t.2.1.val empty v]],[]⟩ := by
  obtain ⟨_,_,eq,h⟩ := H.own ev
  cases eq
  obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨st,hst,he⟩ := Option.bind_eq_some_iff.mp h
  have mem : publishAt t.2.1.val empty v ∈ r.own.flatten :=
    List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hst,List.mem_of_getElem? he⟩
  obtain ⟨y,m,g,hy,shape⟩ := Prepare.mark P hr (by rintro rfl; simp at mem) le
  unfold publishAt at mem
  cases slot hy with
  | quiet h =>
    have len := (h _ _ shape _ mem rfl).1
    change 8 = 1 at len
    contradiction
  | increment eq =>
    subst y
    obtain ⟨_,rfl⟩ := shape
    simp at mem
  | written eq =>
    subst y
    obtain rfl := shape
    simp at mem
  | full eq | empty eq =>
    subst y
    obtain ⟨v',rfl⟩ := shape
    cases empty
    all_goals
      simp [offset] at mem
      first
        | subst v'; exact ⟨g,hr⟩
        | have bad := congrArg List.head? mem.1; cases bad

variable (F : Frame H) (D : Domains H) (G : Setup H)
include F D G

theorem delivered (ht : t.1.val = 1) (live : t.2.1.val < c.tickets c.batch)
    (hj : j < c.tickets c.batch) (answer : Answer H t.2.1.val j) (hs : s < 4)
    (he : H.X.ev e = .own t (t,i) k
      (.acc ⟨Tile.shared t.2.1.val (2384+4*s) 4,.read .weak .ret v⟩))
    (hq : H.X.ev q = .own t (t,n) 1 (.acc ⟨Tile.shared t.2.1.val 2368 8,
      .read (.strong .acquire .cta) (.wait (.parity false)) vq⟩))
    (lt : n < i) : v = .num (value c s) := by
  obtain ⟨d,⟨u,l,r,hu,ux,win,hd⟩,_,edge⟩ := full_wait G ht rfl hq
  obtain ⟨warp,pick⟩ := win rfl
  have lead : Chosen S f u.2.1.val u := ⟨hu,rfl,warp,by rwa [ux]⟩
  have after := CausalPo.ordinary (H.po hq he (.inl lt))
    (by simp [tcgen05,hq]) (by simp [tcgen05,he])
  have link := edge e after
  rw [← ux] at live hd answer he
  obtain ⟨b,⟨hb,lo,hi⟩,_⟩ := Call.request_of_ticket live
  obtain ⟨z,run⟩ := H.issued.1 u
  obtain ⟨P⟩ := segment (Tile.issued_live H hu warp hb lo hi hj) run
  have bound := lead_bound P F D lead hb lo hi hj answer (e:=d) hd
  have mark := (release_mark (empty:=false) P (w:=d) (v:=r) hd bound).1
  obtain ⟨w,m,prior,_,hw⟩ := publication P lead mark (by change 732 < 734; decide) hd hs
  have cause := H.ok.base_cause ((CausalPo.ordinary (H.po hw hd (.inl prior))
    (by simp [tcgen05,hw]) (by simp [tcgen05,hd])).base.trans link)
    (by rw [proxy,hw]) (by rw [proxy,he]) (by rw [address,address,hw,he]; rfl)
  exact receive P D lead hs he hw cause
    (fun _ _ _ _ _ _ ev _ _ => lead_bound P F D lead hb lo hi hj answer ev)

theorem finished (ht : t.1.val = 1) (warp : t.2.2.val/32 = 15)
    (P : Combine.Path H t (Tile.working c p f t b j) z 295)
    (hb : b < c.batch) (lo : c.tickets b ≤ t.2.1.val) (hi : t.2.1.val < c.tickets (b+1))
    (hj : j < c.tickets c.batch) (answer : Answer H t.2.1.val j)
    (vis : ∀ r, (H.runs t)[P.pre.length]? = some r → H.Visible t P.pre.length r) :
    P.post = [] := by
  by_contra post
  obtain ⟨mark,v,e,he,bad⟩ := delayed F D ht warp P hb lo hi hj answer post vis
  have mem : Tile.observe 735 (Tile.shared t.2.1.val 2368 8) false ∈ Tile.working c p f t b j := by
    simp [Tile.working,Tile.send,Tile.back]
  obtain ⟨n,lt,_,r,ord,hr,shape,_⟩ := earlier mark (order ..) mem (by change 736 < 737; decide)
  obtain ⟨_,vq,rfl⟩ := shape
  obtain ⟨q,hq⟩ := H.earlier he (m:=n) (n:=1) (j:=0)
    (z:=.acc ⟨Tile.shared t.2.1.val 2368 8,.read (.strong .acquire .cta) (.wait (.parity false)) vq⟩)
    (.inl lt) (by rw [ownAt,hr]; rfl)
  have live := hi.trans_le (Call.tickets_mono c hb)
  exact bad (delivered F D G ht live hj answer (s:=2) (by decide) he hq lt)

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.finished
