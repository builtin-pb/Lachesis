import Kernels.FA4SplitContext.W15Quota

/-! # The data-word side of the mailbox

Only the elected lane writes. For an active CTA, any write of the
observed component is at PC731, strictly before the release at PC733.
An idle CTA never stores.
-/

namespace Lachesis.FA4SplitContext.W15
open Front Flow Exec Prepare
open Dispatch (Location Record)
variable {c : Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {i j k n m x b s : Nat} {l : Location} {z : State}
  {e q d w : H.E} {a' : Access Location Empty .thread} {v r : Val}

theorem component (hit : l ∈ Tile.shared x 2384 16) :
    ∃ s < 4, l ∈ Tile.shared x (2384+4*s) 4 := by
  obtain ⟨k,lt,rfl⟩ := shared_byte hit
  refine ⟨k/4,by omega,List.mem_map.mpr ⟨k%4,List.mem_range.mpr (by omega),?_⟩⟩
  rw [show 2384+4*(k/4)+k%4=2384+k by omega]

def Reading (H : History c S p f a) (x : Nat) (e : H.E) :=
  ∃ t : S.Thread, ∃ i k s v n q r,
    t.1.val=1 ∧ t.2.1.val=x ∧ s < 4 ∧ n < i ∧
    H.X.ev e = .own t (t,i) k
      (.acc ⟨Tile.shared x (2384+4*s) 4,.read .weak .ret v⟩) ∧
    H.X.ev q = .own t (t,n) 1 (.acc ⟨Tile.shared x 2368 8,
      .read (.strong .acquire .cta) (.wait (.parity false)) r⟩)

variable (F : Frame H) (D : Domains H) (G : Setup H)

include F D
theorem writer_live (pick : Chosen S f t.2.1.val t)
    (ev : H.X.ev w = .own t (t,i) k (.acc a')) (wr : a'.op.writes)
    (hl : l ∈ Tile.shared t.2.1.val 2384 16) (hit : l ∈ a'.fp) :
    t.2.1.val < c.tickets c.batch := by
  by_contra! idle
  obtain ⟨z,run⟩ := H.issued.1 t
  obtain ⟨P⟩ := segment (Tile.issued_idle H pick.1 pick.2.2.1 idle) run
  have exact_ : Exact P := resting F D pick.1 pick.2.2.1 P idle
  obtain ⟨_,_,eq,at_⟩ := H.own ev
  cases eq
  obtain ⟨r,hr,rest⟩ := Option.bind_eq_some_iff.mp at_
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp rest
  have mem : Ev.acc a' ∈ r.own.flatten :=
    List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩
  obtain ⟨_,_,_,hx,shape⟩ := Prepare.mark P hr (by rintro rfl; simp at mem) (exact_.bound ev)
  obtain ⟨_,_,rfl⟩ := shared_byte hl
  exact (quiet_idle hx _ _ shape _ mem wr).2 _ _ hit

include G

theorem packet_word (hx : x < c.grid) (hs : s < 4)
    (hl : l ∈ Tile.shared x (2384+4*s) 4)
    (write : H.X.Writes w) (ni : ¬H.X.IsInit w) (mem : H.X.In w l) :
    H.X.fp w = Tile.shared x (2384+4*s) 4 ∧ H.X.wv w = .num (value c s) := by

  obtain ⟨t,i,k,a',pick,ev,_,_,⟨_,eq⟩,raw⟩ := mail_event D.mail hx (inside hs hl) write ni mem
  have wr : a'.op.writes = true := by rw [eq]; rfl
  obtain rfl : x = t.2.1.val := pick.2.1.symm
  obtain ⟨b,⟨hb,lo,hi⟩,_⟩ := Call.request_of_ticket (writer_live F D pick ev wr (inside hs hl) raw)
  obtain ⟨_,_,_,P,done⟩ := working F D G pick.1 pick.2.2.1 hb lo hi
  have ok : Exact P := done
  obtain rfl := (within P pick ev wr hs hl raw (ok.bound ev)).2
  exact ⟨shared_fp ev,by rw [wv,acc?,ev]; rfl⟩

theorem to_reader (hx : x < c.grid) (hl : l ∈ Tile.shared x 2384 16)
    (write : H.X.Writes w) (ni : ¬H.X.IsInit w) (mem : H.X.In w l)
    (read : Reading H x e) : H.X.Cause w e := by
  obtain ⟨t,i,k,a',pick,ev,_,_,⟨_,eq⟩,raw⟩ := mail_event D.mail hx hl write ni mem
  have wr : a'.op.writes = true := by rw [eq]; rfl
  obtain rfl : x = t.2.1.val := pick.2.1.symm
  obtain ⟨b,⟨hb,lo,hi⟩,_⟩ := Call.request_of_ticket (writer_live F D pick ev wr hl raw)
  obtain ⟨_,_,_,P,done⟩ := working F D G pick.1 pick.2.2.1 hb lo hi
  have ok : Exact P := done
  obtain ⟨piece,hs,hit⟩ := component hl
  have mark := (within P pick ev wr hs hit raw (ok.bound ev)).1

  obtain ⟨u,j,m,s,v,n,q,y,hu,ux,_,lt,he,hq⟩ := read
  obtain ⟨d,⟨h,g,v',hw,wx,win,hd⟩,_,edge⟩ := full_wait G hu ux hq
  have same := pick.unique (show Chosen S f t.2.1.val h from ⟨hw,wx,win rfl⟩)
  subst h
  have last_ := (release_mark P (empty:=false) (v:=v') hd (ok.bound hd)).1
  have prior := (positions mark last_ (order ..)).mpr (by change 732 < 734; decide)
  have after := CausalPo.ordinary (H.po hq he (.inl lt))
    (by simp [tcgen05,hq]) (by simp [tcgen05,he])
  have link := edge e after
  obtain rfl := (within P pick ev wr hs hit raw (ok.bound ev)).2
  have path := (CausalPo.ordinary (H.po ev hd (.inl prior))
    (by simp [tcgen05,ev]) (by simp [tcgen05,hd])).base.trans link
  exact H.ok.base_cause path (by rw [proxy,ev]) (by rw [proxy,he])
    (by rw [address,address,ev,he]; rfl)

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.to_reader
