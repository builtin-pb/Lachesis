import Kernels.FA4SplitContext.W15Mailbox

/-! # No conflicting accesses at the four-word handoff -/

namespace Lachesis.FA4SplitContext.W15
open Front Flow Prepare Exec
open Dispatch (Location)

variable {c : Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {x : Nat} {e w d : H.E} {l : Location}

def Readers (H : History c S p f a) :=
  ∀ x < c.grid, ∀ l ∈ Tile.shared x 2384 16,
    ∀ e, H.X.Reads e → ¬H.X.IsInit e → H.X.In e l → Reading H x e

variable (F : Frame H) (D : Domains H) (G : Setup H)
include F D G

theorem write_only (hx : x < c.grid) (hl : l ∈ Tile.shared x 2384 16)
    (ww : H.X.Writes w) (ni : ¬H.X.IsInit w) (hit : H.X.In w l) : H.X.WriteOnly w := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ev,_⟩ := D.mail x hx l hl w ww ni hit
  simp [WriteOnly,Writes,Exec.Reads,acc?,ev,Op.writes,Op.reads]

theorem no_mail_race (R : Readers H) (hx : x < c.grid)
    (hl : l ∈ Tile.shared x 2384 16) : ¬ H.X.RaceAt l := by
  rintro ⟨w,e,wr,mem,nw,ne,hw,he,_,_,no,_,diff⟩
  rcases mem with read|write
  · exact no (to_reader F D G hx hl wr nw hw (R x hx l hl e read ne he))
  obtain ⟨s,hs,hit⟩ := component hl
  obtain ⟨fp,val⟩ := packet_word F D G hx hs hit wr nw hw
  obtain ⟨fp',val'⟩ := packet_word F D G hx hs hit write ne he

  exact diff ⟨write_only F D G hx hl wr nw hw,write_only F D G hx hl write ne he,
    fp.trans fp'.symm,val.trans val'.symm,by rw [val]⟩

theorem Reading.value (h : Reading H x e) :
    ∃ s < 4, H.X.fp e = Tile.shared x (2384+4*s) 4 ∧
      H.X.rv e = .num (W15.value c s) := by
  obtain ⟨t,i,k,s,v,n,q,r,ht,rfl,hs,lt,ev,hq⟩ := h
  obtain ⟨d,⟨w,j,y,hw,wx,win,hd⟩,_⟩ := full_wait G ht rfl hq
  have active : t.2.1.val < c.tickets c.batch := by
    rw [← wx] at hd ⊢
    exact sender_live F D hw (win rfl).1 (empty:=false) (v:=y) hd
  exact ⟨s,hs,shared_fp ev,(show H.X.rv e = v by rw [rv,acc?,ev]; rfl).trans
    (message F D G ht active hs ev hq lt)⟩

theorem Reading.safe (h : Reading H x e) : ∀ a ∈ H.X.acc? e, a.2.defined := by
  obtain ⟨_,_,_,eq⟩ := h.value F D G
  obtain ⟨_,_,_,_,v,_,_,_,_,_,_,_,ev,_⟩ := h
  have v' := (show H.X.rv e = v by rw [rv,acc?,ev]; rfl).symm.trans eq
  rw [v'] at ev
  simp only [acc?,ev,Option.mem_def,Option.some.injEq]
  rintro _ rfl; rfl

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.no_mail_race
#print axioms Lachesis.FA4SplitContext.W15.Reading.safe
