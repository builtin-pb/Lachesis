import Proofs.FA4.Output.Correction.Carry
import Proofs.FA4.Output.Correction.Load
import Proofs.FA4.Output.PV.Lane

/-!
# O between successive PV reductions

The correction lane reads the same factor as the softmax row used.
A skipped warp carries the old product unchanged. An executing warp
replaces each word with its lane of a packed multiplication, including
for a unit factor if some other lane requested correction.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front Lachesis.Flow Lachesis.FA4.Matrix
open Lachesis.Float (f32)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {c i j k dst a row col w n : Nat} {b : Block ℓ c} {s s' : Row}
  {t u : Thread ℓ} {x : ThreadTape d runs t} {y : ThreadTape d runs u}
  {addr : Src Reg} {O : Nat → Nat}

theorem Invariant.rescale (h : Invariant b f G x s) (hz : b.z+1 < keys ℓ)
    (h' : Invariant (b.next hz) f G x s') (H : History d f G)
    (hf : (f32.ex false s'.factor).fin = true) (hu : val f32 s'.factor ≤ 1)
    (hc : col < 128) (hw : AccWord f G b true 7 (t.2.val%128) col w) :
    (s'.factor = 0x3f800000 ∧ s'.O col = w) ∨
      (Softmax.single .mul).gives [w,s'.factor] (s'.O col) := by
  obtain ⟨_,_,-,soft⟩ := h'.softmax
  have ha := soft.center.width
  have fact := h'.factor
  rw [Factor,dite_eq_right (show (b.next hz).z ≠ 0 from Nat.succ_ne_zero _)] at fact
  obtain ⟨u,i,dst,addr,hr,hct,hi,hpos,hl,hs⟩ := fact
  obtain ⟨y,_,page⟩ := H.book.pages u
  have he : u.2.val = 256+t.2.val%128 := hr.2
  have ht : Matrix.Correction c u := ⟨(congrArg Fin.val hct.symm).trans h.lane.cta,by omega⟩
  have hrw : u.2.val%128 = t.2.val%128 := by omega
  have hpos' : f.pos u i = b.afterKey ((Rescale.layout b.g).start) := by
    rw [hpos]
    simp [Stats.Cell.point,Stats.Cell.request,Stats.Request.pc,Block.next,Block.afterKey,
      Rescale.layout,hz.ne,h.lane.group]
  have hl' : d.body[(Rescale.layout b.g).start]? = some (none,.ld .weak (.sp .shared) 4 [dst] addr) := by
    rw [hpos.symm.trans hpos'] at hl
    exact hl
  have check := Rescale.checked H.book.input.decode b.hg
  have endAt : f.reached u (b.afterKey ((Rescale.layout b.g).target+1)) := by
    obtain ⟨j,hj,hend⟩ := H.reached (H.matrix.labels.prior (ht.releaseO b).role)
    refine ⟨j,hj,?_⟩
    rw [hend,Block.releaseO,ite_eq_right hz.ne]
    congr 1
    simp [Rescale.Layout.target,Rescale.Layout.width,Rescale.Layout.offset,Rescale.layout,
      Stats.Request.pc,Lane.pc]
    omega
  have choice := Rescale.path (site:=b.lane) (outer:=b.tile+1) (inner:=b.z+1)
    H.book.input.run check (page.exit (H.exits u)).1 (fun hk => Softmax.location page hk)
    (by rintro _ (rfl|rfl) _ <;> rfl) hi hpos' endAt hl' (hs page) ha hf hu
  have hn : (b.next hz).phase = b.phase + 1 := by simp [Block.phase,Block.next,Nat.add_assoc]
  refine Timeline.Incoming.corrected (b:=b) (b':=b.next hz) h'.accumulator (H.facts c)
    H.valid hn rfl (Nat.mod_lt _ (by decide : 0 < 128)) hc hw check hl' (hs page) ha choice ?_ ?_ ?_
  · intro v q r k m
    obtain rfl : v = u := Prod.ext (Fin.ext (m.cta.trans ht.cta.symm))
      (Fin.ext (by rw [m.owner,he]; rfl))
    exact ⟨m.valid.2.2.2.1,m.point.reached⟩
  · rintro j k v hj hk rfl hp hg
    exact H.output_load ht hrw (.inl ⟨rfl,hz⟩) hj hk hw hp hg
  rintro j k n r hj hk rfl recorded pos
  have hv : Lane.valid ⟨.rescaleSt,b.g,j⟩ (keys ℓ) u.2 b.z := ⟨b.hz,b.hg,ht.group,hj,hz⟩
  obtain ⟨hm,eq,hn,hst⟩ := History.output_layout (b := b) ht rfl hv
  obtain ⟨q,e,z,ub,ev,te,iss⟩ := H.lane_write hm hst (by rwa [hn] : k < _) recorded pos
  rw [eq,ht.cta,hrw,Nat.add_assoc] at ev ub
  have writes : G.Writes e := by simp [Exec.Writes,Exec.acc?,ev,Op.writes]
  exact ⟨q,e,z,ub,ev,te,ht.cta,hrw,hv,hm,te.1,⟨te.edge.2,iss⟩,(H.matrix.handoffs c).writes_none te writes,
    by simp [Lane.col,Lane.n,baseCol]; omega⟩

#print axioms Invariant.rescale
end Lachesis.FA4.Out
