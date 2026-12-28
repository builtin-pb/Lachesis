import Kernels.FA4SplitContext.CorrReads
import Kernels.FA4SplitContext.CorrEffect

/-! # A scalar store before the barrier, a paired read after it -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Exec Tile
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c} {A : Nat → Nat → Factors}
  {F : Nat → Final} {z : Nat → Packed} {x y : Entry Location}
  {i j u d v : Nat}

def Did (H : History c S p f a) (t : S.Thread) (i : Nat) (x : Entry Location) :=
  ∃ m r, (H.runs t)[i]? = some r ∧ x.shape m r ∧ x.reply r

theorem Did.barrier (h : Did H t i (marker t u)) :
    ∃ (s : State) (v : Told), s.pc = done u+3 ∧
      (H.runs t)[i]? = some ⟨syncEvs (S.prog.env t) s full 1 false v ++
        barEvs ((S.prog.env t).bar 1) (128,none) 0 128 1 true (v.own 2) (v.own 3),[]⟩ := by
  obtain ⟨_,_,hr,shape,reply⟩ := h
  obtain ⟨s,v,hs,_,rfl⟩ := named_done shape reply
  exact ⟨s,v,hs,hr⟩

theorem ordered_pair (P : Along 0 (B.trace p f t A F z) (H.runs t))
    (hx : x ∈ B.ending p f t F z) (hy : y ∈ B.ending p f t F z) (lt : x.pc < y.pc) :
    ∃ i j, i<j ∧ Did H t i x ∧ Did H t j y := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hx
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hy
  have act {k : Nat} {a} (hk : (B.ending p f t F z)[k]? = some a) :
      Did H t (P.pos ((B.earlyActions p f t A).length+k)) a := by
    have here : (B.trace p f t A F z)[(B.earlyActions p f t A).length+k]? = some a := by
      rw [Block.separate,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,hk]
    obtain ⟨r,hr,shape,reply⟩ := P.visit here
    exact ⟨_,r,hr,shape,reply⟩
  exact ⟨_,_,P.strict (Nat.add_lt_add_left ((pc_lt (B.ending_order t F z) hi hj).mpr lt) _),
    act hi,act hj⟩

theorem before_sync (pres : H.Present t) (P : Along 0 (B.trace p f t A F z) (H.runs t))
    (hu : u<2) (hj : j<16) (hd : d<2) (hi : i<4) :
    ∃ q b w x, q<b ∧ Did H t b (marker t u) ∧
      H.X.ev w = .own t (t,q) 0 (.acc ⟨atCell t u j d i,.write .weak x⟩) ∧
      (F u).vector ((F u).accum j (4*d+i)) x ∧ x<2^32 := by
  have site : B.Site p.ℓ t F z (pieceAt t u j d (F u)) := .pad hu hj hd
  obtain ⟨q,b,lt,⟨_,_,hr,shape,_⟩,bar⟩ :=
    ordered_pair P site.mem (Block.marker_mem hu) (before_marker hu hj hd)
  obtain ⟨x,prod,small,store⟩ := piece_word shape hj hd hi
  have raw : ownAt H.runs t q 0 i = some (.acc ⟨atCell t u j d i,.write .weak x⟩) := by
    rw [ownAt,hr,Option.bind_some]
    exact store
  obtain ⟨w,ev⟩ := pres raw
  exact ⟨q,b,w,x,lt,bar,ev,prod,small⟩

theorem after_sync (pres : H.Present t) (P : Along 0 (B.trace p f t A F z) (H.runs t))
    (hu : u<2) (hj : j<8) (hv : v<4) (hd : d<2) (valid : B.has t.2.2.val u j) :
    ∃ b q r, b<q ∧ Did H t b (marker t u) ∧ H.X.ev r = .own t (t,q) 0
      (.acc ⟨shared t.2.1.val (pull t.2.2.val u j v+8*d) 8,
        .read .weak .ret (.num (Block.payload (z u) j v d))⟩) := by
  obtain ⟨b,q,lt,bar,_,_,hr,_,reply⟩ :=
    ordered_pair P (Block.marker_mem hu) (Block.read_mem hu hj hv valid) (after_marker (j:=j) hu hv)
  have raw : ownAt H.runs t q 0 d = some (.acc ⟨shared t.2.1.val (pull t.2.2.val u j v+8*d) 8,
      .read .weak .ret (.num (Block.payload (z u) j v d))⟩) := by
    cases reply
    rw [ownAt,hr,Option.bind_some]
    rcases show d=0 ∨ d=1 by omega with rfl|rfl <;> rfl
  obtain ⟨r,ev⟩ := pres raw
  exact ⟨b,q,r,lt,bar,ev⟩

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.after_sync
