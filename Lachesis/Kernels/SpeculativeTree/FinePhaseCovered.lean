import Kernels.SpeculativeTree.FinePhaseAtCut
import Kernels.SpeculativeTree.FinePhaseReply
import Kernels.SpeculativeTree.FinePhaseObjection

/-! # A fully represented disagreement can only be a meeting -/

namespace Lachesis.SpeculativeTree.Fine
open Front Exec
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t : S.Thread} {P : Plans H}
  {i k j : Nat} {ls : List (List Location)} {u : Told}
  {a : Access Location Empty .thread}

theorem noWriteVec (h : ((readVec ls .weak u).own[k]?).bind (·[j]?) = some (.acc a)) :
    ¬a.op.writes := by
  obtain ⟨st,hs,ha⟩ := Option.bind_eq_some_iff.mp h
  cases List.mem_singleton.mp (List.mem_of_getElem? hs)
  obtain ⟨⟨_,_⟩,_,e⟩ := List.mem_map.mp (List.mem_of_getElem? ha)
  cases e
  exact Bool.false_ne_true

theorem Plans.checked (P : Plans H) (G : Transfers H) (ht : t.1.val%3 = 2)
    (ok : Before P t (H.barIndex t (P.atThread t ht).lane.cut))
    (seen : Chunk.Covered H t (P.atThread t ht).lane.cut)
    (short : (P.atThread t ht).lane.cut < (H.runs t).length) :
    P.objection t ht := by
  let Q := P.atThread t ht
  have hr := List.getElem?_eq_getElem short
  rcases Q.first hr with ⟨l,o,a,h⟩|⟨fp,v,h⟩
  · exact P.conflict ht hr h
  have sup : Dispatch.Supplied (S:=S) t.1 ((H.runs t)[Q.lane.cut]'short) := by
    intro j p o m a hp _ eq
    obtain ⟨_,h⟩ := seen (k:=0) (j:=0)
      (x:=.acc ⟨paramBytes (S:=S) t.1 p o m,.read .weak .ret a⟩)
      (by rw [ownAt,hr,eq]; rfl)
    exact H.param_load hp h
  obtain ⟨ls,u,w,eq,_,mem,ne⟩ := Q.replies ht hr h sup
  have actual := hr.trans (congrArg some eq)
  have nw (e : H.E) (wr : H.X.Writes e) (k : Nat) (a) :
      H.X.ev e ≠ .own t (t,Q.lane.cut) k (.acc a) := by
    intro he
    obtain ⟨m,l,id,h⟩ := H.own he
    obtain rfl : m = Q.lane.cut := (Prod.mk.inj id.symm).2
    rw [ownAt,actual,Option.bind_some] at h
    exact noWriteVec h (by simpa [Exec.Writes,acc?,he,Warp.writes_mapR] using wr)
  exfalso
  apply ne
  rw [eq,readVec,readVec]
  congr 2
  apply List.map_congr_left
  rintro ⟨l,j⟩ hj
  have haveJ := List.mk_mem_zipIdx_iff_getElem?.mp hj
  obtain ⟨ev,hev⟩ := seen (k:=0) (j:=j)
    (x:=.acc ⟨l,.read .weak .ret (u.own j)⟩) (by
      rw [ownAt,actual]
      simp only [Option.bind_some,readVec,List.getElem?_cons_zero,List.getElem?_map]
      obtain ⟨lt,el⟩ := List.getElem?_eq_some_iff.mp haveJ
      simp [lt,el])
  have ha : Ev.acc ⟨l,.read .weak .ret (w.own j)⟩ ∈ (readVec ls .weak w).own.flatten := by
    simp only [readVec,List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_map]
    exact ⟨⟨l,j⟩,hj,rfl⟩
  obtain ⟨_,_,a,eq,ans⟩ := Q.inputs ht mem le_rfl ha ⟨rfl,Bool.false_ne_true,.inr ⟨_,rfl⟩⟩
  have val : w.own j = .num a := (Op.read.inj eq).2.2
  rw [val] at ha
  have ret := ans.reply G ok ht hev (Q.not_bar ht) nw rfl mem ha
  simp only [ret,val]

end Lachesis.SpeculativeTree.Fine
