import Kernels.SpeculativeTree.ChunkFetchSource
import Kernels.SpeculativeTree.ChunkFetchPlan
import Kernels.SpeculativeTree.ChunkLocalAccess

/-! # Values delivered by the ordinary shared loads

Every earlier phase is already classified. A later or concurrent store
to a different address is irrelevant. For a reused address we exclude
a later store by causality and a stale store by coherence. The model
may source different bytes from several equal broadcasts. -/
namespace Lachesis.SpeculativeTree.Fine
open Front Exec
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
    {H : History S programs n calls} {P : Plans H} {t u : S.Thread}
    {e z : H.E} {i j k s v : Nat} {a : Val} {d : Cell} {fp : List Location}

/-- Identical broadcasts can supply different bytes. -/
private theorem agreed (h : H.X.Reads e)
    (all : ∀ w l, H.X.rf w l e → H.X.fp w = H.X.fp e ∧ H.X.wv w = .num v)
    (bits8 : ∀ l ∈ H.X.fp e, (H.X.space l).bits = 8)
    (fit : v < 2^(8 * (H.X.fp e).length)) : H.X.rv e = .num v := by
  rcases H.ok.wf.rv_wf e h with ⟨_,w,l,rf,eq⟩|⟨⟨m,hm,lt⟩,parts⟩
  · exact eq.trans (all _ _ rf).2
  rw [hm]
  rw [width_sum bits8] at lt
  refine congrArg _ (num_eq_of_parts lt fit (fun i hi => ?_))
  obtain ⟨w,rf⟩ := H.ok.wf.rf_total _ _ h (List.getElem_mem hi)
  obtain ⟨same,word⟩ := all _ _ rf
  have at_ : (H.X.fp e)[i]? = some (H.X.fp e)[i] := List.getElem?_eq_getElem hi
  have h8 := bits8 _ (List.getElem_mem hi)
  have slice := (parts _ _ rf).2 i i (bits v (8*i) 8) at_
    (by rw [same]; exact at_) (by rw [word,h8,Val.part])
  rw [hm,h8,Val.part,Option.some.injEq] at slice
  exact slice

theorem Before.writer (ok : Before P t (H.barIndex t i)) (ht : t.1.val%3 = 2)
    (fresh : Fresh (calls (t.1.val/3)) t.2.1.val (P.atThread t ht).d.y s (H.barIndex t i) d v)
    (wr : H.X.Writes z) (nz : ¬H.X.IsInit z) (overlap : ∃ l ∈ d.fp t, H.X.In z l)
    (early : ∃ u : S.Thread, ∃ j k a, u.1 = t.1 ∧ H.X.ev z = .own u (u,j) k (.acc a) ∧
      H.barIndex u j < H.barIndex t i) :
    ∃ u : S.Thread, ∃ j k v', u.1 = t.1 ∧ u.2.1.val = t.2.1.val ∧
      H.X.ev z = .own u (u,j) k (.acc ⟨d.fp t,.write .weak v'⟩) ∧ ¬H.barAt u j ∧
      (H.barIndex u j < s ∨ v' = v) := by
  obtain ⟨l,hl,hz⟩ := overlap
  obtain ⟨nm,o,rfl⟩ := Cell.part hl
  obtain ⟨u,j,k,a,hk,hu,hin⟩ := H.local_access nz (.inr wr) hz
  obtain ⟨u',j',k',a',_,ev,lt⟩ := early
  rw [hu] at ev
  obtain ⟨rfl,eq,rfl,eq'⟩ := Event.own.inj ev
  obtain rfl := (Prod.mk.inj eq).2
  have grid : u.1.val%3 = 2 := by rw [hk,ht]
  have loc : Chunk.LocalByte a := ⟨_,_,_,_,hin⟩
  have hw : a.op.writes := by simpa [Exec.Writes,acc?,hu,Warp.writes_mapR] using wr
  obtain ⟨nb,d',op,rfl,hout⟩ :=
    P.put grid (ok grid (Fin.ext hk) hu lt (.inr ⟨_,rfl,hw,loc⟩)) hu wr loc
  obtain ⟨k0,hb⟩ := Cell.block hin hl
  obtain rfl := Cell.unique hout.valid fresh.put.valid hin hl
  rw [Cell.eq (t:=u) (u:=t) k0 hb] at hu
  have plain {x y p d op} (h : Out x u y p d op) (ne : d ≠ .word 2048) :
      ∃ v, op = .write .weak v ∧ Put x u.2.1.val y p d v := by
    cases h with
    | minimum => exact (ne rfl).elim
    | plain h _ => exact ⟨_,rfl,h⟩
  obtain ⟨v',rfl,h⟩ := plain hout fresh.plain
  rw [P.uniform grid ht k0 hb,hk,hb] at h
  refine ⟨u,j,k,v',k0,hb,hu,nb,?_⟩
  exact (fresh.last h lt).lt_or_eq.imp_right (fun eq => Put.unique (eq ▸ h) fresh.put rfl)

theorem Before.reply (ok : Before P t (H.barIndex t i)) (ht : t.1.val%3=2)
    (ev : H.X.ev e = .own t (t,i) 0 (.acc ⟨fp,.read .weak .ret a⟩))
    (expect : Fetch (calls (t.1.val/3)) t (P.atThread t ht).d.y (H.barIndex t i) fp v)
    (later : ∀ w l, H.X.Writes w → ¬H.X.IsInit w → l ∈ fp → H.X.In w l →
      (∃ u : S.Thread, ∃ j k a, u.1 = t.1 ∧ H.X.ev w = .own u (u,j) k (.acc a) ∧
        H.barIndex u j < H.barIndex t i) ∨ H.X.Cause e w) : a = .num v := by
  obtain ⟨s,d,rfl,fresh⟩ := expect.plan ((H.thread_lt t).2.2 ht).2
  obtain ⟨z,u,j,hk,hc,hw,hp,nb⟩ := ok.produced ht ev fresh.put fresh.earlier
  have rd : H.X.Reads e := by rw [Reads,acc?,ev]; rfl
  have wr : H.X.Writes z := by rw [Exec.Writes,acc?,hw]; rfl
  have ne : z ≠ e := fun eq => by rw [eq,ev] at hw; cases hw
  have cause := H.bar_cause hw ev hk hc (hp.trans_lt fresh.earlier) nb (ad:=by rw [Exec.address,Exec.address,hw,ev];rfl)
  have val : H.X.rv e = a := by rw [rv,acc?,ev]; rfl
  rw [←val]
  apply agreed rd
  · intro w l rf
    obtain ⟨ww,_,hit,read⟩ := H.ok.wf.rf_wf _ _ _ rf
    rw [In,Cell.mapped ev] at read
    have atZ : H.X.In z l := by rw [In,Cell.mapped hw]; exact read
    have non : ¬H.X.IsInit w :=
      fun ini => H.ok.no_read_init rf ini wr atZ (not_init_own hw) ne cause
    have prev := (later w l ww non read hit).resolve_right (H.ok.not_cause_rf rf)
    obtain ⟨r,m,k',v',kr,cr,hr,no,ord⟩ := ok.writer ht fresh ww non ⟨l,read,hit⟩ prev
    suffices v' = v by rw [Cell.mapped hr,Cell.mapped ev,wv,acc?,hr,this]; exact ⟨rfl,rfl⟩
    apply ord.resolve_left
    intro earlier
    have before := H.bar_cause hr hw (kr.trans hk.symm) (cr.trans hc.symm)
      (earlier.trans_eq hp.symm) no (ad:=by rw [Exec.address,Exec.address,hr,hw];rfl)
    have diff : w ≠ z := by
      intro eq
      rw [eq,hw] at hr
      obtain ⟨_,tag,_⟩ := Event.own.inj hr
      have bind := congrArg (fun p : S.Thread × Nat => H.barIndex p.1 p.2) tag
      exact earlier.ne (bind.symm.trans hp)
    exact H.ok.no_read_overwritten rf wr atZ diff.symm ne cause
      (H.ok.co_of_cause ww wr ⟨l,hit,atZ⟩ diff before)
  · rw [Cell.mapped ev]
    exact fun _ => Cell.bits H
  · rw [Cell.mapped ev]
    exact Put.fits (H.inputs t.1) (P.atThread t ht).fit.word fresh.put

end Lachesis.SpeculativeTree.Fine
#print axioms Lachesis.SpeculativeTree.Fine.Before.reply
