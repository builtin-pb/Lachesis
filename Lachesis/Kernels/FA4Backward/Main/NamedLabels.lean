import Kernels.FA4Backward.Main.NamedCTA
import Kernels.FA4Backward.Ring.Plan

/-! # The protocol labels on each CTA barrier

The warp meeting has two stages. Arrival and wait follow as stages
two and three. These facts hold for the prefix ending at either.
The reuse proof uses the final-visit rule already proved for barrier
five, the only one with arrivals that do not wait. -/

namespace Lachesis.Backward.Main.Named
open Front Setup Exec Script

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {H : History S}
  {pos : S.Thread → Nat → Nat} {b : BarId} {c i j p m n : Nat}
  {a x q : H.E} {l : Word} {P : Ring.Plan Word H.E}

theorem Arr.bounds (h : Arr D H pos l m p a) : p < (Word.mode l m).slots := by
  obtain ⟨c,b,rfl⟩ := h.words
  obtain ⟨t,_,_,_,_,_,⟨_,low,high⟩,rfl,_⟩ := h
  change tid t - lo b < size b
  omega

theorem Arr.unique (h : Arr D H pos l m p a) (h' : Arr D H pos l m p x) : a = x := by
  obtain ⟨c,b,rfl⟩ := h.words
  obtain ⟨t,i,w,u,ht,hc,st,hp,vi,mi,ha⟩ := h
  obtain ⟨t',j,w',u',ht',hc',st',hp',vj,mj,hb⟩ := h'
  obtain rfl : t = t' := Setup.thread_ext (ht.launch.trans ht'.launch.symm) (hc.trans hc'.symm)
    (by have := st.low; have := st'.low; omega)
  obtain rfl : i = j := by
    rcases Nat.lt_trichotomy i j with lt|eq|gt
    · have := vi.lt lt; omega
    · exact eq
    have := vj.lt gt; omega
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  have one {e y} (he : H.X.ev e = .own t (t,pos t i) 2 y) :
      name e = .own t (pos t i) 2 0 := by
    obtain ⟨n,j,eq,hname,ho⟩ := Prog.own_name hn he
    have ni : n = pos t i := congrArg Prod.snd eq.symm
    subst n
    obtain ⟨pc,m,v,hr⟩ := vi.raw
    cases j with
    | zero => exact hname
    | succ j => cases w <;> simp [ownAt,hr,counted,barEvs,syncEvs] at ho
  exact inj ((one ha).trans (one hb).symm)

theorem Arr.seat (h : Arr D H pos l m p a) (h' : Arr D H pos l j n a)
    (emb : ∀ ⦃t⦄, Active D t →
      (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t)) :
    m = j ∧ p = n := by
  obtain ⟨c,b,rfl⟩ := h.words
  obtain ⟨t,i,_,_,ht,_,_,hp,_,hm,ha⟩ := h
  obtain ⟨t',i',_,_,_,_,_,hr,_,hj,hb⟩ := h'
  have eq := ha.symm.trans hb
  simp only [Event.own.injEq,Prod.mk.injEq] at eq
  obtain ⟨rfl,⟨_,eq⟩,_⟩ := eq
  obtain rfl : i = i' := (emb ht).mono.injective eq
  exact ⟨hm.symm.trans hj,hp.symm.trans hr⟩

theorem Arr.update (h : Arr D H pos l m p a) :
    Ring.Arrival H.X a ((Word.mode l m).upd p) := by
  obtain ⟨c,b,rfl⟩ := h.words
  obtain ⟨_,_,_,u,_,_,_,_,_,_,he⟩ := h
  exact ⟨.thread,.cta,.release,none,u,by rw [acc?,he]; rfl,trivial⟩

theorem Wait.test (h : Wait D H pos (.bar c b) m q)
    (mode : P.mode (.bar c b) = Word.namedMode b)
    (arr : P.arr (.bar c b) = Arr D H pos (.bar c b)) :
    P.Check H.X (.bar c b) m q := by
  obtain ⟨t,i,u,v,ht,hc,st,vi,hm,stage,hq⟩ := h
  obtain ⟨a,ha⟩ := H.earlier hq (.inr ⟨rfl,by decide⟩) stage
  have rv : H.X.rv a = u := by simp [Exec.rv,acc?,ha,arrive,Op.mapR,Op.rv?]
  refine .inr ⟨by rw [mode]; rfl,phase D t b i,tid t - lo b,a,hm.symm,?_,?_,?_⟩
  · rw [arr]
    exact ⟨t,i,true,u,ht,hc,st,rfl,vi,rfl,ha⟩
  · have po := CausalPo.ordinary (H.po ha hq (.inr ⟨rfl,by decide⟩))
      (by simp [tcgen05,ha,arrive]) (by simp [tcgen05,hq,waitFor])
    exact H.ok.base_cause po.base (proxy_own ha (by simp [arrive]))
      (proxy_own hq (by simp [waitFor])) (by rw [address_own ha,address_own hq]; rfl)
  rw [rv]
  exact ⟨_,_,_,_,_,_,hq⟩

theorem Arr.reuse (h : Arr D H pos l (m+1) p a)
    (emb : ∀ ⦃t⦄, Active D t →
      (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (ok : H.Sound) : ∃ q, Wait D H pos l (m+1) q ∧ H.X.Before q a := by
  obtain ⟨c,b,rfl⟩ := h.words
  obtain ⟨t,i,w,u,ht,hc,st,_,vi,hm,ha⟩ := h
  obtain ⟨j,lt,⟨w',tag⟩,hj⟩ := previous hm
  have pe : H.Present t (pos t i) := ⟨_,_,_,ha⟩
  have before := (emb ht).mono lt
  have vj : Visit D H pos t b j w' := by
    obtain ⟨pc,hp⟩ := tag.2
    obtain ⟨r,n,hr,sh,reply⟩ := (emb ht).prior pe before hp
    exact ⟨tag,pc,n,r,hr,sh.1,reply _ rfl⟩
  cases w' with
  | false =>
    obtain rfl := tag.1 rfl
    exact ((Handle.census D ok).last t ht.launch _ _ w before vj.seen vi.seen pe).elim
  | true =>
    obtain ⟨u',v',arr,wait⟩ := vj.stages ht
    rw [hc] at arr wait
    obtain ⟨q,hq⟩ := H.earlier ha (.inl before) wait
    refine ⟨q,⟨t,j,u',v',ht,hc,st,vj,congrArg (·+1) hj,arr,hq⟩,?_⟩
    exact .single (.inl (.inl ⟨.inl (by simp [blocks,acc?,hq,waitFor,Op.mapR,Op.blocks]),
      H.po hq ha (.inl before),.inl (by simp [acq,acc?,hq,waitFor,Op.mapR,Op.acq])⟩))

end Lachesis.Backward.Main.Named
#print axioms Lachesis.Backward.Main.Named.Arr.reuse
#print axioms Lachesis.Backward.Main.Named.Wait.test
