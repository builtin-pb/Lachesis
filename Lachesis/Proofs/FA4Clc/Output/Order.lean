import Proofs.FA4Clc.Output.Proxy
import Proofs.Kit.ByLocation

/-!
# Output coverage and conflicting accesses

Each byte determines a correction lane and a vector component.
Writes from that lane are in thread order. A copy reads only after
publication and before reuse. Either store on the two branches can
serve as the earlier writer.
-/

namespace Lachesis.FA4Clc.Proof.Output

open Front Flow
open FA4 (Point Profile Thread shared)
open FA4.Staging (word oBase vectorBase)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ}
  {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t t' : Thread ℓ} {g g' r r' i i' k k' u : Nat} {z z' : Bool} {e j x : E} {l : Loc}

private theorem word_inj {c b : Nat} (h : word c b k = word c b k') : k = k' := by
  have hh := congrArg List.head? h
  change some (FA4.shared c (b+k*4+0)) = some (FA4.shared c (b+k'*4+0)) at hh
  simp [FA4.shared] at hh
  omega

variable (H : Context w f tape G)
include H

private theorem Write.slot {name : E → Name (Thread ℓ) Loc}
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
    (h : Write w f G t i g r k z e) :
    ∃ n, n < (runs t).length ∧ f.pos t n = tail w i (vectorPC g r z) ∧ name e = .own t n 0 k := by
  obtain ⟨n,v,lt,pos,ev⟩ := h.record
  obtain ⟨_,m,eq,tag,own⟩ := Prog.own_name hn ev
  cases eq
  have atN := List.getElem?_eq_getElem lt
  have look := (vector_line H.code (vector_mem h.half h.vector z)).1
  have pc : ((tape t).st n).pc = vectorPC g r z :=
    (H.run.matrix.pc h.home lt).symm.trans (congrArg Point.pc pos)
  rw [← pc] at look
  obtain ⟨_,_,es,shape,len,component⟩ := H.vector_record atN look
  rw [ownAt,atN,Option.bind_some,shape] at own
  change es[m]? = _ at own
  have small : m < 4 := len ▸ (List.getElem?_eq_some_iff.mp own).1
  obtain ⟨_,hit⟩ := component m small
  rw [own] at hit
  obtain ⟨same,_⟩ := Access.mk.inj (Ev.acc.inj (Option.some.inj hit))
  refine ⟨n,lt,pos,?_⟩
  rw [word_inj same]
  exact tag

theorem Write.before (h : Write w f G t i g r k z e) (h' : Write w f G t i' g r k z' x)
    (lt : tail w i (vectorPC g r z) < tail w i' (vectorPC g r z')) (hne : e ≠ x) :
    G.Cause e x := by
  have hp := h.point.po H.run.events.upTo h'.point lt
  obtain ⟨_,_,he⟩ := h.ev
  obtain ⟨_,_,hx⟩ := h'.ev
  have hb := Exec.path_plain hp (.inl (by simp [Exec.tcgen05,he])) (by simp [Exec.tcgen05,hx])
  exact hb.reach.cause hne (by simp [Exec.proxy,he]) (by simp [Exec.proxy,hx])

theorem Write.same (h : Write w f G t i g r k z e) (h' : Write w f G t i' g r k z' x)
    (eq : tail w i (vectorPC g r z) = tail w i' (vectorPC g r z')) : e = x := by
  obtain ⟨name,inj,_,hn,-⟩ := H.run.events
  obtain ⟨a,ha,pa,ea⟩ := h.slot H hn
  obtain ⟨b,hb,pb,eb⟩ := h'.slot H hn
  obtain rfl := f.inj ha hb (pa.trans (eq.trans pb.symm))
  exact inj (ea.trans eb.symm)

theorem Write.order (h : Write w f G t i g r k z e) (h' : Write w f G t' i' g' r' k' z' x)
    (hl : G.In e l) (hl' : G.In x l) (hne : e ≠ x) : G.Cause e x ∨ G.Cause x e := by
  obtain ⟨hc,n,hlo,hhi,hlo',hhi'⟩ := h.range.meet h'.range hl hl'
  obtain rfl : g = g' := by unfold oBase at *; omega
  obtain ⟨m,hm,he⟩ := h.byte hl
  obtain ⟨m',hm',hx⟩ := h'.byte hl'
  have hbyte := he.symm.trans hx
  simp only [FA4.shared,Loc.byte.injEq] at hbyte
  obtain ⟨ht,rfl,rfl⟩ := vectorBase.unique h.lane h'.lane h.component h'.component hm hm' hbyte.2.2
  obtain rfl : t = t' := Prod.ext (Fin.ext hc) (Fin.ext ht)
  rcases Point.trichotomy (tail w i (vectorPC g r z)) (tail w i' (vectorPC g r z')) with lt|eq|lt
  · exact .inl (h.before H h' lt hne)
  · exact (hne (h.same H h' eq)).elim
  · exact .inr (h'.before H h lt hne.symm)

theorem Write.order_drain (h : Write w f G t i g r k z e) (h' : Drain w f G t' i' g' u j x)
    (hl : G.In e l) (hl' : G.In x l) (hne : e ≠ x) : G.Cause e x ∨ G.Cause x e := by
  obtain ⟨_,_,hlo,hhi,hlo',hhi'⟩ := h.range.meet h'.inside hl hl'
  obtain rfl : g = g' := by unfold oBase at *; omega
  rcases le_or_gt i i' with hi | hi
  · exact .inl (h.before_drain H h' hi hne)
  · exact .inr (h'.before_write H h hi hne.symm)

theorem Drain.writer (h : Drain w f G t i g u j e)
    (home : t'.1 = w.home) (lane : t'.2.val/128 = 2)
    (hr : r < 16) (hk : k < 4) : ∃ z x, Write w f G t' i g r k z x := by
  have link := h.publish H home lane le_rfl
  obtain ⟨_,_,atFence,_⟩ := H.correction_fence home lane h.tile h.half link.sent
  obtain ⟨z,n,lt,pos⟩ := H.vector_visit home lane h.tile h.half hr atFence.reached
  have pc : ((tape t').st n).pc = vectorPC g r z :=
    (H.run.matrix.pc home lt).symm.trans (congrArg Point.pc pos)
  have look := (vector_line H.code (vector_mem h.half hr z)).1
  rw [← pc] at look
  have hit := List.getElem?_eq_getElem lt
  obtain ⟨_,_,es,shape,_,component⟩ := H.vector_record hit look
  obtain ⟨v,hv⟩ := component k hk
  obtain ⟨x,hx⟩ := H.run.events.own_of (k := 0) (j := k)
    (x := .acc ⟨word t'.1 (vectorBase t'.2 g r) k,.write .weak v⟩) hit (by rw [shape]; exact hv)
  exact ⟨z,x,home,h.tile,lane,h.half,hr,hk,n,v,lt,pos,hx⟩

theorem Drain.cover (h : Drain w f G t i g u j e) (hl : G.In e l) :
    ∃ x, Touch w f G x ∧ G.Writes x ∧ G.In x l ∧ x ≠ e ∧ G.Cause x e := by
  obtain ⟨n,hlo,hhi,rfl⟩ := h.inside _ hl
  obtain ⟨s,r,k,m,hs,hr,hk,hm,he⟩ := vectorBase.cover hlo hhi
  obtain ⟨t',hc,ht⟩ := H.run.lane s (by omega)
  subst s
  obtain ⟨_,x,hx⟩ := h.writer H hc hs hr hk
  have hne : x ≠ e := by rintro rfl; exact h.read hx.access.1
  refine ⟨x,.write hx,hx.access.1,?_,hne,hx.before_drain H h le_rfl hne⟩
  obtain ⟨_,_,hy⟩ := hx.ev
  simp only [Exec.In,Exec.fp,hy,Ev.fp,word,List.mem_map,List.mem_range]
  exact ⟨m,hm,by rw [he,hc,h.home]⟩

end Lachesis.FA4Clc.Proof.Output
