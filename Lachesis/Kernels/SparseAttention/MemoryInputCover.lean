import Kernels.SparseAttention.MemoryDeposits
import Kernels.SparseAttention.MemorySource

/-! # Exhaustion of accesses below the score exchange -/

namespace Lachesis.SparseAttention.Memory
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {r p I i j u g c z n s m b : Nat} {e : H.E} {R : Rec}
    {S : Cursor} {tick : Option MbOp} {op : AsyncOp}

namespace Input

theorem classify (O : Order H) (he : (k.prog d).Executes H.runs H.X)
    (a : Actual H e t n R S tick) (hit : H.X.In e (sm c z)) (hz : z < 204800) :
    (∃ b, Use H c z e b) ∨ Consumed H.runs t S tick R := by
  rcases a.site with ⟨hw,el,w,p,I,v,matrix⟩|⟨lowW,highW,el,w,p,I,v,j,hj,act,g,hg,i,hi,ev⟩|
      ⟨hw,hl,_,w,p,I,v,j,hj,g,hg,rfl,ev⟩|lane
  · have iss : Issuer t := ⟨hw,el⟩
    left
    cases matrix with
    | @commit _ _ _ _ _ o phase _ ev =>
      obtain ⟨ht,_,_,_,rfl⟩ := ev
      obtain ⟨_,_,tag,_⟩ := O.clock.tag (a.here (.arrive o phase 0) ht.symm)
      have lowB : 229376 ≤ o := by
        have := tag.word.1
        simp only [MbOp.offset] at this
        omega
      obtain ⟨_,_,mem⟩ := a.occurs.member a.recd hit (a.occurs.issued rfl)
      obtain ⟨st,hs,b,hb,hfp,_⟩ := mem.piece
      obtain rfl := List.mem_singleton.mp hs
      obtain rfl := List.mem_singleton.mp hb
      exact (no_bar lowB (by omega) hfp).elim
    | load hi ev => exact ⟨_,.query (query he a hit hz iss v hi ev)⟩
    | copy hi ev => exact ⟨_,.sample (cp a hit iss v hi ev)⟩
    | @rotary _ j i hj hi ev =>
      have eq : block 229536 (I+j+1) i = scorePos (I+j) i := (ite_eq_left hi).symm
      rw [eq] at a
      exact ⟨_,.sample (qk a hit iss v hj (by omega) (.inr ⟨rfl,hi⟩) ev)⟩
    | @main _ j u i hj hu hi ev =>
      have eq : block (229488+16*((I+j)%3)+8*u) ((I+j)/3+1) i =
          scorePos (I+j) (2+8*u+i) := by
        rw [scorePos,ite_eq_right (by omega),show (2+8*u+i-2)/8=u by omega,
          show (2+8*u+i-2)%8=i by omega]
      rw [eq] at a
      exact ⟨_,.sample (qk a hit iss v hj (by omega) (.inl rfl) ev)⟩
    | product hj hu hi ev => exact ⟨_,.sample (pv a hit hz iss v hj hu hi ev)⟩
  · exact .inl ⟨_,.gather (gather he a hit hz ⟨lowW,highW,el⟩ v hj act hg hi ev)⟩
  · exact .inl ⟨_,.rope (rope he a hit hw hl v hj hg ev)⟩
  · exact .inr lane

end Input

theorem Order.payload (O : Order H) (he : (k.prog d).Executes H.runs H.X)
    (hz : z < 204800) (hi : ¬ H.X.IsInit e) (hm : H.X.IsMemOp e) (hit : H.X.In e (sm c z)) :
    Payload H c e := by
  obtain ⟨t,n,R,S,tick,a⟩ := actualShared O.clock
    (fun safe => by have := safe _ _ rfl;omega) hm hit hi
  rcases Input.classify O he a hit hz with ⟨_,use⟩|⟨hw,_,w,p,I,v,site⟩
  · exact use.payload
  cases site.byte (row_lt H.setup v (H.setup.cta t)) a.occurs a.recd hit with
  | prob _ _ word =>
    obtain ⟨_,_,ew⟩ := word.event
    exact .write word.cta ew
  | chunk _ _ cta _ ev _ =>
    obtain ⟨_,ew⟩ := ev
    exact .write cta ew
  | send _ _ _ cta _ ev _ =>
    obtain ⟨_,_,head,read⟩ := ev
    exact .read cta head read

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Order.payload
