import Proofs.Snapshot.Fp8Gemm.Inputs.Box
import Proofs.Snapshot.Fp8Gemm.Inputs.Rows
import Proofs.Snapshot.Shared.Project.Landed

/-! # Recovering copy and zero-fill events from a particular credit -/
namespace Lachesis.Gemm.Inputs
open Front Project Flow Scheduler Reader Traffic Prologue Iterations

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {l : Fin 32}
  {x y : Actor} {n i k : Nat}

  {h : Host ℓ program a b c} {v : View h runs G} {win : Nat → Nat → Fin 32}
  {p : Fin 2} {s : Fin 8} {m : Nat} {e f q : E} {d : Input}

variable {w : Key}

local notation "B" => ledger v u win
variable {D : Box} {o : Nat} {g : E}

def operands (v : View h runs G) (t : Thread ℓ) (k : Nat) (cs : List (Src Nat)) :=
  ∃ g dst src mb cm, program.body[((v.run t).st k).pc]? =
    some (g,.cpBulk .cluster (.sp .global) dst src (.tile [cs]) (some mb) cm true)

theorem contents (pay : (B).Post (.full D.pair,D.slot) n (.copy D.input D.side) e) :
    ∃ (t : Thread ℓ) (k : Nat) (cs : List (Src Nat)) (out : StepOut Loc), ∃ unit,
      operands v t k cs ∧ (runs t)[k]? = some out ∧ out.unit[which D.pair D.input D.side]? = some unit ∧
      v.name e = .unit t k (which D.pair D.input D.side) 2 ∧
      Flight G v.name t k (which D.pair D.input D.side) .bulkMb unit ∧
      Delivery ((ℓ.prog program).env t) ((v.run t).st k) cs (base (mate D.rank) D.start)
        8192 (D.input.tensor ℓ a b) [] unit (location ℓ u (.full D.pair,D.slot)) (D.atByte ℓ u) := by
  cases pay.2 with
  | @copy t k _ _ _ _ w src hit pos =>
    have other := hit
    obtain ⟨_,part,_,now⟩ := hit
    obtain ⟨_,_,_,cs,_,_,line⟩ := part.source (ℓ.clusters.rank t.1) D.input
    have pc : ((v.run t).st k).pc = part.copy (ℓ.clusters.rank t.1) D.input := now.pc
    rw [← pc] at line
    obtain ⟨d,m,q',unit,atK,_,sent,atPeer,_,_,_,actual,flight,box⟩ := w.delivery pos line
    obtain rfl := other.index atK
    obtain rfl := separate src.sends sent other atK
    have rank : ℓ.clusters.rank t.1 = D.rank.val := src.atRank
    rw [rank] at atPeer box
    rw [show D.rank = source D.pair D.input D.side from rfl,(sends D.pair D.input D.side).2,D.member] at atPeer
    unfold Input.payload at box
    rw [← Option.some.inj atPeer,stage,region_eq h (v:=t.1) src.cluster D.receiver.isLt,
      region_eq h (v:=t.1) src.cluster (show D.receiver.val/2*2 < 4 by omega)] at box
    have eq : D.receiver.val/2 = D.pair.val := rfl
    have live := v.index.record (e:=e) (t:=t) (i:=k) (by rw [pos]; rfl)
    have row := List.getElem?_eq_getElem live
    refine ⟨t,k,cs,_,unit,⟨_,_,_,_,_,line⟩,row,actual row,pos,flight,?_⟩
    rw [eq] at box
    simp only [location,offset,Nat.zero_add,rank]
    exact box

/-- Coordinates are those issued by this transfer. Determining
their values in terms of the assigned tile is a separate property. -/
def Origin (v : View h runs G) (D : Box) (u : Fin ℓ.nctas) (o : Nat) (y : E) : Prop :=
  ∃ (t : Thread ℓ) (k : Nat) (cs : List (Src Nat)),
    operands v t k cs ∧ (v.name y).record = some (t,k) ∧
    FromTile G ((ℓ.prog program).env t) (D.input.tensor ℓ a b)
      (cs.map fun c => toInt 32 (((v.run t).st k).num ((ℓ.prog program).env t) c))
      (base (mate D.rank) D.start) o (D.atByte ℓ u o) y

structure Fill (v : View h runs G) (u : Fin ℓ.nctas) (win : Nat → Nat → Fin 32)
    (D : Box) (n o : Nat) (y : E) : Prop where
  inside : o < 8192
  marked : ∃ e, (ledger v u win).Post (.full D.pair,D.slot) n (.copy D.input D.side) e ∧
    Payload v.name e y
  hit : G.In y (D.atByte ℓ u o)

theorem landed (pay : (B).Post (.full D.pair,D.slot) n (.copy D.input D.side) e)
    (lo : o < 8192) : ∃ w, Fill v u win D n o w ∧ Origin v D u o w := by
  obtain ⟨t,k,cs,out,unit,site,_,_,pos,flight,box⟩ := contents pay
  obtain ⟨w,payload,atW,source⟩ := flight.landed pos box lo
  refine ⟨w,⟨lo,⟨e,pay,payload⟩,atW⟩,t,k,cs,site,?_,source⟩
  rcases payload.atUnit (m:=0) pos with l|l <;> rw [l] <;> rfl

theorem Fill.unique (a : Fill v u win D n o e) (b : Fill v u win D n o f) : e = f := by
  obtain ⟨x,pay,first⟩ := a.marked
  obtain ⟨y,post,second⟩ := b.marked
  obtain rfl := pay.unique post
  obtain ⟨_,_,_,_,_,_,row,unit,pos,_,box⟩ := contents pay
  exact v.index.uniquePayload row unit pos box (D.injective ℓ u) first second a.hit b.hit

end Lachesis.Gemm.Inputs
