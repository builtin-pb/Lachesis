import Proofs.FA4Clc.Output.History
import Proofs.FA4.Output.Recorded

/-!
# A tensor lane's cells

A single access of the recorded fragment supplies the word used by
the register proof. The lane, columns, issue and event come from the
same step. This handles the score, pack, correction and drain sites.
-/

namespace Lachesis.FA4Clc.Proof.TileRun

open Front Flow Flow.Barriers Exec.Protocol
open FA4 (Thread Profile)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)} {E : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {b : Block w} {z j n i k a v : Nat} {t : Thread ℓ}
  {r : StepOut Loc} {op : FA4.Matrix.LaneOp}

open FA4.Matrix (Lane LaneOp baseCol)
open Lachesis.FA4Clc.Proof.Matrix (Touch Move timeline)

variable (H : TileRun w f tape G)
include H

theorem lane_read (home : t.1 = w.home)
    (hv : Lane.valid ⟨op,b.g,j⟩ (1+w.extra b.tile) t.2 b.z)
    (read : op.write = false) (hk : k < (⟨op,b.g,j⟩ : Lane).n)
    (hr : (runs t)[n]? = some r) (hp : f.pos t n = b.lane op j) :
    let col := (⟨op,b.g,j⟩ : Lane).col + k
    let l := Loc.cell w.home (t.2.val%128) col
    ∃ i e v, FA4.Out.OperandAt r k [l] .tmem v ∧ G.ev e = .unit i ⟨[l],.read .weak (.feed .tmem) v⟩ ∧
      Touch f G t (b.lane op j) i e ∧ Move f G t i e b j op (t.2.val%128) col := by
  obtain ⟨ho,u,hu,-,words⟩ := H.matrix.matrix.lane_record
    (H.matrix.next_live (List.getElem?_eq_some_iff.mp hr).1) hr home hv hp
  have word := words k hk
  simp only [read,home,Bool.false_eq_true,ite_false] at word
  obtain ⟨v,hv'⟩ := word
  have own : ownAt runs t n 0 0 = some (.issue op.issue) := by
    rw [ownAt,hr,Option.bind_some,ho]; rfl
  have hb := congrArg (fun a => a.bind (fun x : List (Access Loc Nat .unit) => x[k]?))
    (show r.unit[0]? = some u by rw [hu]; rfl)
  rw [Option.bind_some,hv'] at hb
  obtain ⟨e,i,he,hi⟩ := H.matrix.events.unit_read hr hb own
  have te : Touch f G t (b.lane op j) i e :=
    ⟨⟨n,r,_,hr,hp,ho,hi⟩,.inl ⟨_,_,_,he⟩⟩
  refine ⟨i,e,v,hb,he,te,home,rfl,hv,te.1.point,⟨te.edge.2,by simp [Exec.asyncOp,hi]⟩,?_,?_⟩
  · simp [Exec.operand?,Exec.acc?,he,Op.operand?,read]
  exact ⟨Nat.le_add_right ..,Nat.add_lt_add_left hk _⟩

theorem lane_write (home : t.1 = w.home)
    (hv : Lane.valid ⟨op,b.g,j⟩ (1+w.extra b.tile) t.2 b.z)
    (write : op.write) (hk : k < (⟨op,b.g,j⟩ : Lane).n)
    (hr : (runs t)[n]? = some r) (hp : f.pos t n = b.lane op j) :
    let col := (⟨op,b.g,j⟩ : Lane).col + k
    let l := Loc.cell w.home (t.2.val%128) col
    ∃ i e v, r.unit[0]?.bind (·[k]?) = some ⟨[l],.write .weak v⟩ ∧
      G.ev e = .unit i ⟨[l],.write .weak v⟩ ∧ Touch f G t (b.lane op j) i e ∧
      Move f G t i e b j op (t.2.val%128) col := by
  obtain ⟨ho,u,hu,-,words⟩ := H.matrix.matrix.lane_record
    (H.matrix.next_live (List.getElem?_eq_some_iff.mp hr).1) hr home hv hp
  have word := words k hk
  simp only [write,home,ite_true] at word
  obtain ⟨v,hv'⟩ := word
  have own : ownAt runs t n 0 0 = some (.issue op.issue) := by
    rw [ownAt,hr,Option.bind_some,ho]; rfl
  have hb := congrArg (fun a => a.bind (fun x : List (Access Loc Nat .unit) => x[k]?))
    (show r.unit[0]? = some u by rw [hu]; rfl)
  rw [Option.bind_some,hv'] at hb
  obtain ⟨e,i,he,hi⟩ := H.matrix.events.unit_write hr hb own
  have te : Touch f G t (b.lane op j) i e :=
    ⟨⟨n,r,_,hr,hp,ho,hi⟩,.inr ⟨_,_,he⟩⟩
  refine ⟨i,e,v,hb,he,te,home,rfl,hv,te.1.point,⟨te.edge.2,by simp [Exec.asyncOp,hi]⟩,?_,?_⟩
  · simp [Exec.operand?,Exec.acc?,he,Op.operand?,write]
  exact ⟨Nat.le_add_right ..,Nat.add_lt_add_left hk _⟩

theorem delivered {o : Bool} {col : Nat} (home : t.1 = w.home)
    (hv : Lane.valid ⟨op,b.g,j⟩ (1+w.extra b.tile) t.2 b.z)
    (read : op.write = false) (out : op.output = o) (hk : k < (⟨op,b.g,j⟩ : Lane).n)
    (hc : col < 128) (eq : (⟨op,b.g,j⟩ : Lane).col+k = baseCol o b.g+col)
    (hr : (runs t)[n]? = some r) (hp : f.pos t n = b.lane op j)
    (word : (timeline w f G).word G w.home b o 7 (t.2.val%128) col v) :
    v < 2^32 ∧ ∃ ls y, FA4.Out.OperandAt r k ls .tmem y ∧ y.part 32 0 = some v := by
  obtain ⟨i,e,y,hb,he,te,mv⟩ := H.lane_read home hv read hk hr hp
  rw [eq] at he mv
  obtain ⟨_,_,_,-,hd⟩ := H.facts.deliver (b:=b) (o:=o) (j:=7) word hc (.inr ⟨rfl,j,op,out,mv⟩) te
    (by simp [Exec.Reads,Exec.acc?,he,Op.reads]) (pos:=0) (by rw [Exec.fp,he]; rfl)
  exact ⟨hd.lt,_,_,hb,hd.operand H.matrix.admitted H.valid he⟩

#print axioms delivered
end Lachesis.FA4Clc.Proof.TileRun
