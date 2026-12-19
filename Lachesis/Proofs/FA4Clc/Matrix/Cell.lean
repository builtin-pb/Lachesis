import Proofs.FA4Clc.Matrix.Execution

/-!
# Accesses at one Tensor Memory cell

The accumulator, P input and lane transfer cases keep their own
instruction point. The issue is the sole event in stage zero.
Consequently two units issued by the same thread have an order
unless they are the very same unit.
-/

namespace Lachesis.FA4Clc.Proof.Matrix

open Front Flow
open FA4 (Point Profile Thread)
open FA4.Protocol (At)
open FA4.Matrix (Engine Lane LaneOp baseCol output half)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {b : Block w}
  {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {i e q x : E} {p r : Point} {row col j : Nat} {op : LaneOp}

structure Soft (b : Block w) (t : Thread ℓ) : Prop where
  home : t.1 = w.home
  group : t.2.val/128 = b.g

structure Correction (w : Work ℓ) (t : Thread ℓ) : Prop where
  home : t.1 = w.home
  group : t.2.val/128 = 2

def Issue (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E)
    (t : Thread ℓ) (p : Point) (i : E) : Prop :=
  ∃ n r op, (runs t)[n]? = some r ∧ f.pos t n = p ∧ r.own[0]? = some [.issue op] ∧
    G.ev i = .own t (t,n) 0 (.issue op)

theorem Issue.point (h : Issue f G t p i) : At f G t p 0 i := by
  obtain ⟨n,r,_,hit,pos,_,ev⟩ := h
  exact ⟨n,_,(List.getElem?_eq_some_iff.mp hit).1,pos,ev⟩

def Touch (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E)
    (t : Thread ℓ) (p : Point) (i e : E) : Prop :=
  Issue f G t p i ∧ ((∃ fp a v, G.ev e = .unit i ⟨fp,.read .weak (.feed a) v⟩) ∨
    ∃ fp n, G.ev e = .unit i ⟨fp,.write .weak n⟩)

theorem Touch.edge (h : Touch f G t p i e) : G.IssueEdge i e := by
  rcases h.2 with ⟨_,_,_,he⟩|⟨_,_,he⟩ <;> exact ⟨Exec.obj_unit he,by rw [Exec.issueOf,he]⟩

theorem Touch.reads_some (h : Touch f G t p i e) (hr : G.Reads e) : G.operand? e ≠ none := by
  rcases h.2 with ⟨_,_,_,he⟩|⟨_,_,he⟩ <;>
    simp [Exec.Reads,Exec.operand?,Exec.acc?,he,Op.reads,Op.operand?] at hr ⊢

theorem Execution.serial (H : Execution w f tape G) (hx : Touch f G t p i e)
    (hy : Touch f G t r q x) : i = q ∨ G.po i q ∨ G.po q i := by
  rcases Point.trichotomy p r with h | rfl | h
  · exact .inr (.inl (At.po hx.1.point H.events.upTo hy.1.point h))
  · left
    obtain ⟨n,rec₁,op₁,hn,rfl,stage,ev⟩ := hx.1
    obtain ⟨m,rec₂,op₂,hm,eq,_,ev'⟩ := hy.1
    obtain rfl := f.inj (List.getElem?_eq_some_iff.mp hm).1 (List.getElem?_eq_some_iff.mp hn).1 eq
    obtain ⟨name,inj,_,hnm,-⟩ := H.events
    have one {z : E} {v : Ev Loc} (hz : G.ev z = .own t (t,m) 0 v) :
        name z = .own t m 0 0 := by
      obtain ⟨m',k,he,hk,ho⟩ := Prog.own_name hnm hz
      obtain ⟨-,rfl⟩ := Prod.mk.inj he
      rw [ownAt,hn,Option.bind_some,stage,Option.bind_some] at ho
      cases k with
      | zero => exact hk
      | succ _ => simp at ho
    exact inj ((one ev).trans (one ev').symm)
  · exact .inr (.inr (At.po hy.1.point H.events.upTo hx.1.point h))

section

variable (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E)
  (t : Thread ℓ) (i e : E) (b : Block w) (isO : Bool) (j : Nat)

/-- Reading C or writing D. -/
structure Acc : Prop where
  engine : Engine f w.home.val t
  piece : j < 8
  point : At f G t (b.mul isO j) 0 i
  issue : ∃ a, G.Issued e i (.mma (baseCol isO b.g) (128,128) a)
  operand : G.operand? e = none ∨ G.operand? e = some .acc ∧ (j ≠ 0 ∨ isO = true ∧ b.z ≠ 0)

/-- Reading P from the upper half of S. -/
structure Feed (col : Nat) : Prop where
  engine : Engine f w.home.val t
  piece : j < 8
  point : At f G t (b.mul true j) 0 i
  issue : G.Issued e i (.mma (baseCol true b.g) (128,128) [64+128*b.g+8*j])
  operand : G.operand? e = some .tmem
  cols : 64+128*b.g+8*j ≤ col ∧ col < 64+128*b.g+8*j+8

structure Move (op : LaneOp) (row col : Nat) : Prop where
  cta : t.1 = w.home
  lane : t.2.val%128 = row
  valid : Lane.valid ⟨op,b.g,j⟩ (1+w.extra b.tile) t.2 b.z
  point : At f G t (b.lane op j) 0 i
  issue : G.Issued e i op.issue
  operand : G.operand? e = if op.write then none else some .tmem
  cols : let a : Lane := ⟨op,b.g,j⟩; a.col ≤ col ∧ col < a.col + a.n

end

def Cell (w : Work ℓ) (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E)
    (t : Thread ℓ) (i e : E) (row col : Nat) : Prop :=
  row < 128 ∧ col < 512 ∧ ∃ b : Block w, b.g = half col ∧
    ((∃ j, Acc f G t i e b (output col) j) ∨
     (output col = false ∧ ∃ j, Feed f G t i e b j col) ∨
     ∃ j, ∃ op : LaneOp, op.output = output col ∧ Move f G t i e b j op row col)

theorem Move.owner (h : Move f G t i e b j op row col) :
    t.2.val = 128 * (if op.output then 2 else b.g) + row := by
  have hv := h.valid
  have hr := h.lane
  cases op <;> simp [Lane.valid,LaneOp.output] at hv ⊢ <;> omega

theorem Move.soft (h : Move f G t i e b j op row col) (hy : op.output = false) : Soft b t := by
  have := h.valid
  cases op <;> simp [LaneOp.output] at hy <;> exact ⟨h.cta,this.2.2.1⟩

theorem Move.correction (h : Move f G t i e b j op row col) (hy : op.output = true) :
    Correction w t := by
  have := h.valid
  cases op <;> simp [LaneOp.output] at hy <;> exact ⟨h.cta,this.2.2.1⟩

theorem Move.tcgen05 (h : Move f G t i e b j op row col) : G.tcgen05 i = true := by
  rw [Exec.tcgen05_of_asyncOp h.issue.2]
  unfold LaneOp.issue
  split <;> rfl

end Lachesis.FA4Clc.Proof.Matrix
