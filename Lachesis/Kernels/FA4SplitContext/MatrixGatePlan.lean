import Kernels.FA4SplitContext.MatrixStanding
import Kernels.FA4SplitContext.PrepareBarIndex
import Kernels.MegaMoeEightGpus.Ring2.Induction
import Proofs.Kit.Protocol.Prefix

/-! # Named barrier two as a pair of 416-lane phases -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Gate
open Front Flow Prepare Exec Exec.Ring2
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {x i j d m n : Nat}
  {w r : H.E} {v : Val}

def loc (x : Nat) : Location := (some 1,.bar x 2)

def inc (x : Nat) (v : Val) : Ev Location :=
  .acc ⟨[loc x],.rmw (.strong (.relaxed,.release) .cta) (.bar (416,none) 0 416 1) none v⟩

def checkPhase (x : Nat) (v z : Val) : Ev Location :=
  .acc ⟨[loc x],.read (.strong .acquire .cta) (.wait (.past v.phase)) z⟩

structure At (H : History c S p f a) (x : Nat) (t : S.Thread) (m i : Nat) : Prop where
  launch : t.1.val=1
  group : t.2.2.val < 416
  cta : t.2.1.val=x
  half : m<2
  hit : Hit H t i m
  past : Prior H t i m

def phases (H : History c S p f a) : Plan Nat H.E where
  mode _ _ := .bar 416 416
  arr x m d w := ∃ t i v, At H x t m i ∧ d=t.2.2.val ∧ H.X.ev w = .own t (t,i) 2 (inc x v)
  wait x n r := ∃ t m i w v z, At H x t m i ∧ n=m+1 ∧ H.X.ev w = .own t (t,i) 2 (inc x v) ∧
    H.X.ev r = .own t (t,i) 3 (checkPhase x v z)

structure Recordings (H : History c S p f a) : Prop where
  touches : ∀ {e x}, ¬H.X.IsInit e → H.X.In e (loc x) → (phases H).Arr x e ∨ (phases H).Wait x e

theorem At.word (h : At H x t m i) : (S.prog.env t).bar 2 = loc x := by
  rw [History.bar,h.launch,h.cta]; rfl

theorem At.raw (h : At H x t m i) (zero : m = 0) :
    ∃ v z, ownAt H.runs t i 2 0 = some (inc x v) ∧
      ownAt H.runs t i 3 0 = some (checkPhase x v z) := by
  obtain ⟨s,v,w,hr,_,kind⟩ := h.hit
  cases kind zero
  exact ⟨v.own 2,v.own 3,by rw [ownAt,hr,mark,h.word]; rfl,by rw [ownAt,hr,mark,h.word]; rfl⟩

theorem At.same {w' v'} (h : At H x t m i)
    (ev : H.X.ev w = .own t (t,i) 2 (inc x v))
    (ev' : H.X.ev w' = .own t (t,i) 2 (inc x v')) : w=w' := by
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  have one {w x} (e : H.X.ev w = .own t (t,i) 2 x) : name w = .own t i 2 0 := by
    obtain ⟨_,j,eq,named,raw⟩ := Prog.own_name hn e
    cases eq
    obtain ⟨_,_,b,hr,_,_⟩ := h.hit
    cases j with
    | zero => exact named
    | succ => cases b <;> simp [ownAt,hr,mark,syncEvs,barEvs] at raw
  exact inj ((one ev).trans (one ev').symm)

theorem At.slot (h : At H x t m i) (k : At H x t n i) : m=n := by
  obtain ⟨s,u,b,hr,eq,_⟩ := k.hit
  exact (h.hit.pc hr).symm.trans eq

theorem At.once (left : At H x t m i) (right : At H x t m j) : i = j := by
  rcases Nat.lt_trichotomy i j with lt|eq|lt
  · exact (Nat.lt_irrefl _ (right.past.below i lt _ left.hit)).elim
  · exact eq
  exact (Nat.lt_irrefl _ (left.past.below j lt _ right.hit)).elim

end Lachesis.FA4SplitContext.Tile.Matrix.Gate

#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Gate.At.slot
