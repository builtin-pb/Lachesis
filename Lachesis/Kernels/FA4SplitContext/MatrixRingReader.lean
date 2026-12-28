import Kernels.FA4SplitContext.MatrixRingIndex
import Kernels.FA4SplitContext.MatrixLeader

/-! # Prefix of warp 12 for the K,V ring

Entry positions are meaningful only in the executed part of the trace.
Each observation records that the corresponding entry was reached. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Exec Prepare
open Dispatch (Location Record)
open Corr.Fix (Block)
open Soft.Feed (MatrixLane UnitAt)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c} {x u j k i d : Nat}

structure Reader (H : History c S p f a) (B : Block c) (t : S.Thread) where
  owner : c.owner B.b (256*B.m) B.h B.s=t.2.1.val
  lane : MatrixLane t.2.1.val t
  won : Soft.lead f t=(S.prog.env t).lane
  state : State
  path : Combine.Path H t (working c p f t B.b) state
    (108+259*iterations c t.2.1.val B.b+455)
  ok : Combine.Checked path (working c p f t B.b).length
  frame : Frame H
  domains : W15.Domains H
  setup : W15.Setup H
  receipt : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t

theorem reader (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (ht : t.1.val=1) (owner : c.owner B.b (256*B.m) B.h B.s=t.2.1.val) :
    ∃ l : S.Thread, l.2.1.val=t.2.1.val ∧ Nonempty (Reader H B l) := by
  let a : Fin 32 := Fin.ofNat 32 (f.ℓ.leader t.2.1.val 12 full)
  obtain ⟨l,hl,eq,tid⟩ := W15.at_lane H ht (l:=384+a.val) (by omega)
  have hw : l.2.2.val/32=12 := by omega
  have win : Soft.lead f l = (S.prog.env l).lane := by
    rw [Soft.lead,eq,hw]
    apply Fin.ext
    rw [Tile.lane]
    change a.val=l.2.2.val%32
    omega
  have ticket := H.contract.decode_owner B.hb B.hm B.hh B.hs
  dsimp only at ticket
  rw [owner,← eq] at ticket
  obtain ⟨_,steps⟩ := H.issued.1 l
  obtain ⟨P⟩ := segment (issued_live H hl hw B.hb ticket.1 ticket.2.1) steps
  have ok := exact_live F D G R hl hw (handles F _) B.hb ticket.1 ticket.2.1 P
  exact ⟨l,eq,⟨⟨owner.trans eq.symm,⟨hl,rfl,hw⟩,win,_,P,ok.checked,F,D,G,R⟩⟩⟩

namespace Reader
open Index (takeKV giveKV)
open Leader (base)
variable (R : Reader H B t)

noncomputable def pos (i : Nat) := R.path.along.pos (base c p t B.b+i)

def Done (i : Nat) := base c p t B.b+i < R.path.done.length

def Took (k : Nat) (e : H.E) :=
  R.Done (takeKV (Soft.size B-1) k) ∧
    ∃ v, Soft.Link.Stage H t (R.pos (takeKV (Soft.size B-1) k)) 1
      (shared t.2.1.val (fullOff k) 8)
      (.read (.strong .acquire .cta) (.wait (.parity (Phase.odd .parity (consumer k)))) v) e

def Gave (k : Nat) (e : H.E) :=
  R.Done (giveKV (Soft.size B-1) k) ∧
    ∃ v q, UnitAt H t (R.pos (giveKV (Soft.size B-1) k))
      (shared t.2.1.val (emptyOff k) 8) v q e

theorem strict : StrictMono R.pos :=
  fun _ _ lt => R.path.along.strict (Nat.add_lt_add_left lt _)

include R

theorem length : iterations c t.2.1.val B.b+1 = Soft.size B := by
  have ticket := H.contract.decode_owner B.hb B.hm B.hh B.hs
  dsimp only at ticket
  rw [R.owner] at ticket
  rw [iterations,ticket.2.2.2.2]
  have run := (Partial.limits H.contract B.hb B.hs).1
  change Soft.size B-1+1=Soft.size B
  unfold Soft.size
  omega

theorem turns : iterations c t.2.1.val B.b = Soft.size B-1 := by rw [← R.length];omega

theorem get {y : Entry Location}
    (at_ : (visit (S.prog.env t) (S.prog.env t).lane t.2.1.val 0 0
      (Soft.size B-1))[i]?=some y) :
    (working c p f t B.b)[base c p t B.b+i]?=some y := by
  have win := R.won
  unfold Soft.lead at win
  rw [working,win,base,List.append_assoc,List.append_assoc,
    List.getElem?_append_right (Nat.le_add_right _ _)]
  rw [Nat.add_sub_cancel_left,R.turns,List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1]
  exact at_

/-- A commit may still be in flight. Its issue step, which requires no
reply, cannot be the mismatching record at the script boundary. -/
theorem reached {y : Entry Location} {r : Record}
    (pt : Combine.Point R.path i (base c p t B.b+j))
    (get : (working c p f t B.b)[base c p t B.b+j]?=some y)
    (hr : (H.runs t)[i]?=some r) (reply : y.reply r) : R.Done j ∧ i=R.pos j := by
  rcases pt with ok|⟨eq,rfl⟩
  · exact ok
  have post : R.path.post ≠ [] := by intro bad; simp [R.path.steps_eq,bad] at hr
  obtain ⟨_,_,site,raw,_,bad⟩ := R.path.cut post
  rw [eq] at get
  cases Option.some.inj (site.symm.trans get)
  cases Option.some.inj (raw.symm.trans hr)
  exact (bad reply).elim

end Reader
end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Reader.reached
