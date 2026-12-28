import Kernels.FA4SplitContext.CopyIndexLoad
import Kernels.FA4SplitContext.MapResolved
import Kernels.FA4SplitContext.MatrixLeader

/-! # Positions of the copies issued by warp 14 -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c}
  {x u j k i d : Nat} {y : Entry Location}

structure Runner (H : History c S p f a) (B : Block c) (t : S.Thread) where
  owner : c.owner B.b (256*B.m) B.h B.s=t.2.1.val
  lane : Lane H t B.b
  state : State
  path : Combine.Path H t (active c p f t B.b) state 89547
  ok : Combine.Checked path (active c p f t B.b).length

theorem runner (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (ht : t.1.val=1)
    (owner : c.owner B.b (256*B.m) B.h B.s=t.2.1.val) :
    ∃ l : S.Thread, l.2.1.val=t.2.1.val ∧ Nonempty (Runner H B l) := by
  let a := Fin.ofNat 32 (f.ℓ.leader t.2.1.val 14 full)
  obtain ⟨l,hl,eq,tid⟩ := W15.at_lane H ht (l:=448+a.val) (by omega)
  have win : Editor S f l.2.1.val l := by
    refine ⟨hl,rfl,by omega,?_⟩
    rw [eq]
    apply Fin.ext
    rw [Tile.lane]
    change a.val=l.2.2.val%32
    omega
  have ticket := H.contract.decode_owner B.hb B.hm B.hh B.hs
  dsimp only at ticket
  rw [owner,← eq] at ticket
  obtain ⟨v,P,ok⟩ := live_path F D G R hl win.2.2.1 B.hb ticket.1 ticket.2.1
  exact ⟨l,eq,⟨⟨owner.trans eq.symm,⟨win,B.hb,ticket.1,ticket.2.1,F,D,G,R⟩,v,P,ok⟩⟩⟩

namespace Runner

variable (R : Runner H B t)

noncomputable def base (c : FA4SplitContext.Call) (p f : Launched) (t : S.Thread) (b : Nat) :=
  (working c p f t b).length+1 + (offsets c (words c p.ℓ) b).length +
    (changed (S.prog.env t) (S.prog.env t).lane (workspace c p.ℓ t.2.1.val 0 128)
      c f.ℓ b 4294967295).length

noncomputable def pos (R : Runner H B t) (i : Nat) :=
  R.path.along.pos (base c p f t B.b + i)

noncomputable def body (c : FA4SplitContext.Call) (p f : Launched) (t : S.Thread) (B : Block c) :=
  copies (S.prog.env t) (S.prog.env t).lane c p.ℓ f.ℓ t.2.1.val B.b B.m B.h 4294967295
    (Partial.low c B.b B.s) (Partial.high c B.b B.s)

theorem strict (R : Runner H B t) : StrictMono R.pos :=
  fun _ _ lt => R.path.along.strict (Nat.add_lt_add_left lt _)

private theorem offset {ws os cs ys fs : List (Entry Location)} {z : Entry Location}
    (get : ys[i]?=some y) :
    (ws ++ z :: (os ++ (cs ++ (ys ++ fs))))[ws.length+1+os.length+cs.length+i]?=some y := by
  rw [List.getElem?_append_right (by omega),
    show ws.length+1+os.length+cs.length+i-ws.length=os.length+cs.length+i+1 by omega,
    List.getElem?_cons_succ,List.getElem?_append_right (by omega),
    show os.length+cs.length+i-os.length=cs.length+i by omega,
    List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).1]
  exact get

include R
theorem get (at_ : (body c p f t B)[i]?=some y) :
    (active c p f t B.b)[base c p f t B.b+i]?=some y := by
  have ticket := H.contract.decode_owner B.hb B.hm B.hh B.hs
  dsimp only at ticket
  rw [R.owner] at ticket
  obtain ⟨_,_,pair,head,split⟩ := ticket
  rw [show 256*B.m/256=B.m by omega] at pair
  have win := R.lane.editor
  simp only [active,pair,head,split,loadTile,win.2.2.1,win.2.2.2,segment,base]
  apply offset
  exact at_

theorem ended (exit : ∃ q k e, H.X.ev e=.own t q k .exit) :
    R.path.done.length=(active c p f t B.b).length := by
  obtain ⟨_,_,_,ev⟩ := exit
  obtain ⟨vis,end_⟩ := H.exit_last ev
  rcases (R.ok.issued vis).2.2 with ⟨r,v,can⟩|⟨done,_⟩
  · exact (Exited.stuck (end_ (R.ok.issued vis).2.1.issues) r v can).elim
  have eq := congrArg List.length R.path.script_eq
  rw [done,List.append_nil] at eq
  exact eq.symm

end Runner
end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Runner.get
