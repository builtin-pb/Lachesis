import Kernels.FA4SplitContext.SoftActive
import Kernels.FA4SplitContext.W15Waiting

/-! # Which stages may hold a softmax lane

Every accepted warp meeting posts an arrival. An operand issue can
precede that arrival, shifting the meeting wait to stage two. -/
namespace Lachesis.FA4SplitContext.Soft
open Front Flow Prepare
open Dispatch (Location Record)

variable {e : Env Reg Location} {m j k pc n : Nat}
  {x : Entry Location} {r : Record} {b : Access Location Empty .thread}

def Sent (e : Env Reg Location) (m : Nat) (r : Record) (j : Nat) :=
  ∃ sem v, (r.own[j]?).bind (·[1]?) =
    some (.acc ⟨[e.meet full m],.rmw sem .rendezvousArrive none v⟩)

inductive Delay (e : Env Reg Location) (m : Nat) (r : Record) (x : Entry Location) :
    Nat → Access Location Empty .thread → Prop where
  | peer {j sem v} (sent : Sent e m r j) (inc : x.meets=1) :
      Delay e m r x (j+1) ⟨[e.meet full m],.read sem (.wait (.reached (e.peers full))) v⟩
  | group {v w} (site : x=Prepare.named e 2167 2 416 true) :
      Delay e m r x 3 ⟨[e.bar 2],.read (.strong .acquire .cta) (.wait (.past v)) w⟩
  | test {pc fp odd v} (site : x=Tile.observe pc fp odd) :
      Delay e m r x 1 ⟨fp,.read (.strong .acquire .cta) (.wait (.parity odd)) v⟩

structure Pulse (e : Env Reg Location) (x : Entry Location) : Prop where
  unit : x.meets ≤ 1
  post : ∀ ⦃m r⦄, x.shape m r → x.meets=1 →
    (∃ j, Sent e m r j) ∨ Ev.fail ∈ r.own.flatten
  delay : ∀ ⦃m r⦄, x.shape m r → ∀ ⦃k st⦄, r.own[k]?=some st → ∀ b, Ev.acc b ∈ st →
    b.op.blocks → Delay e m r x k b

theorem Pulse.quiet (small : x.meets=0)
    (no : ∀ ⦃m r⦄, x.shape m r → ∀ b, Ev.acc b ∈ r.own.flatten → b.op.blocks → False) :
    Pulse e x := by
  refine ⟨small.le.trans (by decide),fun _ _ _ h => (by omega),?_⟩
  intro m r hs k st hg b hb block
  exact (no hs _ (List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hg,hb⟩) block).elim

theorem Pulse.observe {fp odd} : Pulse e (Tile.observe pc fp odd) := by
  refine ⟨Nat.zero_le 1,fun _ _ _ h => (by contradiction),?_⟩
  rintro _ _ ⟨_,_,rfl⟩ k st hs b hb block
  have lt : k<2 := (List.getElem?_eq_some_iff.mp hs).1
  interval_cases k <;> cases hs <;> cases List.mem_singleton.mp hb
  · cases block
  exact .test rfl

theorem Pulse.joined {S : Launches} {t : S.Thread} {c : FA4SplitContext.Call}
    {p f a : Launched} {H : History c S p f a} {i : Nat}
    (pulse : Pulse (S.prog.env t) x) (clean : ¬H.X.Failed)
    (shape : x.shape m r) (inc : x.meets=1) (vis : H.Visible t i r) :
    W15.Joined H t m := by
  rcases pulse.post shape inc with ⟨j,sem,v,h⟩|failed
  · obtain ⟨a,ha⟩ := vis h
    exact ⟨a,_,_,_,_,ha⟩
  obtain ⟨st,hs,hf⟩ := List.mem_flatten.mp failed
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hs
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hf
  obtain ⟨a,ha⟩ := vis (k:=k) (j:=j) (x:=.fail) (by rw [hk]; exact hj)
  exact (clean ⟨a,_,_,_,ha⟩).elim

end Lachesis.FA4SplitContext.Soft
