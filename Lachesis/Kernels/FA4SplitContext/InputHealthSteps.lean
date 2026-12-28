import Kernels.FA4SplitContext.InputThread
import Kernels.FA4SplitContext.W15Clean
import Kernels.FA4SplitContext.CorrReads

/-! # Which accepted script entries can contain a failure?

An agreed proposal rules out a refused meeting. An indirect transfer
needs a further check on the map its unit read. Keep the issue and the
unit in the conclusion so the descriptor proof applies at this record. -/
namespace Lachesis.FA4SplitContext.Tile.Input.Health
open Front Flow Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x : Entry Location}
  {e : Env Reg Location} {pc i j b n o m u : Nat} {l : Location} {v : Val} {fp : List Location}
  {xs ys : List (Entry Location)}

def Good (t : S.Thread) (x : Entry Location) : Prop :=
  ∀ ⦃m r⦄, x.shape m r → x.reply r → Ev.fail ∉ r.own.flatten ∨
    t.2.2.val/32=14 ∧ r.own[0]? = some [.issue .bulkMb] ∧ r.unit ≠ []

def Checked (t : S.Thread) (xs : List (Entry Location)) := ∀ x ∈ xs, Good t x

theorem append : Checked t (xs++ys) ↔ Checked t xs ∧ Checked t ys :=
  List.forall_mem_append

theorem cons : Checked t (x::xs) ↔ Good t x ∧ Checked t xs :=
  List.forall_mem_cons

theorem nil : Checked t [] := by simp [Checked]

theorem safe (h : W15.Clean x) : Good t x :=
  fun _ _ sh ok => .inl (h sh ok).1

theorem read : Good t (Prepare.read pc fp n) := safe .read

theorem two {ys j} : Good t (twins pc fp ys n j) := safe .twins

theorem four {s r y z w h} : Good t (read4 pc fp s r y n z w h) := by
  rintro _ _ ⟨_,_,_,_,rfl⟩ _
  exact .inl (by simp)

theorem meeting {value} : Good t (exchange e pc value) := safe .exchange

theorem block : Good t (barrier e pc) := safe .barrier

theorem init : Good t (initFence pc) := safe .fence

theorem test {odd} : Good t (observe pc fp odd) := safe .observe

theorem post {tx} : Good t (release pc fp tx) := safe .release

theorem adjust : Good t (Tile.adjust e pc l) := safe .adjust

theorem sync : Good t (warpSync e pc) := safe .warp

theorem start : Good t Tile.start := safe .start

theorem leave : Good t Tile.leave := safe .leave

theorem named {id halt} : Good t (Prepare.named e pc id n halt) := by
  intro m r sh ok
  obtain ⟨_,_,_,_,rfl⟩ := named_done sh ok
  left
  cases halt <;> simp [syncEvs,meetEv,barEvs]

theorem fresh {count} : Good t (Tile.fresh pc fp count) := by
  rintro _ _ rfl _
  exact .inl (by simp)

theorem fence {op} : Good t (fenceAt pc op) := by
  rintro _ _ rfl _
  exact .inl (by simp)

theorem tc {kind ops check} : Good t (tensor e pc n kind ops check) := by
  rintro _ _ ⟨s,u,hs,_,rfl|⟨rfl,conflict⟩⟩ reply
  · exact .inl (by simp [syncEvs,meetEv])
  have got := reply.1 _ _ u.ins rfl
  have all : Compatible pc (fun _ => n) u.ins := fun j _ h =>
    Option.some.inj (h.symm.trans (got j))
  rw [all.site hs,all.constant] at conflict
  contradiction

theorem tcDone {store} : Good t (tensorWait e pc store) := by
  rintro _ _ ⟨s,u,hs,_,rfl|⟨rfl,conflict⟩⟩ reply
  · exact .inl (by simp [syncEvs,meetEv])
  have got := reply _ _ u.ins rfl
  have all : Compatible pc (fun _ => 0) u.ins := fun j _ h =>
    Option.some.inj (h.symm.trans (got j))
  rw [all.site hs] at conflict
  contradiction

theorem args : Checked t (Tile.arguments c t) :=
  fun _ hx => safe (.arguments hx)

theorem prologue {w} : Checked t (Tile.prologue e l w) :=
  fun _ hx => safe (.prologue hx)

theorem setup : Checked t (startup c f t i) := by
  simp only [startup,firstSteps,broadcasts,initWork,stageInputs,stageOutputs,
    stageCorrections,stageMail,joinInit]
  split_ifs <;> simp only [append,cons,nil,args,meeting,fresh,start,init,block,and_true,true_and]

theorem fetches {r} : Checked t (Tile.loads (S.prog.env t) (words c p.ℓ) r c b) := by
  simp only [Tile.loads,fetch,requestCount]
  split_ifs <;> simp only [append,cons,nil,meeting,read,true_and]

theorem rounds {step value} : Checked t (Tile.rounds e pc step value) := by
  simp only [Tile.rounds,cons,nil,meeting,true_and]

end Lachesis.FA4SplitContext.Tile.Input.Health

#print axioms Lachesis.FA4SplitContext.Tile.Input.Health.tc
#print axioms Lachesis.FA4SplitContext.Tile.Input.Health.setup
