import Proofs.Snapshot.Shared.Project.Units
import Proofs.Kit.Flow.Tape
import Proofs.Kit.Warp.Idle

/-!
# One hypothetical standstill

The complete event map and the admitted restriction use the same
names. A pending record forces all earlier events of its thread to be
present. Events at *later* positions are not assumed to be absent.
-/
namespace Lachesis.Project
open Flow

variable {Th Cta Clu L : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]

structure Stall (P : Prog Th Cta Clu L Nat) where
  runs : Th → List (StepOut L)
  E : Type
  X : Exec (ids Th Cta Clu L) E
  D : E → Prop
  H : Exec (ids Th Cta Clu L) {e // D e}
  name : E → Name Th L
  run : P.Runs runs
  tape : ∀ t, Tape (P.env t) (runs t)
  events : P.Executes runs X
  index : Index P runs X name
  total : Total P runs name
  stuck : X.HangAt D
  restricted : X.RestrictsTo D H
  admitted : H.Admitted
  denied : ∀ b, X.WaitsAt D b → X.Blocked D H b
  stopped : ∀ t, (∀ e, X.thOf e = some t → D e) →
    Exited (P.env t) ((tape t).st (runs t).length) ∨ ∃ t' i, P.Cancels runs t' i (P.clu (P.cta t))

namespace Stall

variable {P : Prog Th Cta Clu L Nat} (c : Stall P) {t : Th} {i j k : Nat}

theorem of_hangs (hang : P.Hangs) : Nonempty (Stall P) := by
  obtain ⟨rs,⟨top,scheduled⟩,E,X,D,_,hx,hh,done⟩ := hang
  replace hh := hh.whole
  obtain ⟨H,hp,ha,denied⟩ := hh.2.2.2.2.2
  obtain ⟨name,index,total⟩ := Index.full hx
  choose s run endAt using done
  choose tape he using fun t => Flow.of_run (run t)
  refine ⟨⟨rs,E,X,D,H,name,⟨fun t => ⟨_,run t⟩,top,scheduled⟩,tape,hx,index,total,hh,hp,ha,fun b w => denied b w trivial,?_⟩⟩
  intro t all
  rw [he t]
  refine (endAt t all).imp_right ?_
  rintro ⟨e,u,q,r,_,ev,yes⟩
  obtain ⟨n,l,_,_,atQ⟩ := Prog.own_name index.atName ev
  exact ⟨u,n,r,l,atQ,yes⟩

abbrev label (e : {e // c.D e}) := c.name e.1

def Waiting (t : Th) (i : Nat) :=
  ∃ b k j, c.X.WaitsAt c.D b ∧ c.name b = .own t i k j

omit [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L]
  [Inhabited Clu] [Inhabited L] in
theorem record (p : c.Waiting t i) : i < (c.runs t).length := by
  obtain ⟨b,_,_,_,pos⟩ := p
  exact c.index.record (e := b) (by rw [pos]; rfl)

theorem waiting {b} (blocked : c.X.WaitsAt c.D b) (who : c.X.thOf b = some t) :
    ∃ i, c.Waiting t i := by
  obtain ⟨a,r,k,v,ev⟩ := blocked.thread
  simp only [Exec.thOf,ev,Option.some.injEq] at who
  subst a
  obtain ⟨_,_,_,pos,_⟩ := Prog.own_name c.index.atName ev
  exact ⟨_,b,_,_,blocked,pos⟩

theorem exists_wait : ∃ t i, c.Waiting t i := by
  obtain ⟨e,main,no⟩ := c.stuck.2.2.2.1
  obtain ⟨b,p,_⟩ := c.stuck.held e main no
  obtain ⟨t,_,_,_,ev⟩ := p.thread
  exact ⟨t,c.waiting p (by rw [Exec.thOf,ev])⟩

theorem lane (live : ∃ s, P.clu (P.cta s) = P.clu (P.cta t) ∧ c.runs s ≠ []) :
    (∃ i, c.Waiting t i) ∨
      (Exited (P.env t) ((c.tape t).st (c.runs t).length) ∧
        ∀ e, c.X.thOf e = some t → c.D e) := by
  by_cases p : ∃ i, c.Waiting t i
  · exact .inl p
  have all := c.stuck.done_if_no_wait (t := t) fun _ b who => p (c.waiting b who)
  refine .inr ⟨(c.stopped t all).resolve_right ?_,all⟩
  obtain ⟨s,eq,yes⟩ := live
  rintro ⟨u,i,hit⟩
  exact yes ((c.run.2.2.2.2 _ _ _ hit).2 s eq)

end Stall
end Lachesis.Project
