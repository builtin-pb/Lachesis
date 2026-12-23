import Proofs.Snapshot.Shared.Project.Access
import Proofs.Kit.FaultReach
import Proofs.Kit.Warp.Sites

/-!
# From a byte in an execution to a record of the issuing thread

Only the forward naming law is used. This also works on the
admitted part of a stall where other positions need have no event.
-/

namespace Lachesis.Project
variable {Th Cta Clu L R E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L R} {rs : Th → List (StepOut L)}
  {G : Exec (ids Th Cta Clu L) E} {name : E → Name Th L} {x : E} {l : L}
  (hn : ∀ e, P.evAt rs (name e) = some ((G.ev e).mapE name))

include hn

theorem Touch.write (wr : G.Writes x) (atByte : G.In x l) (init : ¬G.IsInit x) :
    ∃ t i r, (name x).record = some (t,i) ∧ (rs t)[i]? = some r ∧ Touch r l true := by
  cases he : G.ev x with
  | init u v => exact False.elim (init ⟨u,v,he⟩)
  | own t rec k ev =>
    cases ev <;> simp only [Exec.Writes,he,Exec.acc?,Option.any,reduceCtorEq] at wr
    rename_i a
    obtain ⟨i,j,_,pos,read⟩ := Prog.own_name hn he
    simp only [ownAt,Option.bind_eq_some_iff] at read
    obtain ⟨r,hr,st,hs,ha⟩ := read
    simp only [Exec.In,Exec.fp,he,Ev.fp] at atByte
    rw [Warp.writes_mapR] at wr
    exact ⟨t,i,r,by rw [pos]; rfl,hr,.own (List.mem_of_getElem? hs) (List.mem_of_getElem? ha) atByte wr⟩
  | unit e a =>
    obtain ⟨t,i,u,j,r,b,pos,hr,read,_,eq⟩ := Prog.unit_name hn he
    obtain ⟨tx,hx,ha⟩ := Option.bind_eq_some_iff.mp read
    have both := Access.mk.inj eq
    simp only [Exec.In,Exec.fp,he,both.1] at atByte
    have wr' := congrArg Op.writes both.2
    rw [Warp.writes_mapR,Warp.writes_mapR] at wr'
    simp only [Exec.Writes,he,Exec.acc?,Option.any,wr'] at wr
    exact ⟨t,i,r,by rw [pos]; rfl,hr,.unit (List.mem_of_getElem? hx) (List.mem_of_getElem? ha) atByte wr⟩

end Lachesis.Project
