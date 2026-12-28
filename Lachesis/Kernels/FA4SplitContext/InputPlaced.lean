import Kernels.FA4SplitContext.InputSpace
import Kernels.FA4SplitContext.FStep

/-! # The image has no cluster barrier instruction -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Exec Warp
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {l : Location} {b : Loc}
  {x n i al : Nat} {r : Record} {s z : TState Front.Reg} {op : Instr Front.Reg}
  {v : Pick} {u : Told} {w : Win} {wr : Bool}
open Flow

private def single : Instr Front.Reg → Bool
  | .cluArrive .. | .cluWait | .spin .. | .casSpin .. => false
  | _ => true

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem lines : (List.range 5311).all (fun i => single (lineAt i).2) = true := by
  decide +kernel

private def singleEnv (e : Env Front.Reg Location) :=
  {e with round := fun _ => (none,Loc.alloc 0 1)}

set_option maxHeartbeats 950000 in
private theorem stable (e : Env Front.Reg Location) (h : single op) :
    Instr.step (singleEnv e) s u v op=Instr.step e s u v op := by
  cases op
  case cluArrive | cluWait | spin | casSpin => contradiction
  all_goals rfl

private theorem allowed (H : History c S p f a) (ht : t.1.val=1)
    (h : Placed (singleEnv (S.prog.env t)) op wr l) : Site l.2 := by
  rcases h with ⟨_,_,_,loc,_⟩|⟨_,rfl⟩|⟨_,rfl⟩|alloc|wg
  · exact locate_site H ht loc
  · simp only [singleEnv,History.bar]; exact .bar ..
  · exact .alloc ..
  · simp only [singleEnv,Matrix.allocator H ht,Option.some.injEq] at alloc
    rw [←alloc];exact .alloc ..
  change (S.prog.env t).wg=some l at wg
  rw [Launches.env_own,Launches.late] at wg
  split at wg <;> cases wg <;> exact .group ..

def Located (r : Record) : Prop :=
  (∀ st ∈ r.own, ∀ a, Ev.acc a ∈ st → ∀ l ∈ a.fp, Site l.2) ∧
    ∀ us ∈ r.unit, ∀ a ∈ us, ∀ l ∈ a.fp, Site l.2

private theorem beside {μ : Nat} {d b : Bool} {y : Access Location Empty .thread}
    (H : History c S p f a) (ht : t.1.val=1)
    (h : Beside (Placed (singleEnv (S.prog.env t)) op) (singleEnv (S.prog.env t)) s μ d b (.acc y))
    (hl : l ∈ y.fp) : Site l.2 := by
  rcases h with q|⟨_,_,eq,_⟩
  · exact allowed H ht (q _ hl)
  rw [eq,List.mem_singleton] at hl
  rw [hl]
  simp only [singleEnv,History.meet]
  exact .meet ..

private theorem run (H : History c S p f a) (ht : t.1.val=1) (hi : single op)
    (h : Instr.step (S.prog.env t) s u v op=some (r,z)) : Located r := by
  rw [←stable _ hi] at h
  obtain ⟨hp,hm⟩ := plain H ht
  obtain ⟨hu,pre,sync,post,he,hs,hl,hr⟩ := instr_fp
    (env:=singleEnv (S.prog.env t)) hp h hm
  refine ⟨?_,fun us h1 a h2 _ mem => allowed H ht (hu us h1 a h2 _ mem)⟩
  intro st hst a hx l mem
  rw [he] at hst
  rcases List.mem_append.mp hst with before|late
  · rcases List.mem_append.mp before with early|mid
    · exact beside H ht (hl _ early _ hx) mem
    rcases hs with rfl|⟨_,_,_,rfl⟩
    · contradiction
    simp [syncEvs] at mid
    rcases mid with rfl|rfl <;> simp [meetEv] at hx <;> subst a <;>
      simp [singleEnv,History.meet] at mem <;> subst l <;> exact .meet ..
  exact beside H ht (hr _ late _ hx) mem

private theorem actual (H : History c S p f a) (ht : t.1.val=1)
    (h : Valid (S.prog.env t) s r z) : Located r := by
  unfold Valid at h
  split at h
  next g op line =>
    obtain ⟨lt,eq⟩ := line_of H ht line
    have cls := List.all_eq_true.mp lines _ (List.mem_range.mpr lt)
    rw [eq] at cls
    rcases post_of_step h with ⟨_,_,_,did⟩|⟨_,rfl,_⟩
    · exact run H ht cls did
    simp [Located]
  contradiction

theorem limited (H : History c S p f a) (ht : t.1.val=1)
    (hr : (H.runs t)[i]?=some r) : Located r := by
  obtain ⟨_,issue⟩ := H.issued.1 t
  obtain ⟨_,_,_,step,_⟩ := issues_at issue hr
  rcases step with good|bad
  · exact actual H ht good
  cases bad with
  | error => simp [Located,StepOut.fail]
  | unset _ _ _ good _ =>
    obtain ⟨th,un⟩ := actual H ht good
    refine ⟨?_,un⟩
    intro st hs x hx
    rcases List.mem_append.mp hs with early|last
    · exact th st early x hx
    cases List.mem_singleton.mp last
    simp at hx

end Lachesis.FA4SplitContext.Tile.Input
#print axioms Lachesis.FA4SplitContext.Tile.Input.limited
